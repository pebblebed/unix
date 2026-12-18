-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.adaptive_spec

/-!
# memory_management/slab_alloc/slab.lean

The slab: kmalloc and kfree for objects of 16 to KMALLOC_MAX bytes,
in eight power-of-two classes carved from whole frames, with
per-frame state (PLAN.md, Status, "Two rulings by the coordinating
session", 2026-11-12). This is the program slab.c is printed from
(slab_gen.lean); slab_sim.py checks the invariant on executions.

What it replaced. The first slab kept one list of free objects per
class and nothing per frame, so it could not tell a second free of
an object from a first, or a pointer into the middle of an object
from an object, and it never gave a frame back. Here every frame the slab holds has
four words of the slab's own, in a side table indexed by frame (so
the frame allocator's table does not move):

    mhead[f]    the frame's free objects, a list through their
                first words (`onext`), 0 when it has none;
    minuse[f]   how many of its objects are out;
    mprev[f], mnext[f]
                its place on its class's list.

`pl[c]` is class `c`'s list of the frames that have a free object,
doubly linked. A frame all of whose objects are out is on no list.
The first slab's count of the frames a class holds is gone: nothing
read it, and the count that matters is each frame's.

    slab_alloc(size)   under the lock: the first frame on the class's
                       list, or, the list being empty, a frame taken
                       from the frame allocator, marked with the
                       class, carved from offset 0 at strides of the
                       class's size and put on the list; the frame's
                       first free object is popped and its count
                       raised; a frame left with none leaves the
                       list.
    slab_free(p)       under the lock: the frame of `p` must be the
                       slab's, `p` must be at a multiple of the
                       class's size in it, and `p` must not be on the
                       frame's free list, which is walked; else the
                       bad path, with no word written. Then `p` is
                       pushed and the count lowered. A frame that was
                       full joins its class's list at the head. A
                       frame whose last object came back, when it is
                       not the only frame on its class's list, leaves
                       the list and goes back to the frame allocator.

So a double free, an interior pointer, and a pointer into a frame
that is not the slab's each take the bad path (`slab_bad_free`, which
does not return in the C; to the model a step that changes nothing,
after which the lock is released). What no allocator can see is a
free of an object that is out in another holder's hand: the test's
discipline excludes it (below).

The walk is at most the frame's objects, FRAME_SIZE / 16 for the
smallest class: kfree's section is bounded by a constant with that
factor, as kmalloc's already is by the carve.

The one frame a class keeps. A frame is given back only when another
frame of its class has a free object, so a class that allocates and
frees one object at a boundary does not take and return a frame each
time.

The side table costs four words, 32 bytes, for every frame of
memory, slab's or not: under one percent.

The frame allocator is called with the slab's lock held, to take a
frame as before and now to give one back (concurrency/LOCKORDER: slab
ranks before frame). To this proof `frame_alloc(FRAME_OWNER_SLAB)` is
`frameAlloc`, one compare-and-swap of an owner word from 0, and
`frame_free(f)` is `frameFree`, one exchange that puts 0 in the owner
word of a frame the slab owns. In the model a frame is named by its
address in the direct map, so `slab_frame_base` is the identity and
`slab_frame_of` is "round down to FRAME_SIZE" (slab_prims.h has the
C's; a `call`'s text names the function whose body is the inlined
statement, model/Lang.lean).

The test program. Every CPU, forever, one of four things, and then
a free of `p` (0, and so nothing, where it has none). It
allocates an object of a chosen size and, if it got one, writes a
chosen value to the object's first word, as a holder may, and frees
exactly that object. Or it frees a chosen number, any at all: a
second free of an object it once had, a pointer into the middle of
an object, a pointer into a frame of another owner, or by chance a
free object's address. Or it is another owner of frames, taking one
or giving one back. The discipline (slab_sim.py; a restriction of
the schedules, as threads/thread_life_step.lean's `Allowed`): a CPU
does not enter slab_free's section with an object that is in another
CPU's hand. That is all a caller owes.

Assumptions beyond the model. Addresses, sizes and counts are
natural numbers; the C's are 64-bit. `off + sz` is at most
2 * FRAME_SIZE and `sz + sz` at most 2 * KMALLOC_MAX; `base + off` is
an address inside a frame; `p - off` subtracts a remainder, and
`p - base` an address at or below `p` (for a number outside the
frame table the C's base is 0, slab_prims.h); `n - 1` is of a count
that is at least one, the freed object's own. The semantics is
sequentially consistent; the x86-TSO form is slab_tso.lean. One
thread per CPU and no preemption inside a section, as for the lock's
specification.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace MemoryManagement.Slab
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Constants and the program -/

def cFRAME : Expr := .sym "FRAME_SIZE" 4096
def cMAX : Expr := .sym "KMALLOC_MAX" 2048
def cMIN : Expr := .sym "SLAB_MIN" 16
def cSLAB : Expr := .sym "FRAME_OWNER_SLAB" 2
def cOTHER : Expr := .sym "FRAME_OWNER_TEST" 3
def cFNONE : Expr := .sym "FRAME_NONE" 0
def lockSym : Expr := .sym "&slab_lock" 1
/-- The frames of the test: the pages at 4096, ..., NFR * 4096. -/
def NFR : Nat := 1024

def plOf (c : Expr) : Ref := Ref.at "pl" c
def onextOf (o : Expr) : Ref := Ref.at "onext" o
def fownOf (f : Expr) : Ref := Ref.at "fown" f
def fauxOf (f : Expr) : Ref := Ref.at "faux" f
def mheadOf (f : Expr) : Ref := Ref.at "mhead" f
def minuseOf (f : Expr) : Ref := Ref.at "minuse" f
def mprevOf (f : Expr) : Ref := Ref.at "mprev" f
def mnextOf (f : Expr) : Ref := Ref.at "mnext" f

def acquireCall (acq : Stmt) : Stmt := .call "adaptive_acquire(l)" acq
def releaseCall (rel : Stmt) : Stmt := .call "adaptive_release(l)" rel

/-- A sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

/-- `frame_alloc(FRAME_OWNER_SLAB)` to the slab: some frame whose
owner word was 0 becomes the slab's, in one step, or no frame does. -/
def frameAlloc : Stmt := seqs
  [ .choose "f" (.lit NFR),
    .assign "f" (.mul (.add (.var "f") (.lit 1)) cFRAME),
    .cas "ow" (fownOf (.var "f")) (.lit 0) cSLAB,
    .ite (.ne (.var "ow") (.lit 0)) (.assign "f" cFNONE) .skip ]

/-- `frame_free(f)` to the slab: the owner word of a frame it owns is
cleared, in one step. The step is an exchange, not a plain store:
frame_free takes and gives up the frame allocator's lock, so the
call leaves nothing of the caller's in a store buffer, and the word
is one that other users of frames read outside the slab's lock. -/
def frameFree : Stmt := .xchg "_" (fownOf (.var "f")) (.lit 0)

-- The poison calls leave free links intact. Only the new holder
-- overwrites a link, after the slot has left the list.
/-- `slab_alloc(size)`; the object is `o`, 0 when the size is not one
the slab serves or no frame is to be had. -/
def alloc (acq rel : Stmt) : Stmt := .block (seqs
  [ .assign "o" (.lit 0),
    .ite (.or (.eq (.var "size") (.lit 0)) (.lt cMAX (.var "size"))) .ret .skip,
    .assign "c" (.lit 0),
    .assign "sz" cMIN,
    .«while» (.lt (.var "sz") (.var "size")) (seqs
      [ .assign "c" (.add (.var "c") (.lit 1)),
        .assign "sz" (.add (.var "sz") (.var "sz")) ]),
    .assign "l" lockSym,
    acquireCall acq,
    .load "f" (plOf (.var "c")),
    .ite (.eq (.var "f") cFNONE) (seqs
      [ .call "f = frame_alloc(FRAME_OWNER_SLAB)" frameAlloc,
        .ite (.eq (.var "f") cFNONE) (seqs [releaseCall rel, .ret]) .skip,
        .store (fauxOf (.var "f")) (.var "c"),
        .call "base = slab_frame_base(f)" (.assign "base" (.var "f")),
        .store (mheadOf (.var "f")) (.lit 0),
        .call "slab_poison_carve(base, sz)" .skip,
        .assign "off" (.lit 0),
        .«while» (.lt (.add (.var "off") (.var "sz")) (.add cFRAME (.lit 1))) (seqs
          [ .assign "o" (.add (.var "base") (.var "off")),
            .load "h" (mheadOf (.var "f")),
            .store (onextOf (.var "o")) (.var "h"),
            .store (mheadOf (.var "f")) (.var "o"),
            .assign "off" (.add (.var "off") (.var "sz")) ]),
        .store (minuseOf (.var "f")) (.lit 0),
        .store (mprevOf (.var "f")) cFNONE,
        .store (mnextOf (.var "f")) cFNONE,
        .store (plOf (.var "c")) (.var "f") ]) .skip,
    .load "o" (mheadOf (.var "f")),
    .load "h" (onextOf (.var "o")),
    .store (mheadOf (.var "f")) (.var "h"),
    .load "n" (minuseOf (.var "f")),
    .store (minuseOf (.var "f")) (.add (.var "n") (.lit 1)),
    .ite (.eq (.var "h") (.lit 0)) (seqs
      [ .load "nx" (mnextOf (.var "f")),
        .store (plOf (.var "c")) (.var "nx"),
        .ite (.ne (.var "nx") cFNONE) (.store (mprevOf (.var "nx")) cFNONE) .skip,
        .store (mnextOf (.var "f")) cFNONE ]) .skip,
    releaseCall rel,
    .call "slab_poison_alloc(o, sz)" .skip ])

/-- `slab_free(p)`. -/
def free (acq rel : Stmt) : Stmt :=
  .ite (.ne (.var "p") (.lit 0)) (seqs
    [ .call "f = slab_frame_of(p)" (seqs
        [ .assign "off" (.mod (.var "p") cFRAME),
          .assign "f" (.sub (.var "p") (.var "off")) ]),
      .call "base = slab_frame_base(f)" (.assign "base" (.var "f")),
      .assign "off" (.sub (.var "p") (.var "base")),
      .assign "l" lockSym,
      acquireCall acq,
      .load "ow" (fownOf (.var "f")),
      .ite (.ne (.var "ow") cSLAB) (.prim "slab_bad_free") (seqs
        [ .load "c" (fauxOf (.var "f")),
          .assign "sz" cMIN,
          .assign "i" (.lit 0),
          .«while» (.lt (.var "i") (.var "c")) (seqs
            [ .assign "sz" (.add (.var "sz") (.var "sz")),
              .assign "i" (.add (.var "i") (.lit 1)) ]),
          .assign "r" (.mod (.var "off") (.var "sz")),
          .ite (.ne (.var "r") (.lit 0)) (.prim "slab_bad_free") (seqs
            [ .load "x" (mheadOf (.var "f")),
              .«while» (.and (.ne (.var "x") (.lit 0)) (.ne (.var "x") (.var "p")))
                (.load "x" (onextOf (.var "x"))),
              .ite (.ne (.var "x") (.lit 0)) (.prim "slab_bad_free") (seqs
                [ .call "slab_poison_free(p, sz)" .skip,
                  .load "h" (mheadOf (.var "f")),
                  .store (onextOf (.var "p")) (.var "h"),
                  .store (mheadOf (.var "f")) (.var "p"),
                  .load "n" (minuseOf (.var "f")),
                  .assign "n" (.sub (.var "n") (.lit 1)),
                  .store (minuseOf (.var "f")) (.var "n"),
                  .ite (.eq (.var "h") (.lit 0))
                    (seqs
                      [ .load "nx" (plOf (.var "c")),
                        .store (mnextOf (.var "f")) (.var "nx"),
                        .store (mprevOf (.var "f")) cFNONE,
                        .ite (.ne (.var "nx") cFNONE) (.store (mprevOf (.var "nx")) (.var "f")) .skip,
                        .store (plOf (.var "c")) (.var "f") ])
                    (.ite (.eq (.var "n") (.lit 0)) (seqs
                      [ .load "pv" (mprevOf (.var "f")),
                        .load "nx" (mnextOf (.var "f")),
                        .ite (.or (.ne (.var "pv") cFNONE) (.ne (.var "nx") cFNONE)) (seqs
                          [ .ite (.ne (.var "pv") cFNONE)
                              (.store (mnextOf (.var "pv")) (.var "nx"))
                              (.store (plOf (.var "c")) (.var "nx")),
                            .ite (.ne (.var "nx") cFNONE) (.store (mprevOf (.var "nx")) (.var "pv")) .skip,
                            .call "frame_free(f)" frameFree ]) .skip ]) .skip) ]) ]) ]),
      releaseCall rel ]) .skip

/-- What every CPU in the proof runs, forever. `hd` says whether `p`
is the CPU's own object or any number at all. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs
    [ .assign "p" (.lit 0),
      .assign "hd" (.lit 0),
      .choose "op" (.lit 4),
      .ite (.eq (.var "op") (.lit 0))
        (seqs
          [ .choose "size" (.add cMAX (.lit 2)),
            .call "o = slab_alloc(size)" (alloc acq rel),
            .ite (.ne (.var "o") (.lit 0)) (seqs
              [ .label "held",
                .choose "x" (.lit 18446744073709551616),
                .store (onextOf (.var "o")) (.var "x"),
                .assign "p" (.var "o"),
                .assign "hd" (.lit 1) ]) .skip ])
        (.ite (.eq (.var "op") (.lit 1))
          (seqs
            [ .choose "p" (.lit 18446744073709551616),
              .label "wild" ])
          (seqs
            [ .choose "ef" (.lit NFR),
              .assign "ef" (.mul (.add (.var "ef") (.lit 1)) cFRAME),
              .ite (.eq (.var "op") (.lit 2))
                (.cas "eo" (fownOf (.var "ef")) (.lit 0) cOTHER)
                (.cas "eo" (fownOf (.var "ef")) cOTHER (.lit 0)) ])),
      .call "slab_free(p)" (free acq rel) ]))

/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named. `slab_alloc` is 8 to 68 (its
section 27 to 68, the frame taken at 31, the carve 39 to 53, the pop
55 to 59, the full frame's leaving 61 to 66); the holder's store is
72; `slab_free` is 87 to 152 (the section 101 to 152, the walk 116
to 119, the push 123 to 128, a full frame's joining 130 to 136, the
frame's return 139 to 149); the bad path is 103, 114 and 121. -/
theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 155,   -- 2
      .assign "p" (.lit 0),   -- 3
      .assign "hd" (.lit 0),   -- 4
      .choose "op" (.lit 4),   -- 5
      .br (.eq (.var "op") (.lit 0)) 77,   -- 6
      .choose "size" (.add (.sym "KMALLOC_MAX" 2048) (.lit 2)),   -- 7
      .assign "o" (.lit 0),   -- 8
      .br (.or (.eq (.var "size") (.lit 0)) (.lt (.sym "KMALLOC_MAX" 2048) (.var "size"))) 12,   -- 9
      .jmp 69,   -- 10
      .jmp 12,   -- 11
      .assign "c" (.lit 0),   -- 12
      .assign "sz" (.sym "SLAB_MIN" 16),   -- 13
      .br (.lt (.var "sz") (.var "size")) 18,   -- 14
      .assign "c" (.add (.var "c") (.lit 1)),   -- 15
      .assign "sz" (.add (.var "sz") (.var "sz")),   -- 16
      .jmp 14,   -- 17
      .assign "l" (.sym "&slab_lock" 1),   -- 18
      .assign "me" .cpu,   -- 19
      .load "self" (Ref.at "current" (.var "me")),   -- 20
      .br .tt 27,   -- 21
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 22
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 26,   -- 23
      .jmp 27,   -- 24
      .jmp 26,   -- 25
      .jmp 21,   -- 26
      .load "f" (Ref.at "pl" (.var "c")),   -- 27
      .br (.eq (.var "f") (.sym "FRAME_NONE" 0)) 55,   -- 28
      .choose "f" (.lit 1024),   -- 29
      .assign "f" (.mul (.add (.var "f") (.lit 1)) (.sym "FRAME_SIZE" 4096)),   -- 30
      .cas "ow" (Ref.at "fown" (.var "f")) (.lit 0) (.sym "FRAME_OWNER_SLAB" 2),   -- 31
      .br (.ne (.var "ow") (.lit 0)) 35,   -- 32
      .assign "f" (.sym "FRAME_NONE" 0),   -- 33
      .jmp 35,   -- 34
      .br (.eq (.var "f") (.sym "FRAME_NONE" 0)) 39,   -- 35
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 36
      .jmp 69,   -- 37
      .jmp 39,   -- 38
      .store (Ref.at "faux" (.var "f")) (.var "c"),   -- 39
      .assign "base" (.var "f"),   -- 40
      .store (Ref.at "mhead" (.var "f")) (.lit 0),   -- 41
      .assign "off" (.lit 0),   -- 42
      .br (.lt (.add (.var "off") (.var "sz")) (.add (.sym "FRAME_SIZE" 4096) (.lit 1))) 50,   -- 43
      .assign "o" (.add (.var "base") (.var "off")),   -- 44
      .load "h" (Ref.at "mhead" (.var "f")),   -- 45
      .store (Ref.at "onext" (.var "o")) (.var "h"),   -- 46
      .store (Ref.at "mhead" (.var "f")) (.var "o"),   -- 47
      .assign "off" (.add (.var "off") (.var "sz")),   -- 48
      .jmp 43,   -- 49
      .store (Ref.at "minuse" (.var "f")) (.lit 0),   -- 50
      .store (Ref.at "mprev" (.var "f")) (.sym "FRAME_NONE" 0),   -- 51
      .store (Ref.at "mnext" (.var "f")) (.sym "FRAME_NONE" 0),   -- 52
      .store (Ref.at "pl" (.var "c")) (.var "f"),   -- 53
      .jmp 55,   -- 54
      .load "o" (Ref.at "mhead" (.var "f")),   -- 55
      .load "h" (Ref.at "onext" (.var "o")),   -- 56
      .store (Ref.at "mhead" (.var "f")) (.var "h"),   -- 57
      .load "n" (Ref.at "minuse" (.var "f")),   -- 58
      .store (Ref.at "minuse" (.var "f")) (.add (.var "n") (.lit 1)),   -- 59
      .br (.eq (.var "h") (.lit 0)) 68,   -- 60
      .load "nx" (Ref.at "mnext" (.var "f")),   -- 61
      .store (Ref.at "pl" (.var "c")) (.var "nx"),   -- 62
      .br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 66,   -- 63
      .store (Ref.at "mprev" (.var "nx")) (.sym "FRAME_NONE" 0),   -- 64
      .jmp 66,   -- 65
      .store (Ref.at "mnext" (.var "f")) (.sym "FRAME_NONE" 0),   -- 66
      .jmp 68,   -- 67
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 68
      .br (.ne (.var "o") (.lit 0)) 76,   -- 69
      .label "held",   -- 70
      .choose "x" (.lit 18446744073709551616),   -- 71
      .store (Ref.at "onext" (.var "o")) (.var "x"),   -- 72
      .assign "p" (.var "o"),   -- 73
      .assign "hd" (.lit 1),   -- 74
      .jmp 76,   -- 75
      .jmp 87,   -- 76
      .br (.eq (.var "op") (.lit 1)) 81,   -- 77
      .choose "p" (.lit 18446744073709551616),   -- 78
      .label "wild",   -- 79
      .jmp 87,   -- 80
      .choose "ef" (.lit 1024),   -- 81
      .assign "ef" (.mul (.add (.var "ef") (.lit 1)) (.sym "FRAME_SIZE" 4096)),   -- 82
      .br (.eq (.var "op") (.lit 2)) 86,   -- 83
      .cas "eo" (Ref.at "fown" (.var "ef")) (.lit 0) (.sym "FRAME_OWNER_TEST" 3),   -- 84
      .jmp 87,   -- 85
      .cas "eo" (Ref.at "fown" (.var "ef")) (.sym "FRAME_OWNER_TEST" 3) (.lit 0),   -- 86
      .br (.ne (.var "p") (.lit 0)) 154,   -- 87
      .assign "off" (.mod (.var "p") (.sym "FRAME_SIZE" 4096)),   -- 88
      .assign "f" (.sub (.var "p") (.var "off")),   -- 89
      .assign "base" (.var "f"),   -- 90
      .assign "off" (.sub (.var "p") (.var "base")),   -- 91
      .assign "l" (.sym "&slab_lock" 1),   -- 92
      .assign "me" .cpu,   -- 93
      .load "self" (Ref.at "current" (.var "me")),   -- 94
      .br .tt 101,   -- 95
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 96
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 100,   -- 97
      .jmp 101,   -- 98
      .jmp 100,   -- 99
      .jmp 95,   -- 100
      .load "ow" (Ref.at "fown" (.var "f")),   -- 101
      .br (.ne (.var "ow") (.sym "FRAME_OWNER_SLAB" 2)) 105,   -- 102
      .prim "slab_bad_free",   -- 103
      .jmp 152,   -- 104
      .load "c" (Ref.at "faux" (.var "f")),   -- 105
      .assign "sz" (.sym "SLAB_MIN" 16),   -- 106
      .assign "i" (.lit 0),   -- 107
      .br (.lt (.var "i") (.var "c")) 112,   -- 108
      .assign "sz" (.add (.var "sz") (.var "sz")),   -- 109
      .assign "i" (.add (.var "i") (.lit 1)),   -- 110
      .jmp 108,   -- 111
      .assign "r" (.mod (.var "off") (.var "sz")),   -- 112
      .br (.ne (.var "r") (.lit 0)) 116,   -- 113
      .prim "slab_bad_free",   -- 114
      .jmp 152,   -- 115
      .load "x" (Ref.at "mhead" (.var "f")),   -- 116
      .br (.and (.ne (.var "x") (.lit 0)) (.ne (.var "x") (.var "p"))) 120,   -- 117
      .load "x" (Ref.at "onext" (.var "x")),   -- 118
      .jmp 117,   -- 119
      .br (.ne (.var "x") (.lit 0)) 123,   -- 120
      .prim "slab_bad_free",   -- 121
      .jmp 152,   -- 122
      .load "h" (Ref.at "mhead" (.var "f")),   -- 123
      .store (Ref.at "onext" (.var "p")) (.var "h"),   -- 124
      .store (Ref.at "mhead" (.var "f")) (.var "p"),   -- 125
      .load "n" (Ref.at "minuse" (.var "f")),   -- 126
      .assign "n" (.sub (.var "n") (.lit 1)),   -- 127
      .store (Ref.at "minuse" (.var "f")) (.var "n"),   -- 128
      .br (.eq (.var "h") (.lit 0)) 138,   -- 129
      .load "nx" (Ref.at "pl" (.var "c")),   -- 130
      .store (Ref.at "mnext" (.var "f")) (.var "nx"),   -- 131
      .store (Ref.at "mprev" (.var "f")) (.sym "FRAME_NONE" 0),   -- 132
      .br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 136,   -- 133
      .store (Ref.at "mprev" (.var "nx")) (.var "f"),   -- 134
      .jmp 136,   -- 135
      .store (Ref.at "pl" (.var "c")) (.var "f"),   -- 136
      .jmp 152,   -- 137
      .br (.eq (.var "n") (.lit 0)) 152,   -- 138
      .load "pv" (Ref.at "mprev" (.var "f")),   -- 139
      .load "nx" (Ref.at "mnext" (.var "f")),   -- 140
      .br (.or (.ne (.var "pv") (.sym "FRAME_NONE" 0)) (.ne (.var "nx") (.sym "FRAME_NONE" 0))) 151,   -- 141
      .br (.ne (.var "pv") (.sym "FRAME_NONE" 0)) 145,   -- 142
      .store (Ref.at "mnext" (.var "pv")) (.var "nx"),   -- 143
      .jmp 146,   -- 144
      .store (Ref.at "pl" (.var "c")) (.var "nx"),   -- 145
      .br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 149,   -- 146
      .store (Ref.at "mprev" (.var "nx")) (.var "pv"),   -- 147
      .jmp 149,   -- 148
      .xchg "_" (Ref.at "fown" (.var "f")) (.lit 0),   -- 149
      .jmp 151,   -- 150
      .jmp 152,   -- 151
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 152
      .jmp 154,   -- 153
      .jmp 2   -- 154
    ] := by
  decide

end MemoryManagement.Slab
