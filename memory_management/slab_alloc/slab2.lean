-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.adaptive_spec

/-!
# memory_management/slab_alloc/slab2.lean

The slab with per-frame state (PLAN.md, Status, "Two rulings by the
coordinating session", 2026-11-12): the program that is to replace
slab.lean's. Not emitted yet: slab.lean's program is the kernel's
until this one's proofs are in (PLAN.md, "Proof backlog").
slab2_sim.py checks the invariant below on executions.

What changes. slab.lean keeps one list of free objects per class and
nothing per frame, so it cannot tell a second free of an object from
a first, or a pointer into the middle of an object from an object,
and it never gives a frame back. Here every frame the slab holds has
four words of the slab's own, in a side table indexed by frame (so
the frame allocator's table does not move):

    mhead[f]    the frame's free objects, a list through their
                first words (`onext`), 0 when it has none;
    minuse[f]   how many of its objects are out;
    mprev[f], mnext[f]
                its place on its class's list.

`pl[c]` is class `c`'s list of the frames that have a free object,
doubly linked. A frame all of whose objects are out is on no list.
`taken[c]` counts the frames class `c` holds.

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
`frame_free(f)` is `frameFree`, one store of 0 to the owner word of a
frame the slab owns.

The test program. Every CPU, forever, one of four things. It
allocates an object of a chosen size and, if it got one, writes a
chosen value to the object's first word, as a holder may, and frees
exactly that object. Or it frees a chosen number, any at all: a
second free of an object it once had, a pointer into the middle of
an object, a pointer into a frame of another owner, or by chance a
free object's address. Or it is another owner of frames, taking one
or giving one back. The discipline (slab2_sim.py; a restriction of
the schedules, as threads/thread_life_step.lean's `Allowed`): a CPU
does not enter slab_free's section with an object that is in another
CPU's hand. That is all a caller owes.

Assumptions beyond the model: as slab.lean's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace MemoryManagement.Slab2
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
def takenOf (c : Expr) : Ref := Ref.at "taken" c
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
cleared, in one step. -/
def frameFree : Stmt := .store (fownOf (.var "f")) (.lit 0)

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
        .load "nt" (takenOf (.var "c")),
        .store (takenOf (.var "c")) (.add (.var "nt") (.lit 1)),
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
    releaseCall rel ])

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
                [ .load "h" (mheadOf (.var "f")),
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
                            .load "nt" (takenOf (.var "c")),
                            .store (takenOf (.var "c")) (.sub (.var "nt") (.lit 1)),
                            .call "frame_free(f)" frameFree ]) .skip ]) .skip) ]) ]) ]),
      releaseCall rel ]) .skip

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs
    [ .choose "op" (.lit 4),
      .ite (.eq (.var "op") (.lit 0))
        (seqs
          [ .choose "size" (.add cMAX (.lit 2)),
            .call "o = slab_alloc(size)" (alloc acq rel),
            .ite (.ne (.var "o") (.lit 0)) (seqs
              [ .label "held",
                .choose "x" (.lit 18446744073709551616),
                .store (onextOf (.var "o")) (.var "x"),
                .assign "p" (.var "o"),
                .assign "o" (.lit 0),
                .call "slab_free(p)" (free acq rel) ]) .skip ])
        (.ite (.eq (.var "op") (.lit 1))
          (seqs
            [ .choose "p" (.lit 18446744073709551616),
              .label "wild",
              .call "slab_free(p)" (free acq rel) ])
          (seqs
            [ .choose "ef" (.lit NFR),
              .assign "ef" (.mul (.add (.var "ef") (.lit 1)) cFRAME),
              .ite (.eq (.var "op") (.lit 2))
                (.cas "eo" (fownOf (.var "ef")) (.lit 0) cOTHER)
                (.cas "eo" (fownOf (.var "ef")) cOTHER (.lit 0)) ])) ]))

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0
/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named. `slab_alloc` is 6 to 68 (its
section 25 to 68, the grow 27 to 53, the pop 55 to 59); the holder's
store is 72; its `slab_free` is 75 to 142 (the section 89 to 142,
the walk 104 to 107, the push 111 to 116, the frame's return 127 to
139); the free of any number at all is 149 to 216, the same
instructions 74 higher; the bad path is 91, 102 and 109, and 165,
176 and 183. -/
theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 226,   -- 2
      .choose "op" (.lit 4),   -- 3
      .br (.eq (.var "op") (.lit 0)) 146,   -- 4
      .choose "size" (.add (.sym "KMALLOC_MAX" 2048) (.lit 2)),   -- 5
      .assign "o" (.lit 0),   -- 6
      .br (.or (.eq (.var "size") (.lit 0)) (.lt (.sym "KMALLOC_MAX" 2048) (.var "size"))) 10,   -- 7
      .jmp 69,   -- 8
      .jmp 10,   -- 9
      .assign "c" (.lit 0),   -- 10
      .assign "sz" (.sym "SLAB_MIN" 16),   -- 11
      .br (.lt (.var "sz") (.var "size")) 16,   -- 12
      .assign "c" (.add (.var "c") (.lit 1)),   -- 13
      .assign "sz" (.add (.var "sz") (.var "sz")),   -- 14
      .jmp 12,   -- 15
      .assign "l" (.sym "&slab_lock" 1),   -- 16
      .assign "me" .cpu,   -- 17
      .load "self" (Ref.at "current" (.var "me")),   -- 18
      .br .tt 25,   -- 19
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 20
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 24,   -- 21
      .jmp 25,   -- 22
      .jmp 24,   -- 23
      .jmp 19,   -- 24
      .load "f" (Ref.at "pl" (.var "c")),   -- 25
      .br (.eq (.var "f") (.sym "FRAME_NONE" 0)) 55,   -- 26
      .choose "f" (.lit 1024),   -- 27
      .assign "f" (.mul (.add (.var "f") (.lit 1)) (.sym "FRAME_SIZE" 4096)),   -- 28
      .cas "ow" (Ref.at "fown" (.var "f")) (.lit 0) (.sym "FRAME_OWNER_SLAB" 2),   -- 29
      .br (.ne (.var "ow") (.lit 0)) 33,   -- 30
      .assign "f" (.sym "FRAME_NONE" 0),   -- 31
      .jmp 33,   -- 32
      .br (.eq (.var "f") (.sym "FRAME_NONE" 0)) 37,   -- 33
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 34
      .jmp 69,   -- 35
      .jmp 37,   -- 36
      .store (Ref.at "faux" (.var "f")) (.var "c"),   -- 37
      .assign "base" (.var "f"),   -- 38
      .store (Ref.at "mhead" (.var "f")) (.lit 0),   -- 39
      .assign "off" (.lit 0),   -- 40
      .br (.lt (.add (.var "off") (.var "sz")) (.add (.sym "FRAME_SIZE" 4096) (.lit 1))) 48,   -- 41
      .assign "o" (.add (.var "base") (.var "off")),   -- 42
      .load "h" (Ref.at "mhead" (.var "f")),   -- 43
      .store (Ref.at "onext" (.var "o")) (.var "h"),   -- 44
      .store (Ref.at "mhead" (.var "f")) (.var "o"),   -- 45
      .assign "off" (.add (.var "off") (.var "sz")),   -- 46
      .jmp 41,   -- 47
      .store (Ref.at "minuse" (.var "f")) (.lit 0),   -- 48
      .store (Ref.at "mprev" (.var "f")) (.sym "FRAME_NONE" 0),   -- 49
      .store (Ref.at "mnext" (.var "f")) (.sym "FRAME_NONE" 0),   -- 50
      .load "nt" (Ref.at "taken" (.var "c")),   -- 51
      .store (Ref.at "taken" (.var "c")) (.add (.var "nt") (.lit 1)),   -- 52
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
      .br (.ne (.var "o") (.lit 0)) 145,   -- 69
      .label "held",   -- 70
      .choose "x" (.lit 18446744073709551616),   -- 71
      .store (Ref.at "onext" (.var "o")) (.var "x"),   -- 72
      .assign "p" (.var "o"),   -- 73
      .assign "o" (.lit 0),   -- 74
      .br (.ne (.var "p") (.lit 0)) 144,   -- 75
      .assign "off" (.mod (.var "p") (.sym "FRAME_SIZE" 4096)),   -- 76
      .assign "f" (.sub (.var "p") (.var "off")),   -- 77
      .assign "base" (.var "f"),   -- 78
      .assign "off" (.sub (.var "p") (.var "base")),   -- 79
      .assign "l" (.sym "&slab_lock" 1),   -- 80
      .assign "me" .cpu,   -- 81
      .load "self" (Ref.at "current" (.var "me")),   -- 82
      .br .tt 89,   -- 83
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 84
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 88,   -- 85
      .jmp 89,   -- 86
      .jmp 88,   -- 87
      .jmp 83,   -- 88
      .load "ow" (Ref.at "fown" (.var "f")),   -- 89
      .br (.ne (.var "ow") (.sym "FRAME_OWNER_SLAB" 2)) 93,   -- 90
      .prim "slab_bad_free",   -- 91
      .jmp 142,   -- 92
      .load "c" (Ref.at "faux" (.var "f")),   -- 93
      .assign "sz" (.sym "SLAB_MIN" 16),   -- 94
      .assign "i" (.lit 0),   -- 95
      .br (.lt (.var "i") (.var "c")) 100,   -- 96
      .assign "sz" (.add (.var "sz") (.var "sz")),   -- 97
      .assign "i" (.add (.var "i") (.lit 1)),   -- 98
      .jmp 96,   -- 99
      .assign "r" (.mod (.var "off") (.var "sz")),   -- 100
      .br (.ne (.var "r") (.lit 0)) 104,   -- 101
      .prim "slab_bad_free",   -- 102
      .jmp 142,   -- 103
      .load "x" (Ref.at "mhead" (.var "f")),   -- 104
      .br (.and (.ne (.var "x") (.lit 0)) (.ne (.var "x") (.var "p"))) 108,   -- 105
      .load "x" (Ref.at "onext" (.var "x")),   -- 106
      .jmp 105,   -- 107
      .br (.ne (.var "x") (.lit 0)) 111,   -- 108
      .prim "slab_bad_free",   -- 109
      .jmp 142,   -- 110
      .load "h" (Ref.at "mhead" (.var "f")),   -- 111
      .store (Ref.at "onext" (.var "p")) (.var "h"),   -- 112
      .store (Ref.at "mhead" (.var "f")) (.var "p"),   -- 113
      .load "n" (Ref.at "minuse" (.var "f")),   -- 114
      .assign "n" (.sub (.var "n") (.lit 1)),   -- 115
      .store (Ref.at "minuse" (.var "f")) (.var "n"),   -- 116
      .br (.eq (.var "h") (.lit 0)) 126,   -- 117
      .load "nx" (Ref.at "pl" (.var "c")),   -- 118
      .store (Ref.at "mnext" (.var "f")) (.var "nx"),   -- 119
      .store (Ref.at "mprev" (.var "f")) (.sym "FRAME_NONE" 0),   -- 120
      .br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 124,   -- 121
      .store (Ref.at "mprev" (.var "nx")) (.var "f"),   -- 122
      .jmp 124,   -- 123
      .store (Ref.at "pl" (.var "c")) (.var "f"),   -- 124
      .jmp 142,   -- 125
      .br (.eq (.var "n") (.lit 0)) 142,   -- 126
      .load "pv" (Ref.at "mprev" (.var "f")),   -- 127
      .load "nx" (Ref.at "mnext" (.var "f")),   -- 128
      .br (.or (.ne (.var "pv") (.sym "FRAME_NONE" 0)) (.ne (.var "nx") (.sym "FRAME_NONE" 0))) 141,   -- 129
      .br (.ne (.var "pv") (.sym "FRAME_NONE" 0)) 133,   -- 130
      .store (Ref.at "mnext" (.var "pv")) (.var "nx"),   -- 131
      .jmp 134,   -- 132
      .store (Ref.at "pl" (.var "c")) (.var "nx"),   -- 133
      .br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 137,   -- 134
      .store (Ref.at "mprev" (.var "nx")) (.var "pv"),   -- 135
      .jmp 137,   -- 136
      .load "nt" (Ref.at "taken" (.var "c")),   -- 137
      .store (Ref.at "taken" (.var "c")) (.sub (.var "nt") (.lit 1)),   -- 138
      .store (Ref.at "fown" (.var "f")) (.lit 0),   -- 139
      .jmp 141,   -- 140
      .jmp 142,   -- 141
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 142
      .jmp 144,   -- 143
      .jmp 145,   -- 144
      .jmp 225,   -- 145
      .br (.eq (.var "op") (.lit 1)) 219,   -- 146
      .choose "p" (.lit 18446744073709551616),   -- 147
      .label "wild",   -- 148
      .br (.ne (.var "p") (.lit 0)) 218,   -- 149
      .assign "off" (.mod (.var "p") (.sym "FRAME_SIZE" 4096)),   -- 150
      .assign "f" (.sub (.var "p") (.var "off")),   -- 151
      .assign "base" (.var "f"),   -- 152
      .assign "off" (.sub (.var "p") (.var "base")),   -- 153
      .assign "l" (.sym "&slab_lock" 1),   -- 154
      .assign "me" .cpu,   -- 155
      .load "self" (Ref.at "current" (.var "me")),   -- 156
      .br .tt 163,   -- 157
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 158
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 162,   -- 159
      .jmp 163,   -- 160
      .jmp 162,   -- 161
      .jmp 157,   -- 162
      .load "ow" (Ref.at "fown" (.var "f")),   -- 163
      .br (.ne (.var "ow") (.sym "FRAME_OWNER_SLAB" 2)) 167,   -- 164
      .prim "slab_bad_free",   -- 165
      .jmp 216,   -- 166
      .load "c" (Ref.at "faux" (.var "f")),   -- 167
      .assign "sz" (.sym "SLAB_MIN" 16),   -- 168
      .assign "i" (.lit 0),   -- 169
      .br (.lt (.var "i") (.var "c")) 174,   -- 170
      .assign "sz" (.add (.var "sz") (.var "sz")),   -- 171
      .assign "i" (.add (.var "i") (.lit 1)),   -- 172
      .jmp 170,   -- 173
      .assign "r" (.mod (.var "off") (.var "sz")),   -- 174
      .br (.ne (.var "r") (.lit 0)) 178,   -- 175
      .prim "slab_bad_free",   -- 176
      .jmp 216,   -- 177
      .load "x" (Ref.at "mhead" (.var "f")),   -- 178
      .br (.and (.ne (.var "x") (.lit 0)) (.ne (.var "x") (.var "p"))) 182,   -- 179
      .load "x" (Ref.at "onext" (.var "x")),   -- 180
      .jmp 179,   -- 181
      .br (.ne (.var "x") (.lit 0)) 185,   -- 182
      .prim "slab_bad_free",   -- 183
      .jmp 216,   -- 184
      .load "h" (Ref.at "mhead" (.var "f")),   -- 185
      .store (Ref.at "onext" (.var "p")) (.var "h"),   -- 186
      .store (Ref.at "mhead" (.var "f")) (.var "p"),   -- 187
      .load "n" (Ref.at "minuse" (.var "f")),   -- 188
      .assign "n" (.sub (.var "n") (.lit 1)),   -- 189
      .store (Ref.at "minuse" (.var "f")) (.var "n"),   -- 190
      .br (.eq (.var "h") (.lit 0)) 200,   -- 191
      .load "nx" (Ref.at "pl" (.var "c")),   -- 192
      .store (Ref.at "mnext" (.var "f")) (.var "nx"),   -- 193
      .store (Ref.at "mprev" (.var "f")) (.sym "FRAME_NONE" 0),   -- 194
      .br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 198,   -- 195
      .store (Ref.at "mprev" (.var "nx")) (.var "f"),   -- 196
      .jmp 198,   -- 197
      .store (Ref.at "pl" (.var "c")) (.var "f"),   -- 198
      .jmp 216,   -- 199
      .br (.eq (.var "n") (.lit 0)) 216,   -- 200
      .load "pv" (Ref.at "mprev" (.var "f")),   -- 201
      .load "nx" (Ref.at "mnext" (.var "f")),   -- 202
      .br (.or (.ne (.var "pv") (.sym "FRAME_NONE" 0)) (.ne (.var "nx") (.sym "FRAME_NONE" 0))) 215,   -- 203
      .br (.ne (.var "pv") (.sym "FRAME_NONE" 0)) 207,   -- 204
      .store (Ref.at "mnext" (.var "pv")) (.var "nx"),   -- 205
      .jmp 208,   -- 206
      .store (Ref.at "pl" (.var "c")) (.var "nx"),   -- 207
      .br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 211,   -- 208
      .store (Ref.at "mprev" (.var "nx")) (.var "pv"),   -- 209
      .jmp 211,   -- 210
      .load "nt" (Ref.at "taken" (.var "c")),   -- 211
      .store (Ref.at "taken" (.var "c")) (.sub (.var "nt") (.lit 1)),   -- 212
      .store (Ref.at "fown" (.var "f")) (.lit 0),   -- 213
      .jmp 215,   -- 214
      .jmp 216,   -- 215
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 216
      .jmp 218,   -- 217
      .jmp 225,   -- 218
      .choose "ef" (.lit 1024),   -- 219
      .assign "ef" (.mul (.add (.var "ef") (.lit 1)) (.sym "FRAME_SIZE" 4096)),   -- 220
      .br (.eq (.var "op") (.lit 2)) 224,   -- 221
      .cas "eo" (Ref.at "fown" (.var "ef")) (.lit 0) (.sym "FRAME_OWNER_TEST" 3),   -- 222
      .jmp 225,   -- 223
      .cas "eo" (Ref.at "fown" (.var "ef")) (.sym "FRAME_OWNER_TEST" 3) (.lit 0),   -- 224
      .jmp 2   -- 225
    ] := by
  decide

end MemoryManagement.Slab2
