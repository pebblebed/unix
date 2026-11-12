-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.adaptive_spec

/-!
# memory_management/slab_alloc/slab.lean

The slab (memory_management/INVARIANTS.md, "Slab"; slab.h): kmalloc
and kfree, objects of eight power-of-two classes carved from whole
frames, each class's free objects on a list through their first
words, under an adaptive lock. Written in `model/Lang.lean`; this
module is the program, slab_list.lean the lists as chains of objects
in frames, slab_inv.lean the invariant and the sections' bodies as
sequential runs, slab_step.lean the step theorem, slab_thm.lean the
theorems, of the program with the lock's specification and of the
one with its real bodies, slab_tso.lean the same under x86-TSO and
slab_gen.lean the printer of `slab.c`.

The structure. An object is its address, a number; the C's kmalloc
and kfree are casts around `slab_alloc` and `slab_free` (slab.h).
`fl[c]` is class `c`'s list head, 0 when empty, and `onext[o]` the
first word of the object at `o`, a free object's link; `taken[c]`
counts the frames carved into class `c`. A frame is named here by
its address in the direct map, a nonzero multiple of FRAME_SIZE, and
has two words the slab reads: `fown`, the owner tag the frame
allocator keeps, and `faux`, the class the slab carved it into. So
the frame of an address is the address rounded down
(`slab_frame_of`), a frame's first byte is the frame
(`slab_frame_base`), and the C's two conversions (slab_prims.h, over
frame.h's frame_virt and frame_of_virt) are trusted to be that
(arch/x86_64/INVARIANTS.md, "slab_prims.h").

    slab_alloc(size)   the class is the least whose size is at least
                       `size`; under the lock, if the class's list is
                       empty a frame is taken from the frame
                       allocator, marked with the class and carved
                       from offset 0 at strides of the class's size,
                       every object pushed; then the head is popped.
                       0 for a size of 0 or above KMALLOC_MAX, and
                       when no frame is to be had.
    slab_free(p)       under the lock, the frame of `p` must be the
                       slab's (the bad path otherwise); `p` is pushed
                       on the list of the frame's class.

The frame allocator is called with the slab's lock held
(concurrency/LOCKORDER: slab ranks before frame). To this proof
`frame_alloc(FRAME_OWNER_SLAB)` is `frameAlloc`: some frame whose
owner word is 0 gets the slab's tag in one compare-and-swap, or none
does. That is frame.lean's `one_owner` as a specification; the
simulation that joins the two programs is owed (PLAN.md, "Proof
backlog"), as the scheduler loop's three calls were before
scheduler/whole_r.lean. The slab never returns a frame.

The lock is the adaptive lock through its specification
(concurrency/adaptive_spec.lean): the proofs are over `progA`, the
program with `absAcquire` and `absRelease`, and are read off `progC`,
the program with the real bodies, by model/Refine.lean
(slab_thm.lean, `sim_ok`).

The bad path, `slab_bad_free`, is a primitive that does not return in
the C (slab_prims.h) and a no-op in the model; it is proved dead in
the test below (`bad_dead`). What the C does not check, and the test
therefore does not do: a second free of an object, and the free of a
pointer into the middle of an object or into a slab frame but never
allocated. A caller that does either breaks the lists.

The test program. Every CPU, forever, one of three things. It
allocates an object of a chosen size (0 to KMALLOC_MAX + 1, so the
sizes the slab refuses are tried) and, if it got one, writes a
chosen value to the object's first word, as a holder may, and frees
exactly that object. Or it is another owner of frames taking one: a
compare-and-swap of a chosen frame's owner word from 0 to another
tag. Or giving one back: from that tag to 0. So a frame the slab
asks for may be gone, a frame may come back between two attempts,
and the slab's invariant is proved against every such neighbour that
leaves the slab's frames alone. A CPU holds at most one object at a
time; with n CPUs a class reaches every shape of up to n objects
out.

A `call`'s text names the function whose body is the inlined
statement (model/Lang.lean); `frame_alloc`'s is the abstraction
above, and the two conversions' are as said.

Assumptions beyond the model. Addresses, sizes and counts are
natural numbers; the C's are 64-bit. `off + sz` is at most
2 * FRAME_SIZE and `sz + sz` at most 2 * KMALLOC_MAX; `base + off` is
an address inside a frame; `p - off` subtracts a remainder. The count
`taken[c]` wraps after 2^64 frames, more than there are. The
semantics is sequentially consistent; the x86-TSO form is
slab_tso.lean (the lists' words are plain stores under the lock, and
a held object's first word is its holder's to store outside it, so
it is the footprint form of model/DRF.lean). One thread per CPU and no preemption inside a section, as for the lock's
specification.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace MemoryManagement.Slab
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Constants and the program -/

/-- A frame's size in bytes (memory_management/page_alloc/frame.h). -/
def cFRAME : Expr := .sym "FRAME_SIZE" 4096
/-- The largest object (slab.h) and the smallest class's size. -/
def cMAX : Expr := .sym "KMALLOC_MAX" 2048
def cMIN : Expr := .sym "SLAB_MIN" 16
/-- The slab's owner tag, and the tag of every other owner (frame.h). -/
def cSLAB : Expr := .sym "FRAME_OWNER_SLAB" 2
def cOTHER : Expr := .sym "FRAME_OWNER_TEST" 3
/-- No frame (frame.h). -/
def cFNONE : Expr := .sym "FRAME_NONE" 0
/-- The slab's lock, lock 1 of the model. -/
def lockSym : Expr := .sym "&slab_lock" 1
/-- The frames of the test: the pages at 4096, ..., NFR * 4096. -/
def NFR : Nat := 1024

def flOf (c : Expr) : Ref := Ref.at "fl" c
def takenOf (c : Expr) : Ref := Ref.at "taken" c
def onextOf (o : Expr) : Ref := Ref.at "onext" o
def fownOf (f : Expr) : Ref := Ref.at "fown" f
def fauxOf (f : Expr) : Ref := Ref.at "faux" f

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
    .load "o" (flOf (.var "c")),
    .ite (.eq (.var "o") (.lit 0)) (seqs
      [ .call "f = frame_alloc(FRAME_OWNER_SLAB)" frameAlloc,
        .ite (.eq (.var "f") cFNONE) (seqs [releaseCall rel, .ret]) .skip,
        .store (fauxOf (.var "f")) (.var "c"),
        .call "base = slab_frame_base(f)" (.assign "base" (.var "f")),
        .assign "off" (.lit 0),
        .«while» (.lt (.add (.var "off") (.var "sz")) (.add cFRAME (.lit 1))) (seqs
          [ .assign "o" (.add (.var "base") (.var "off")),
            .load "h" (flOf (.var "c")),
            .store (onextOf (.var "o")) (.var "h"),
            .store (flOf (.var "c")) (.var "o"),
            .assign "off" (.add (.var "off") (.var "sz")) ]),
        .load "nt" (takenOf (.var "c")),
        .store (takenOf (.var "c")) (.add (.var "nt") (.lit 1)),
        .load "o" (flOf (.var "c")) ]) .skip,
    .load "h" (onextOf (.var "o")),
    .store (flOf (.var "c")) (.var "h"),
    releaseCall rel ])

/-- `slab_free(p)`. -/
def free (acq rel : Stmt) : Stmt := .block (seqs
  [ .ite (.eq (.var "p") (.lit 0)) .ret .skip,
    .call "f = slab_frame_of(p)" (seqs
      [ .assign "off" (.mod (.var "p") cFRAME),
        .assign "f" (.sub (.var "p") (.var "off")) ]),
    .assign "l" lockSym,
    acquireCall acq,
    .load "ow" (fownOf (.var "f")),
    .ite (.ne (.var "ow") cSLAB) (.prim "slab_bad_free") .skip,
    .load "c" (fauxOf (.var "f")),
    .load "h" (flOf (.var "c")),
    .store (onextOf (.var "p")) (.var "h"),
    .store (flOf (.var "c")) (.var "p"),
    releaseCall rel ])

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs
    [ .choose "op" (.lit 3),
      .ite (.eq (.var "op") (.lit 0))
        (seqs
          [ .choose "size" (.add cMAX (.lit 2)),
            .call "o = slab_alloc(size)" (alloc acq rel),
            .ite (.ne (.var "o") (.lit 0)) (seqs
              [ .label "held",
                .choose "x" (.lit 18446744073709551616),
                .store (onextOf (.var "o")) (.var "x"),
                .assign "p" (.var "o"),
                .call "slab_free(p)" (free acq rel) ]) .skip ])
        (seqs
          [ .choose "ef" (.lit NFR),
            .assign "ef" (.mul (.add (.var "ef") (.lit 1)) cFRAME),
            .ite (.eq (.var "op") (.lit 1))
              (.cas "eo" (fownOf (.var "ef")) (.lit 0) cOTHER)
              (.cas "eo" (fownOf (.var "ef")) cOTHER (.lit 0)) ]) ]))

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0
/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 8000 in
/-- The flat form, so pcs can be named. `slab_alloc` is 6 to 53 (its
acquire 17 to 24, the grow 27 to 50, the pop 51 and 52, the release
53), `slab_free` 59 to 81 (its acquire 65 to 72, the push 77 to 80,
the release 81), the other owners of frames 84 to 89. -/
theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 91,   -- 2
      .choose "op" (.lit 3),   -- 3
      .br (.eq (.var "op") (.lit 0)) 84,   -- 4
      .choose "size" (.add (.sym "KMALLOC_MAX" 2048) (.lit 2)),   -- 5
      .assign "o" (.lit 0),   -- 6
      .br (.or (.eq (.var "size") (.lit 0)) (.lt (.sym "KMALLOC_MAX" 2048) (.var "size"))) 10,   -- 7
      .jmp 54,   -- 8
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
      .load "o" (Ref.at "fl" (.var "c")),   -- 25
      .br (.eq (.var "o") (.lit 0)) 51,   -- 26
      .choose "f" (.lit 1024),   -- 27
      .assign "f" (.mul (.add (.var "f") (.lit 1)) (.sym "FRAME_SIZE" 4096)),   -- 28
      .cas "ow" (Ref.at "fown" (.var "f")) (.lit 0) (.sym "FRAME_OWNER_SLAB" 2),   -- 29
      .br (.ne (.var "ow") (.lit 0)) 33,   -- 30
      .assign "f" (.sym "FRAME_NONE" 0),   -- 31
      .jmp 33,   -- 32
      .br (.eq (.var "f") (.sym "FRAME_NONE" 0)) 37,   -- 33
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 34
      .jmp 54,   -- 35
      .jmp 37,   -- 36
      .store (Ref.at "faux" (.var "f")) (.var "c"),   -- 37
      .assign "base" (.var "f"),   -- 38
      .assign "off" (.lit 0),   -- 39
      .br (.lt (.add (.var "off") (.var "sz")) (.add (.sym "FRAME_SIZE" 4096) (.lit 1))) 47,   -- 40
      .assign "o" (.add (.var "base") (.var "off")),   -- 41
      .load "h" (Ref.at "fl" (.var "c")),   -- 42
      .store (Ref.at "onext" (.var "o")) (.var "h"),   -- 43
      .store (Ref.at "fl" (.var "c")) (.var "o"),   -- 44
      .assign "off" (.add (.var "off") (.var "sz")),   -- 45
      .jmp 40,   -- 46
      .load "nt" (Ref.at "taken" (.var "c")),   -- 47
      .store (Ref.at "taken" (.var "c")) (.add (.var "nt") (.lit 1)),   -- 48
      .load "o" (Ref.at "fl" (.var "c")),   -- 49
      .jmp 51,   -- 50
      .load "h" (Ref.at "onext" (.var "o")),   -- 51
      .store (Ref.at "fl" (.var "c")) (.var "h"),   -- 52
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 53
      .br (.ne (.var "o") (.lit 0)) 83,   -- 54
      .label "held",   -- 55
      .choose "x" (.lit 18446744073709551616),   -- 56
      .store (Ref.at "onext" (.var "o")) (.var "x"),   -- 57
      .assign "p" (.var "o"),   -- 58
      .br (.eq (.var "p") (.lit 0)) 62,   -- 59
      .jmp 82,   -- 60
      .jmp 62,   -- 61
      .assign "off" (.mod (.var "p") (.sym "FRAME_SIZE" 4096)),   -- 62
      .assign "f" (.sub (.var "p") (.var "off")),   -- 63
      .assign "l" (.sym "&slab_lock" 1),   -- 64
      .assign "me" .cpu,   -- 65
      .load "self" (Ref.at "current" (.var "me")),   -- 66
      .br .tt 73,   -- 67
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 68
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 72,   -- 69
      .jmp 73,   -- 70
      .jmp 72,   -- 71
      .jmp 67,   -- 72
      .load "ow" (Ref.at "fown" (.var "f")),   -- 73
      .br (.ne (.var "ow") (.sym "FRAME_OWNER_SLAB" 2)) 77,   -- 74
      .prim "slab_bad_free",   -- 75
      .jmp 77,   -- 76
      .load "c" (Ref.at "faux" (.var "f")),   -- 77
      .load "h" (Ref.at "fl" (.var "c")),   -- 78
      .store (Ref.at "onext" (.var "p")) (.var "h"),   -- 79
      .store (Ref.at "fl" (.var "c")) (.var "p"),   -- 80
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 81
      .jmp 83,   -- 82
      .jmp 90,   -- 83
      .choose "ef" (.lit 1024),   -- 84
      .assign "ef" (.mul (.add (.var "ef") (.lit 1)) (.sym "FRAME_SIZE" 4096)),   -- 85
      .br (.eq (.var "op") (.lit 1)) 89,   -- 86
      .cas "eo" (Ref.at "fown" (.var "ef")) (.lit 0) (.sym "FRAME_OWNER_TEST" 3),   -- 87
      .jmp 90,   -- 88
      .cas "eo" (Ref.at "fown" (.var "ef")) (.sym "FRAME_OWNER_TEST" 3) (.lit 0),   -- 89
      .jmp 2   -- 90
    ] := by
  decide

end MemoryManagement.Slab
