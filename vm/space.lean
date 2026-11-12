-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec
import vm.tlb
import vm.space_prot

/-!
# vm/space.lean

Map, the batched unmap, the permission change and the destroy of a
space's user half (PLAN.md, item 9, address spaces, stages B and C,
and permissions), as vm/space_vm.c. This module holds the program and
its invariant; vm/space_sim.lean the link to the TLB machine and the
headlines. `space_protect(S, va, prot)` changes the permission of a
mapped page: a change that takes a right away is `narrow` (to
read-only, to copy-on-write or to none)
under the batch protocol (store, fence, cross-call, done), the rest
`widen` (vm/INVARIANTS.md, "Permissions"); `prm[v]` is the permission
half of entry `v`'s word, read as a `Perm` by vm/space_prot.lean. The
codes are read-only, writable, executable, none and copy-on-write
(`SPACE_PROT_COW`, read-only to the walker and marked: PLAN.md, item
9, copy-on-write; what a write fault does with the mark is
vm/space.c's, not this program's).

`space_map(S, va, f, prot)` writes the leaf entry of user page `va` of
space `S` to name frame `f` with permission `prot` (the word's two
halves are two model stores, `prm` then `pte`, and one store of the
C; `map` below says why that is the same); `space_unmap_run(S, va, n)` clears the
entries of the `n` pages from `va`, one batch, runs the shootdown
protocol of vm/tlb.lean once for the batch over the space's CPU set,
and returns the frames as a chain, each of which is by then in no TLB
and no table (`unmap_clean` below); `space_destroy(S)` frees a
space's user half as it stands, tables and frames, and then the space,
with no flush at all: its set is empty, so no CPU holds a pair of it
(`destroy_clean` below). All three run under the space's adaptive
lock, through its specification (concurrency/adaptive_spec.lean). The
protocol is vm/kva.lean's, with the owner the space's user half
instead of the kernel half: the snapshot is the space's set, not every
CPU, and the set changes as CPUs switch spaces, which the test program
does; the spaces themselves come and go, which it does too.

The words. `pte[e]` is the leaf entry `e` names (`pte_t *` in the C,
`e[0]`): 0, or the frame it maps. A space's in-flight record is
`opn[S]` (`S->op.n`) and `opframe[S * SPACE_RUN_MAX + i]` for
`i < opn[S]` (`S->op.frame[i]`): the frames the space's batch has
detached so far; tlb.lean's `detached` status for the user half,
concrete. `next[f]` is the frame's chain link (`f->vnext`). `cr3[c]`
and `joined[c]` are ghost words of the model alone: the space CPU `c`
has loaded and the space it is joining (space + 1; 0 for none), what
tlb.lean's `cr3` and `joined` are and what the HAL's `struct
space::cpus` bitmask keeps (arch/x86_64/INVARIANTS.md, space_switch).
`dead` is a ghost local: set when the CPU's space is destroyed, it
and the pc say which spaces exist (`liveOf`), tlb.lean's `live`.

The trusted primitives this module calls, each named by the call's
text and modelled by the statement inside the call (arch/x86_64/
INVARIANTS.md, "vm/space_prims.h"): `l = &S->lock` names the space's
lock, lock `S` of the model; `e = mmu_upte(S, va)` returns the leaf
entry of `va` in `S`, making the tables above it, and the model names
the entry by its page (`e = va`); `word = space_word(f, prot)` and `f =
space_frame(x)` are the encoding of a present user entry and its
inverse, and the model identifies the word with the frame;
`tlb_unmap_fence()` is the HAL's fence; `xcall2(XCALL_TLB_FLUSH, va,
n, S->cpus)` reads the space's set and flushes the `n` pages from `va`
on every member, returning when each has acknowledged
(concurrency/INVARIANTS.md, "Cross-call"): one `prim` to the program
and tlb.lean's `snapshot` followed by every member's `ack`;
`space_switch(T)` is the HAL's join then load (arch/x86_64/hal/mmu.c),
three ghost stores to the program and tlb.lean's `join` and `load`;
`space_bad_run` panics on a batch longer than the record;
`S = space_create()` makes the space (vm/space.c), tlb.lean's `create`
of its root and the `map` of its one table; `space_destroy_check(S)`
panics unless the set is empty, a path the proof shows dead;
`space_half_free(S)` frees the half's tables and frames as they stand,
tlb.lean's `destroy`; `space_root_free(S)` frees the root and the
object, nothing to the model.

Two proofs, in the shape of kva.lean's. First, over the program with
the lock's specification inlined: a run's frames are held by their
owner or mapped at their pages in its space and by no other, the bad
paths are dead, the record of a space names its batch's frames, and a
CPU's ghost switch words say which space it has loaded and which it
is joining (`Inv`, `inv_step`). Second, the link to the TLB machine:
`Abs` reads a program state and any TLB contents as a state of
vm/tlb.lean, with a root and one table per space, the frames as pages,
each CPU's loaded and joined space off its ghost words and a space's
CPU set as the CPUs that have loaded or are joining it; every
instruction of the program is a stutter or a run of the machine's
steps (`sim`): the entry write is `map`, each clear of the batch
`unmap`, the cross-call `snapshot` then the members' `ack`s, the
record's clear `done`, the switch's first store `join` and its second
`load` (stutters when the CPU switches to the space it has loaded).
The create is tlb.lean's `create` then `map`, the destroy its
`destroy`, whose preconditions the program's invariant discharges: the
set is empty (this CPU has the kernel space loaded, no other ever
loads this one) and no batch is in flight. tlb.lean's invariant
therefore holds of every state the kernel and the hardware together
can reach, the program is never asked for a step the machine forbids
(`creachC_sim`), and `unmap_clean_c` and `destroy_clean_c` read off
`free_uncached` and `free_unreferenced`: every frame of the chain
`space_unmap_run` returns is in no CPU's TLB and in no table, and so
are a destroyed space's root, table and frames, no flush having been
done.

The test program: CPU `c` makes space `c + 1` (space 0 is the kernel
space, whose user half is empty) and owns a run of `K` pages of it,
page and frame `c * K + 1 + j` for `j < K`; at random it maps the run
page by page (with the code its last protection chose, read-only
before the first, so every code is a map's `prot` in some run),
unmaps it as one batch, switches to its space or to the
kernel space, or, with the kernel space loaded, destroys its space,
mapped run or not, and halts; `held` is the ghost flag that the run is
unmapped. The abstraction reads the space of a page off its number,
since the test gives each space its own pages; what the CPUs share is
the TLB machine, through the sets.

Assumptions. As kva.lean's: the frame is unmapped at most at the one
page the owner mapped it at; the entries, the record and the links are
accessed under the space's lock (the DRF theorem is owed); the one
order the protocol itself needs, the clears before the set's read, is
the fence; the join's own order, the membership visible before the
root load, is the HAL's. The TLB machine is sequentially consistent.
The C compiler. No wrap.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical
open VM.Prot (permOfProt)

variable {n : Nat} {s : Sys n}

/-- No frame: the null pointer. -/
def fNONE : Expr := .sym "FRAME_NONE" 0
/-- The record's capacity: the longest batch, and the stride of the
record's slots in the model (a slot is below it). -/
def runMax : Expr := .sym "SPACE_RUN_MAX" 16

def pteOf (e : Expr) : Ref := Ref.at "pte" e
def opAt (S i : Expr) : Ref := Ref.at "opframe" (.add (.mul S runMax) i)
def opnOf (S : Expr) : Ref := Ref.at "opn" S
def nextOf (f : Expr) : Ref := Ref.at "next" f
def cr3Of (c : Expr) : Ref := Ref.at "cr3" c
def prmOf (e : Expr) : Ref := Ref.at "prm" e
def joinedOf (c : Expr) : Ref := Ref.at "joined" c

def acquireCall (acq : Stmt) : Stmt := .call "adaptive_acquire(l)" acq
def releaseCall (rel : Stmt) : Stmt := .call "adaptive_release(l)" rel
/-- The space's lock is lock `S` of the model. -/
def lockCall : Stmt := .call "l = &S->lock" (.assign "l" (.var "S"))

/-- `space_map(S, va, f, prot)`: the entry of an unmapped page comes to
name `f` with permission `prot`. No flush: a CPU holds no pair for an
entry that was empty. The word `space_word` makes carries both halves
and the C stores it once; the model's `prm` word, the permission half,
is written in the body of that call, while the entry is still empty
(the abstraction reads the permission of a mapped entry only), and the
`pte` word, the frame half, by the store the C prints. -/
def map (acq rel : Stmt) : Stmt :=
  .seq lockCall
  (.seq (acquireCall acq)
  (.seq (.call "e = mmu_upte(S, va)" (.assign "e" (.var "va")))
  (.seq (.load "x" (pteOf (.var "e")))
  (.seq (.ite (.ne (.var "x") (.lit 0))
          (.prim "space_bad_map")
          (.seq (.call "word = space_word(f, prot)"
                  (.seq (.assign "word" (.var "f")) (.store (prmOf (.var "e")) (.var "prot"))))
                (.store (pteOf (.var "e")) (.var "word"))))
        (releaseCall rel)))))

/-- One page of the batch: record the frame, grow the record, clear
the entry, link the frame on the chain. -/
def unmapOne : Stmt :=
  .seq (.call "f = space_frame(x)" (.assign "f" (.var "x")))
  (.seq (.store (opAt (.var "S") (.var "i")) (.var "f"))
  (.seq (.store (opnOf (.var "S")) (.add (.var "i") (.lit 1)))
  (.seq (.store (pteOf (.var "e")) (.lit 0))
  (.seq (.store (nextOf (.var "f")) (.var "head"))
        (.assign "head" (.var "f"))))))

/-- The batch's loop body: the entry of page `va + i`, which must be
mapped. -/
def unmapBody : Stmt :=
  .seq (.call "e = mmu_upte(S, va + (i << PAGE_SHIFT))" (.assign "e" (.add (.var "va") (.var "i"))))
  (.seq (.load "x" (pteOf (.var "e")))
  (.seq (.ite (.eq (.var "x") (.lit 0)) (.prim "space_bad_unmap") unmapOne)
        (.assign "i" (.add (.var "i") (.lit 1)))))

/-- `head = space_unmap_run(S, va, n)`: the protocol over a batch.
Clear the `n` entries one by one, each recorded as detached first,
then fence, read the space's set and flush the run on every member by
one cross-call, and mark the record empty; return the chain. -/
def unmapRun (acq rel : Stmt) : Stmt :=
  .seq (.ite (.lt runMax (.var "n")) (.prim "space_bad_run") .skip)
  (.seq lockCall
  (.seq (acquireCall acq)
  (.seq (.assign "head" fNONE)
  (.seq (.assign "i" (.lit 0))
  (.seq (.«while» (.lt (.var "i") (.var "n")) unmapBody)
  (.seq (.call "tlb_unmap_fence()" .fence)
  (.seq (.prim "space_flush")
  (.seq (.store (opnOf (.var "S")) (.lit 0))
        (releaseCall rel)))))))))

/-- `space_switch(T)` to the model: join `T` (the ghost word says
`T + 1`), load it (the ghost root word), done joining. The HAL does
the three as join then load (arch/x86_64/hal/mmu.c). -/
def switchCall : Stmt :=
  .call "space_switch(T)"
    (.ghost (.seq (.store (joinedOf .cpu) (.add (.var "T") (.lit 1)))
            (.seq (.store (cr3Of .cpu) (.var "T"))
                  (.store (joinedOf .cpu) (.lit 0)))))

/-- `space_destroy(S)`: under the space's lock, the trusted check that
the space's set is empty (the proof shows it is: `destroy_step`), then
the trusted free of the user half's tables and frames as they stand,
which to the model is tlb.lean's `destroy` (the ghost `dead` marks
it); the lock released, the root frame and the object. No flush: the
machine's `destroy_clean`. -/
def destroy (acq rel : Stmt) : Stmt :=
  .seq lockCall
  (.seq (acquireCall acq)
  (.seq (.prim "space_destroy_check")
  (.seq (.call "space_half_free(S)" (.assign "dead" (.lit 1)))
  (.seq (releaseCall rel)
        (.prim "space_root_free")))))

/-- `SPACE_PROT_R`: the model's code for a read-only page. The codes
are the HAL's `SPACE_PROT_*` (space.h): 0 read-only, 1 writable, 2
executable, 4 kept with no access (`SPACE_PROT_NONE`, the present bit
clear and the frame kept; PLAN.md decision 14); `permOfProt` reads
them as `Perm` (vm/space_prot.lean). -/
def rNONE : Expr := .sym "SPACE_PROT_R" 0
def pNONE : Expr := .sym "SPACE_PROT_NONE" 4
/-- `SPACE_PROT_COW`: read-only to the walker and marked copy-on-write
(vm/space_prot.lean, `PROT_COW`). -/
def pCOW : Expr := .sym "SPACE_PROT_COW" 8
/-- The permission the narrowing stores first: `SPACE_PROT_NONE` when
that is the target, copy-on-write when that is, read-only otherwise;
`prot - prot % 4` on the codes, `prot & ~(SPACE_PROT_W |
SPACE_PROT_X)` in the C, the same number. -/
def floorProt : Expr := .sub (.var "prot") (.mod (.var "prot") (.lit 4))

/-- The narrowing half of `space_protect`: the page goes to read-only
by a store of the entry's word (the model's `prm` word is the word's
permission half, the frame half staying), then the batch protocol:
fence, the cross-call over the space's set, and `done` (the ghost
`pdone`, the record not being needed since nothing is detached). -/
def narrowing : Stmt :=
  .seq (.call "word = space_word(f, prot & ~(uint64_t)(SPACE_PROT_W | SPACE_PROT_X))" (.assign "word" floorProt))
  (.seq (.store (prmOf (.var "e")) (.var "word"))
  (.seq (.call "tlb_unmap_fence()" .fence)
  (.seq (.prim "space_flush_one")
  (.seq (.ghost (.assign "pdone" (.lit 1)))
        (.assign "old" floorProt)))))

/-- The widening half: a store of the entry's word with the larger
permission; no flush. -/
def widening : Stmt :=
  .seq (.call "word = space_word(f, prot)" (.assign "word" (.var "prot")))
       (.store (prmOf (.var "e")) (.var "word"))

/-- `space_protect(S, va, prot)`: change the permission of the mapped
page `va` of `S` to `prot`, under the space's lock. A change that takes
a right away (`¬ Perm.le old prot` on the codes, vm/space_prot.lean's
`takes_right_iff`: `old` is not `prot` and not NONE, and is not
read-only or copy-on-write unless `prot` is NONE; the test is written
as a conjunction of the two "unless", which is the same condition and
prints without an `&&` under an `||`) narrows first, to
NONE, to copy-on-write or to read-only, under the unmap protocol over the space's set; the widening
then needs no flush. A change that only gives rights is the widening
alone. -/
def protect (acq rel : Stmt) : Stmt :=
  .seq lockCall
  (.seq (acquireCall acq)
  (.seq (.call "e = mmu_upte(S, va)" (.assign "e" (.var "va")))
  (.seq (.load "x" (pteOf (.var "e")))
  (.seq (.ite (.eq (.var "x") (.lit 0))
          (.prim "space_bad_protect")
          (.seq (.call "f = space_frame(x)" (.assign "f" (.var "x")))
          (.seq (.call "old = space_prot(x)" (.load "old" (prmOf (.var "e"))))
          (.seq (.ite (.and (.and (.ne (.var "old") (.var "prot")) (.ne (.var "old") pNONE))
                            (.and (.or (.ne (.var "old") rNONE) (.eq (.var "prot") pNONE))
                                  (.or (.ne (.var "old") pCOW) (.eq (.var "prot") pNONE))))
                   narrowing .skip)
                (.ite (.ne (.var "old") (.var "prot")) widening .skip)))))
        (releaseCall rel)))))

/-- Pages per CPU in the test program. -/
def K : Nat := 4

/-- What a CPU does at random in one round: the operations of the
earlier stages. -/
def dispatch (acq rel : Stmt) : Stmt :=
  .seq (.choose "op" (.lit 5))
    (.ite (.eq (.var "op") (.lit 0))
      (.ite (.ne (.var "held") (.lit 0))
        (.seq (.assign "i" (.lit 0))
        (.seq (.«while» (.lt (.var "i") (.lit K))
                (.seq (.assign "va" (.add (.var "run") (.var "i")))
                (.seq (.assign "f" (.var "va"))
                (.seq (.call "space_map(S, va, f, prot)" (map acq rel))
                      (.assign "i" (.add (.var "i") (.lit 1)))))))
              (.ghost (.assign "held" (.lit 0)))))
        .skip)
      (.ite (.eq (.var "op") (.lit 1))
        (.ite (.eq (.var "held") (.lit 0))
          (.seq (.assign "va" (.var "run"))
          (.seq (.assign "n" (.lit K))
          (.seq (.call "head = space_unmap_run(S, va, n)" (unmapRun acq rel))
                (.ghost (.assign "held" (.lit 1))))))
          .skip)
        (.ite (.lt (.var "op") (.lit 4))
          (.seq (.ite (.eq (.var "op") (.lit 2)) (.assign "T" (.var "S")) (.assign "T" (.lit 0)))
                switchCall)
          (.ite (.eq (.var "T") (.lit 0))
            (.call "space_destroy(S)" (destroy acq rel))
            .skip))))

/-- After each round, while the space exists and its run is mapped, at
random: protect the run's first page with a code chosen below nine
(read-only, writable, executable, none, copy-on-write; a choice that
is no code does nothing). `prot` keeps the code, and the next
`space_map`s of the run take it: the map's permission is whatever the
last protection chose, read-only before the first. -/
def protectHarness (acq rel : Stmt) : Stmt :=
  .ite (.and (.eq (.var "dead") (.lit 0)) (.eq (.var "held") (.lit 0)))
    (.seq (.choose "pr" (.lit 9))
    (.ite (.or (.and (.ne (.var "pr") (.lit 3)) (.lt (.var "pr") (.lit 5))) (.eq (.var "pr") pCOW))
      (.seq (.assign "va" (.var "run"))
      (.seq (.assign "prot" (.var "pr"))
            (.call "space_protect(S, va, prot)" (protect acq rel))))
      .skip))
    .skip

/-- What every CPU in the proof runs: it makes its space, `cpu + 1`
(`space_create`, the machine's `create` and the `map` of the space's
table); its run starts at page `cpu * K + 1` and its frames are its
pages; then at random it maps the run page by page, unmaps it as a
batch, switches to its space or to the kernel space, or, when it has
the kernel space loaded, destroys its space, populated or not, and
halts; and, while the run is mapped, protects its first page. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.seq (.ghost (.assign "held" (.lit 1)))
  (.seq (.assign "run" (.add (.mul .cpu (.lit K)) (.lit 1)))
  (.seq (.call "S = space_create()" (.assign "S" (.add .cpu (.lit 1))))
  (.«while» (.eq (.var "dead") (.lit 0))
    (.seq (dispatch acq rel) (protectHarness acq rel))))))

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0
/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 8000 in
theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .assign "held" (.lit 1),   -- 2
      .assign "run" (.add (.mul .cpu (.lit 4)) (.lit 1)),   -- 3
      .assign "S" (.add .cpu (.lit 1)),   -- 4
      .br (.eq (.var "dead") (.lit 0)) 136,   -- 5
      .choose "op" (.lit 5),   -- 6
      .br (.eq (.var "op") (.lit 0)) 36,   -- 7
      .br (.ne (.var "held") (.lit 0)) 35,   -- 8
      .assign "i" (.lit 0),   -- 9
      .br (.lt (.var "i") (.lit 4)) 33,   -- 10
      .assign "va" (.add (.var "run") (.var "i")),   -- 11
      .assign "f" (.var "va"),   -- 12
      .assign "l" (.var "S"),   -- 13
      .assign "me" .cpu,   -- 14
      .load "self" (Ref.at "current" (.var "me")),   -- 15
      .br .tt 22,   -- 16
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 17
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 21,   -- 18
      .jmp 22,   -- 19
      .jmp 21,   -- 20
      .jmp 16,   -- 21
      .assign "e" (.var "va"),   -- 22
      .load "x" (Ref.at "pte" (.var "e")),   -- 23
      .br (.ne (.var "x") (.lit 0)) 27,   -- 24
      .prim "space_bad_map",   -- 25
      .jmp 30,   -- 26
      .assign "word" (.var "f"),   -- 27
      .store (Ref.at "prm" (.var "e")) (.var "prot"),   -- 28
      .store (Ref.at "pte" (.var "e")) (.var "word"),   -- 29
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 30
      .assign "i" (.add (.var "i") (.lit 1)),   -- 31
      .jmp 10,   -- 32
      .assign "held" (.lit 0),   -- 33
      .jmp 35,   -- 34
      .jmp 99,   -- 35
      .br (.eq (.var "op") (.lit 1)) 75,   -- 36
      .br (.eq (.var "held") (.lit 0)) 74,   -- 37
      .assign "va" (.var "run"),   -- 38
      .assign "n" (.lit 4),   -- 39
      .br (.lt (.sym "SPACE_RUN_MAX" 16) (.var "n")) 43,   -- 40
      .prim "space_bad_run",   -- 41
      .jmp 43,   -- 42
      .assign "l" (.var "S"),   -- 43
      .assign "me" .cpu,   -- 44
      .load "self" (Ref.at "current" (.var "me")),   -- 45
      .br .tt 52,   -- 46
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 47
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 51,   -- 48
      .jmp 52,   -- 49
      .jmp 51,   -- 50
      .jmp 46,   -- 51
      .assign "head" (.sym "FRAME_NONE" 0),   -- 52
      .assign "i" (.lit 0),   -- 53
      .br (.lt (.var "i") (.var "n")) 68,   -- 54
      .assign "e" (.add (.var "va") (.var "i")),   -- 55
      .load "x" (Ref.at "pte" (.var "e")),   -- 56
      .br (.eq (.var "x") (.lit 0)) 60,   -- 57
      .prim "space_bad_unmap",   -- 58
      .jmp 66,   -- 59
      .assign "f" (.var "x"),   -- 60
      .store (Ref.at "opframe" (.add (.mul (.var "S") (.sym "SPACE_RUN_MAX" 16)) (.var "i"))) (.var "f"),   -- 61
      .store (Ref.at "opn" (.var "S")) (.add (.var "i") (.lit 1)),   -- 62
      .store (Ref.at "pte" (.var "e")) (.lit 0),   -- 63
      .store (Ref.at "next" (.var "f")) (.var "head"),   -- 64
      .assign "head" (.var "f"),   -- 65
      .assign "i" (.add (.var "i") (.lit 1)),   -- 66
      .jmp 54,   -- 67
      .fence,   -- 68
      .prim "space_flush",   -- 69
      .store (Ref.at "opn" (.var "S")) (.lit 0),   -- 70
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 71
      .assign "held" (.lit 1),   -- 72
      .jmp 74,   -- 73
      .jmp 99,   -- 74
      .br (.lt (.var "op") (.lit 4)) 84,   -- 75
      .br (.eq (.var "op") (.lit 2)) 79,   -- 76
      .assign "T" (.var "S"),   -- 77
      .jmp 80,   -- 78
      .assign "T" (.lit 0),   -- 79
      .store (Ref.at "joined" .cpu) (.add (.var "T") (.lit 1)),   -- 80
      .store (Ref.at "cr3" .cpu) (.var "T"),   -- 81
      .store (Ref.at "joined" .cpu) (.lit 0),   -- 82
      .jmp 99,   -- 83
      .br (.eq (.var "T") (.lit 0)) 99,   -- 84
      .assign "l" (.var "S"),   -- 85
      .assign "me" .cpu,   -- 86
      .load "self" (Ref.at "current" (.var "me")),   -- 87
      .br .tt 94,   -- 88
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 89
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 93,   -- 90
      .jmp 94,   -- 91
      .jmp 93,   -- 92
      .jmp 88,   -- 93
      .prim "space_destroy_check",   -- 94
      .assign "dead" (.lit 1),   -- 95
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 96
      .prim "space_root_free",   -- 97
      .jmp 99,   -- 98
      .br (.and (.eq (.var "dead") (.lit 0)) (.eq (.var "held") (.lit 0))) 135,   -- 99
      .choose "pr" (.lit 9),   -- 100
      .br (.or (.and (.ne (.var "pr") (.lit 3)) (.lt (.var "pr") (.lit 5))) (.eq (.var "pr") (.sym "SPACE_PROT_COW" 8))) 134,   -- 101
      .assign "va" (.var "run"),   -- 102
      .assign "prot" (.var "pr"),   -- 103
      .assign "l" (.var "S"),   -- 104
      .assign "me" .cpu,   -- 105
      .load "self" (Ref.at "current" (.var "me")),   -- 106
      .br .tt 113,   -- 107
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 108
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 112,   -- 109
      .jmp 113,   -- 110
      .jmp 112,   -- 111
      .jmp 107,   -- 112
      .assign "e" (.var "va"),   -- 113
      .load "x" (Ref.at "pte" (.var "e")),   -- 114
      .br (.eq (.var "x") (.lit 0)) 118,   -- 115
      .prim "space_bad_protect",   -- 116
      .jmp 132,   -- 117
      .assign "f" (.var "x"),   -- 118
      .load "old" (Ref.at "prm" (.var "e")),   -- 119
      .br (.and (.and (.ne (.var "old") (.var "prot")) (.ne (.var "old") (.sym "SPACE_PROT_NONE" 4))) (.and (.or (.ne (.var "old") (.sym "SPACE_PROT_R" 0)) (.eq (.var "prot") (.sym "SPACE_PROT_NONE" 4))) (.or (.ne (.var "old") (.sym "SPACE_PROT_COW" 8)) (.eq (.var "prot") (.sym "SPACE_PROT_NONE" 4))))) 128,   -- 120
      .assign "word" (.sub (.var "prot") (.mod (.var "prot") (.lit 4))),   -- 121
      .store (Ref.at "prm" (.var "e")) (.var "word"),   -- 122
      .fence,   -- 123
      .prim "space_flush_one",   -- 124
      .assign "pdone" (.lit 1),   -- 125
      .assign "old" (.sub (.var "prot") (.mod (.var "prot") (.lit 4))),   -- 126
      .jmp 128,   -- 127
      .br (.ne (.var "old") (.var "prot")) 132,   -- 128
      .assign "word" (.var "prot"),   -- 129
      .store (Ref.at "prm" (.var "e")) (.var "word"),   -- 130
      .jmp 132,   -- 131
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 132
      .jmp 134,   -- 133
      .jmp 135,   -- 134
      .jmp 5   -- 135
    ] := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread owns its space's lock: from a successful CAS to
the release, in the map path, the batch path and the destroy. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 18 ∧ c.l "old" = 0) ∨ c.pc = 19 ∨ (22 ≤ c.pc ∧ c.pc ≤ 30) ∨
  (c.pc = 48 ∧ c.l "old" = 0) ∨ c.pc = 49 ∨ (52 ≤ c.pc ∧ c.pc ≤ 71) ∨
  (c.pc = 90 ∧ c.l "old" = 0) ∨ c.pc = 91 ∨ (94 ≤ c.pc ∧ c.pc ≤ 96) ∨
  (c.pc = 109 ∧ c.l "old" = 0) ∨ c.pc = 110 ∨ (113 ≤ c.pc ∧ c.pc ≤ 132)

/-- A batch may be in flight on this CPU: the record may be nonempty.
From the loop's head to the record's clear. -/
def inOp (c : Cpu) : Prop := 54 ≤ c.pc ∧ c.pc ≤ 70

/-! ## Pages of a CPU

CPU `id` owns space `id + 1` and pages `pg id j` for `j < K` in it,
and its frames are its pages. The invariant speaks of them through
these predicates on the `pte`, `opframe` and `next` words, structures
so that a step that writes other words leaves each clause's statement
textually the same (kva.lean). -/

def pg (id j : Nat) : Nat := id * 4 + 1 + j

/-- The space a page of the test program belongs to, off its number. -/
def spaceOf (v : Nat) : Nat := (v - 1) / 4 + 1

theorem spaceOf_pg (id j : Nat) (hj : j < 4) : spaceOf (pg id j) = id + 1 := by
  unfold spaceOf pg; omega

/-- Pages below `m` of the run are mapped at themselves. -/
structure mappedBelow (pte : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, j < m → pte (pg id j) = pg id j
/-- Pages from `m` on are empty. -/
structure clearedFrom (pte : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, m ≤ j → j < 4 → pte (pg id j) = 0
/-- Pages below `m` are empty. -/
structure clearedBelow (pte : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, j < m → pte (pg id j) = 0
/-- Pages from `m` on are mapped at themselves. -/
structure mappedFrom (pte : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, m ≤ j → j < 4 → pte (pg id j) = pg id j
/-- The space's record slots below `m` name the run's frames in order. -/
structure recBelow (opframe : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, j < m → opframe ((id + 1) * 16 + j) = pg id j
/-- The chain link of the run's frame `j`: the frame before it, none for the first. -/
def prevOf (id j : Nat) : Nat := if j = 0 then 0 else pg id (j - 1)
/-- The chain links of the run's frames below `m` are in place. -/
structure chainBelow (next : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, j < m → next (pg id j) = prevOf id j

theorem pg_pos (id j : Nat) : pg id j ≠ 0 := by unfold pg; omega

theorem pg_inj {id j id' j' : Nat} (hj : j < 4) (hj' : j' < 4) (h : pg id j = pg id' j') : id = id' ∧ j = j' := by
  unfold pg at h; omega

theorem mappedBelow_zero {p : Nat → Nat} {id : Nat} : mappedBelow p id 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem clearedBelow_zero {p : Nat → Nat} {id : Nat} : clearedBelow p id 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem recBelow_zero {p : Nat → Nat} {id : Nat} : recBelow p id 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem chainBelow_zero {p : Nat → Nat} {id : Nat} : chainBelow p id 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem clearedFrom_four {p : Nat → Nat} {id m : Nat} (hm : 4 ≤ m) : clearedFrom p id m :=
  ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' hm))⟩
theorem mappedFrom_four {p : Nat → Nat} {id m : Nat} (hm : 4 ≤ m) : mappedFrom p id m :=
  ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' hm))⟩
theorem mappedFrom_of_below {p : Nat → Nat} {id m : Nat} (hm : 4 ≤ m) (h : mappedBelow p id m) : mappedFrom p id 0 :=
  ⟨fun j _ hj => h.h j (Nat.lt_of_lt_of_le hj hm)⟩
theorem clearedFrom_of_below {p : Nat → Nat} {id m : Nat} (hm : 4 ≤ m) (h : clearedBelow p id m) : clearedFrom p id 0 :=
  ⟨fun j _ hj => h.h j (Nat.lt_of_lt_of_le hj hm)⟩

theorem mappedBelow_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat}
    (hm : m ≤ 4) : mappedBelow p' id m ↔ mappedBelow p id m := by
  constructor
  · intro hh; exact ⟨fun j hj => by rw [← h j (by omega)]; exact hh.h j hj⟩
  · intro hh; exact ⟨fun j hj => by rw [h j (by omega)]; exact hh.h j hj⟩
theorem clearedFrom_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat} :
    clearedFrom p' id m ↔ clearedFrom p id m := by
  constructor
  · intro hh; exact ⟨fun j hj hj4 => by rw [← h j hj4]; exact hh.h j hj hj4⟩
  · intro hh; exact ⟨fun j hj hj4 => by rw [h j hj4]; exact hh.h j hj hj4⟩
theorem clearedBelow_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat}
    (hm : m ≤ 4) : clearedBelow p' id m ↔ clearedBelow p id m := by
  constructor
  · intro hh; exact ⟨fun j hj => by rw [← h j (by omega)]; exact hh.h j hj⟩
  · intro hh; exact ⟨fun j hj => by rw [h j (by omega)]; exact hh.h j hj⟩
theorem mappedFrom_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat} :
    mappedFrom p' id m ↔ mappedFrom p id m := by
  constructor
  · intro hh; exact ⟨fun j hj hj4 => by rw [← h j hj4]; exact hh.h j hj hj4⟩
  · intro hh; exact ⟨fun j hj hj4 => by rw [h j hj4]; exact hh.h j hj hj4⟩
theorem recBelow_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 16 → p' ((id + 1) * 16 + j) = p ((id + 1) * 16 + j))
    {m : Nat} (hm : m ≤ 4) : recBelow p' id m ↔ recBelow p id m := by
  constructor
  · intro hh; exact ⟨fun j hj => by rw [← h j (by omega)]; exact hh.h j hj⟩
  · intro hh; exact ⟨fun j hj => by rw [h j (by omega)]; exact hh.h j hj⟩
theorem chainBelow_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat}
    (hm : m ≤ 4) : chainBelow p' id m ↔ chainBelow p id m := by
  constructor
  · intro hh; exact ⟨fun j hj => by rw [← h j (by omega)]; exact hh.h j hj⟩
  · intro hh; exact ⟨fun j hj => by rw [h j (by omega)]; exact hh.h j hj⟩

/-- A word of the store other than the one written. -/
theorem Store.set_other (g : Store) (n : String) (i v : Nat) (n' : String) (h : n' ≠ n) :
    g.set n i v n' = g n' := by
  funext i'; simp [Store.set_def, h]

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 136
  dead : c.pc ≠ 20 ∧ c.pc ≠ 25 ∧ c.pc ≠ 26 ∧ c.pc ≠ 41 ∧ c.pc ≠ 42 ∧ c.pc ≠ 50 ∧ c.pc ≠ 58 ∧ c.pc ≠ 59 ∧ c.pc ≠ 92
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me : ((15 ≤ c.pc ∧ c.pc ≤ 32) ∨ (45 ≤ c.pc ∧ c.pc ≤ 73) ∨ (87 ≤ c.pc ∧ c.pc ≤ 98) ∨
        (106 ≤ c.pc ∧ c.pc ≤ 133)) → c.l "me" = c.id
  self : ((16 ≤ c.pc ∧ c.pc ≤ 32) ∨ (46 ≤ c.pc ∧ c.pc ≤ 73) ∨ (88 ≤ c.pc ∧ c.pc ≤ 98) ∨
          (107 ≤ c.pc ∧ c.pc ≤ 133)) → c.l "self" = c.id + 1
  lS : ((14 ≤ c.pc ∧ c.pc ≤ 32) ∨ (44 ≤ c.pc ∧ c.pc ≤ 73) ∨ (86 ≤ c.pc ∧ c.pc ≤ 98) ∨
        (105 ≤ c.pc ∧ c.pc ≤ 133)) → c.l "l" = c.id + 1
  holds : holdsL c → g "owner" (c.id + 1) = c.id + 1
  run : 4 ≤ c.pc → c.l "run" = c.id * 4 + 1
  sp : 5 ≤ c.pc → c.l "S" = c.id + 1
  heldInit : c.pc ≤ 2 → c.l "held" = 0
  held3 : (c.pc = 3 ∨ c.pc = 4) → c.l "held" = 1
  heldVal : c.l "held" = 0 ∨ c.l "held" = 1
  pteUnborn : c.pc ≤ 4 → clearedFrom (g "pte") c.id 0
  /-- The run is mapped or unmapped as `held` says, outside the two
  bodies and the ghost updates after them. -/
  ownM : 5 ≤ c.pc → ¬ (10 ≤ c.pc ∧ c.pc ≤ 33) → ¬ (54 ≤ c.pc ∧ c.pc ≤ 72) → c.l "held" = 0 →
    mappedFrom (g "pte") c.id 0
  ownC : 5 ≤ c.pc → ¬ (10 ≤ c.pc ∧ c.pc ≤ 33) → ¬ (54 ≤ c.pc ∧ c.pc ≤ 72) → c.l "held" ≠ 0 →
    clearedFrom (g "pte") c.id 0
  -- the ghost switch words: the loaded space is the kernel's or this
  -- CPU's own; the joined word is empty outside the switch's middle
  cr3Val : g "cr3" c.id = 0 ∨ g "cr3" c.id = c.id + 1
  joined0 : ¬ (c.pc = 81 ∨ c.pc = 82) → g "joined" c.id = 0
  joinedT : (c.pc = 81 ∨ c.pc = 82) → g "joined" c.id = c.l "T" + 1
  tVal : (c.pc = 78 ∨ (80 ≤ c.pc ∧ c.pc ≤ 82)) → c.l "T" = 0 ∨ c.l "T" = c.id + 1
  tOwn : c.pc = 78 → c.l "T" = c.id + 1
  cr3T : c.pc = 82 → g "cr3" c.id = c.l "T"
  /-- Outside the switch's middle the last target is the loaded space. -/
  tCr3 : c.pc ≠ 78 → c.pc ≠ 80 → c.pc ≠ 81 → c.l "T" = g "cr3" c.id
  -- the space's life: `dead` is set by the destroy (pc 95), after
  -- which the CPU halts; the destroy runs with the kernel space loaded
  dead0 : (c.pc ≤ 4 ∨ (6 ≤ c.pc ∧ c.pc ≤ 95)) → c.l "dead" = 0
  dead1 : ((96 ≤ c.pc ∧ c.pc ≤ 98) ∨ c.pc = 136) → c.l "dead" = 1
  deadVal : c.l "dead" = 0 ∨ c.l "dead" = 1
  deadCr3 : c.l "dead" = 1 → g "cr3" c.id = 0
  desCr3 : (85 ≤ c.pc ∧ c.pc ≤ 98) → g "cr3" c.id = 0
  -- the record is empty outside the batch
  opnZero : ¬ (54 ≤ c.pc ∧ c.pc ≤ 70) → g "opn" (c.id + 1) = 0
  -- the map loop
  mapHeld : (9 ≤ c.pc ∧ c.pc ≤ 33) → c.l "held" = 1
  mapI : (11 ≤ c.pc ∧ c.pc ≤ 31) → c.l "i" < 4
  mapI4 : (c.pc = 10 ∨ c.pc = 32 ∨ c.pc = 33) → c.l "i" ≤ 4
  mapI32 : c.pc = 33 → c.l "i" = 4
  mapLo : ((10 ≤ c.pc ∧ c.pc ≤ 29) ∨ (32 ≤ c.pc ∧ c.pc ≤ 33)) → mappedBelow (g "pte") c.id (c.l "i")
  mapHi : ((10 ≤ c.pc ∧ c.pc ≤ 29) ∨ (32 ≤ c.pc ∧ c.pc ≤ 33)) → clearedFrom (g "pte") c.id (c.l "i")
  mapLo' : (30 ≤ c.pc ∧ c.pc ≤ 31) → mappedBelow (g "pte") c.id (c.l "i" + 1)
  mapHi' : (30 ≤ c.pc ∧ c.pc ≤ 31) → clearedFrom (g "pte") c.id (c.l "i" + 1)
  mapVa : (12 ≤ c.pc ∧ c.pc ≤ 31) → c.l "va" = pg c.id (c.l "i")
  mapF : (13 ≤ c.pc ∧ c.pc ≤ 30) → c.l "f" = pg c.id (c.l "i")
  mapE : (23 ≤ c.pc ∧ c.pc ≤ 30) → c.l "e" = pg c.id (c.l "i")
  mapX : (24 ≤ c.pc ∧ c.pc ≤ 27) → c.l "x" = 0
  mapW : (c.pc = 28 ∨ c.pc = 29) → c.l "word" = pg c.id (c.l "i")
  -- the batch
  unHeld0 : (38 ≤ c.pc ∧ c.pc ≤ 72) → c.l "held" = 0
  unVa : (39 ≤ c.pc ∧ c.pc ≤ 72) → c.l "va" = c.id * 4 + 1
  unN : (40 ≤ c.pc ∧ c.pc ≤ 72) → c.l "n" = 4
  unI : (55 ≤ c.pc ∧ c.pc ≤ 66) → c.l "i" < 4
  unI4 : (c.pc = 54 ∨ c.pc = 67) → c.l "i" ≤ 4
  unIEnd : (68 ≤ c.pc ∧ c.pc ≤ 72) → c.l "i" = 4
  unLo : ((54 ≤ c.pc ∧ c.pc ≤ 63) ∨ (67 ≤ c.pc ∧ c.pc ≤ 71)) → clearedBelow (g "pte") c.id (c.l "i")
  unHi : ((54 ≤ c.pc ∧ c.pc ≤ 63) ∨ (67 ≤ c.pc ∧ c.pc ≤ 71)) → mappedFrom (g "pte") c.id (c.l "i")
  unLo' : (64 ≤ c.pc ∧ c.pc ≤ 66) → clearedBelow (g "pte") c.id (c.l "i" + 1)
  unHi' : (64 ≤ c.pc ∧ c.pc ≤ 66) → mappedFrom (g "pte") c.id (c.l "i" + 1)
  unAll : c.pc = 72 → clearedFrom (g "pte") c.id 0
  unRec : ((54 ≤ c.pc ∧ c.pc ≤ 61) ∨ (67 ≤ c.pc ∧ c.pc ≤ 71)) → recBelow (g "opframe") c.id (c.l "i")
  unRec' : (62 ≤ c.pc ∧ c.pc ≤ 66) → recBelow (g "opframe") c.id (c.l "i" + 1)
  unOpn : ((54 ≤ c.pc ∧ c.pc ≤ 62) ∨ (67 ≤ c.pc ∧ c.pc ≤ 70)) → g "opn" (c.id + 1) = c.l "i"
  unOpn' : (63 ≤ c.pc ∧ c.pc ≤ 66) → g "opn" (c.id + 1) = c.l "i" + 1
  unChain : ((54 ≤ c.pc ∧ c.pc ≤ 64) ∨ (67 ≤ c.pc ∧ c.pc ≤ 72)) → chainBelow (g "next") c.id (c.l "i")
  unChain' : (65 ≤ c.pc ∧ c.pc ≤ 66) → chainBelow (g "next") c.id (c.l "i" + 1)
  unHead0 : c.pc = 53 → c.l "head" = 0
  unHead : ((54 ≤ c.pc ∧ c.pc ≤ 65) ∨ (67 ≤ c.pc ∧ c.pc ≤ 72)) → c.l "head" = prevOf c.id (c.l "i")
  unHead' : c.pc = 66 → c.l "head" = pg c.id (c.l "i")
  unE : (56 ≤ c.pc ∧ c.pc ≤ 63) → c.l "e" = pg c.id (c.l "i")
  unX : (57 ≤ c.pc ∧ c.pc ≤ 60) → c.l "x" = pg c.id (c.l "i")
  unF : (61 ≤ c.pc ∧ c.pc ≤ 65) → c.l "f" = pg c.id (c.l "i")
  -- the protection: its dead pcs, the window in which the run is mapped
  -- and the space exists, the first page's names, and the entry's
  -- permission word against `old` through the narrowing and the widening
  dead2 : c.pc ≠ 111 ∧ c.pc ≠ 116 ∧ c.pc ≠ 117
  pLive : (100 ≤ c.pc ∧ c.pc ≤ 134) → c.l "held" = 0 ∧ c.l "dead" = 0
  pVa : (103 ≤ c.pc ∧ c.pc ≤ 132) → c.l "va" = pg c.id 0
  pE : (114 ≤ c.pc ∧ c.pc ≤ 132) → c.l "e" = pg c.id 0
  pX : (115 ≤ c.pc ∧ c.pc ≤ 132) → c.l "x" = pg c.id 0
  pPr5 : (101 ≤ c.pc ∧ c.pc ≤ 103) → c.l "pr" < 9
  pPr : (102 ≤ c.pc ∧ c.pc ≤ 103) → VM.Prot.Code (c.l "pr")
  /-- `prot` is a code at every pc: the last protection's, which the
  next maps take; read-only before the first. (`Code` is kept folded:
  the closers' `omega` would case on its disjunction at every goal.) -/
  protC : VM.Prot.Code (c.l "prot")
  pPrm0 : VM.Prot.Code (g "prm" (pg c.id 0))
  pOld0 : (121 ≤ c.pc ∧ c.pc ≤ 122) → c.l "old" ≠ 4
  pOld1 : (120 ≤ c.pc ∧ c.pc ≤ 122) → g "prm" (pg c.id 0) = c.l "old"
  pOld2 : (123 ≤ c.pc ∧ c.pc ≤ 126) → g "prm" (pg c.id 0) = c.l "prot" - c.l "prot" % 4
  pOld3 : (127 ≤ c.pc ∧ c.pc ≤ 130) → g "prm" (pg c.id 0) = c.l "old"
  pOld4 : c.pc = 127 → c.l "old" = c.l "prot" - c.l "prot" % 4
  pOld5 : c.pc = 128 → c.l "old" = 4 ∨ c.l "old" = c.l "prot" ∨ ((c.l "old" = 0 ∨ c.l "old" = 8) ∧ c.l "prot" ≠ 4)
  pOld6 : (c.pc = 129 ∨ c.pc = 130) → c.l "old" = 4 ∨ ((c.l "old" = 0 ∨ c.l "old" = 8) ∧ c.l "prot" ≠ 4)
  pWord1 : c.pc = 122 → c.l "word" = c.l "prot" - c.l "prot" % 4
  pWord2 : c.pc = 130 → c.l "word" = c.l "prot"

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  /-- An entry that names a frame is a page of some CPU's run. -/
  pteCpu : ∀ v, s.g "pte" v ≠ 0 → ∃ c : Fin n, ∃ j, j < 4 ∧ v = pg c.val j

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor <;> simp [init, holdsL, inOp, VM.Prot.Code] <;> exact ⟨fun _ _ _ => rfl⟩
  pteCpu := fun v hv => absurd rfl hv

theorem Inv.id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

/-- Another CPU's pages are not this CPU's. -/
theorem pg_ne_of_id {id id' j j' : Nat} (hne : id ≠ id') (hj : j < 4) (hj' : j' < 4) : pg id j ≠ pg id' j' :=
  fun e => hne (pg_inj hj hj' e).1

/-- Another CPU's record slots are not this CPU's. -/
theorem slot_ne_of_id {id id' j j' : Nat} (hne : id ≠ id') (hj : j < 16) (hj' : j' < 16) :
    (id + 1) * 16 + j ≠ (id' + 1) * 16 + j' := by omega

/-- CpuOK survives a change of globals that leaves this CPU's own
words alone: its `current`, its lock word, its switch words, its
pages' entries and links, and its space's record. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : g' "owner" (c.id + 1) = g "owner" (c.id + 1))
    (hcr3 : g' "cr3" c.id = g "cr3" c.id)
    (hjoined : g' "joined" c.id = g "joined" c.id)
    (hpte : ∀ j, j < 4 → g' "pte" (pg c.id j) = g "pte" (pg c.id j))
    (hnext : ∀ j, j < 4 → g' "next" (pg c.id j) = g "next" (pg c.id j))
    (hopf : ∀ j, j < 16 → g' "opframe" ((c.id + 1) * 16 + j) = g "opframe" ((c.id + 1) * 16 + j))
    (hopn : g' "opn" (c.id + 1) = g "opn" (c.id + 1))
    (hprm : ∀ j, j < 4 → g' "prm" (pg c.id j) = g "prm" (pg c.id j)) : CpuOK g' c where
  pcMax := h.pcMax
  dead := h.dead
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lS := h.lS
  holds := fun hh => by rw [hown]; exact h.holds hh
  run := h.run
  sp := h.sp
  heldInit := h.heldInit
  held3 := h.held3
  heldVal := h.heldVal
  pteUnborn := fun hp => (clearedFrom_congr hpte).2 (h.pteUnborn hp)
  ownM := fun h1 h2 h3 h0 => (mappedFrom_congr hpte).2 (h.ownM h1 h2 h3 h0)
  ownC := fun h1 h2 h3 h0 => (clearedFrom_congr hpte).2 (h.ownC h1 h2 h3 h0)
  cr3Val := by rw [hcr3]; exact h.cr3Val
  joined0 := fun hp => by rw [hjoined]; exact h.joined0 hp
  joinedT := fun hp => by rw [hjoined]; exact h.joinedT hp
  tVal := h.tVal
  tOwn := h.tOwn
  cr3T := fun hp => by rw [hcr3]; exact h.cr3T hp
  tCr3 := fun h1 h2 h3 => by rw [hcr3]; exact h.tCr3 h1 h2 h3
  dead0 := h.dead0
  dead1 := h.dead1
  deadVal := h.deadVal
  deadCr3 := fun hd => by rw [hcr3]; exact h.deadCr3 hd
  desCr3 := fun hp => by rw [hcr3]; exact h.desCr3 hp
  opnZero := fun hp => by rw [hopn]; exact h.opnZero hp
  mapHeld := h.mapHeld
  mapI := h.mapI
  mapI4 := h.mapI4
  mapI32 := h.mapI32
  mapLo := fun hp => (mappedBelow_congr hpte (by have := h.mapI; have := h.mapI4; omega)).2 (h.mapLo hp)
  mapHi := fun hp => (clearedFrom_congr hpte).2 (h.mapHi hp)
  mapLo' := fun hp => (mappedBelow_congr hpte (by have := h.mapI (by omega); omega)).2 (h.mapLo' hp)
  mapHi' := fun hp => (clearedFrom_congr hpte).2 (h.mapHi' hp)
  mapVa := h.mapVa
  mapF := h.mapF
  mapE := h.mapE
  mapX := h.mapX
  mapW := h.mapW
  unHeld0 := h.unHeld0
  unVa := h.unVa
  unN := h.unN
  unI := h.unI
  unI4 := h.unI4
  unIEnd := h.unIEnd
  unLo := fun hp => (clearedBelow_congr hpte (by have := h.unI; have := h.unI4; have := h.unIEnd; omega)).2 (h.unLo hp)
  unHi := fun hp => (mappedFrom_congr hpte).2 (h.unHi hp)
  unLo' := fun hp => (clearedBelow_congr hpte (by have := h.unI (by omega); omega)).2 (h.unLo' hp)
  unHi' := fun hp => (mappedFrom_congr hpte).2 (h.unHi' hp)
  unAll := fun hp => (clearedFrom_congr hpte).2 (h.unAll hp)
  unRec := fun hp => (recBelow_congr hopf (by have := h.unI; have := h.unI4; have := h.unIEnd; omega)).2 (h.unRec hp)
  unRec' := fun hp => (recBelow_congr hopf (by have := h.unI (by omega); omega)).2 (h.unRec' hp)
  unOpn := fun hp => by rw [hopn]; exact h.unOpn hp
  unOpn' := fun hp => by rw [hopn]; exact h.unOpn' hp
  unChain := fun hp => (chainBelow_congr hnext (by have := h.unI; have := h.unI4; have := h.unIEnd; omega)).2 (h.unChain hp)
  unChain' := fun hp => (chainBelow_congr hnext (by have := h.unI (by omega); omega)).2 (h.unChain' hp)
  unHead0 := h.unHead0
  unHead := h.unHead
  unHead' := h.unHead'
  unE := h.unE
  unX := h.unX
  unF := h.unF
  dead2 := h.dead2
  pLive := h.pLive
  pVa := h.pVa
  pE := h.pE
  pX := h.pX
  pPr5 := h.pPr5
  pPr := h.pPr
  protC := h.protC
  pPrm0 := by rw [hprm 0 (by omega)]; exact h.pPrm0
  pOld0 := h.pOld0
  pOld1 := fun hp => by rw [hprm 0 (by omega)]; exact h.pOld1 hp
  pOld2 := fun hp => by rw [hprm 0 (by omega)]; exact h.pOld2 hp
  pOld3 := fun hp => by rw [hprm 0 (by omega)]; exact h.pOld3 hp
  pOld4 := h.pOld4
  pOld5 := h.pOld5
  pOld6 := h.pOld6
  pWord1 := h.pWord1
  pWord2 := h.pWord2

/-- The words the invariant reads. -/
def relevant (w : String) : Prop :=
  w = "current" ∨ w = "owner" ∨ w = "pte" ∨ w = "opframe" ∨ w = "opn" ∨ w = "next" ∨ w = "cr3" ∨ w = "joined" ∨ w = "prm"

/-- A step by `k` that changes, among the relevant words, only words
of `k`'s own: its `current`, switch words and lock word. -/
theorem Inv.local (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, relevant w → ¬ ((w = "current" ∨ w = "cr3" ∨ w = "joined") ∧ i = (s.cpu k).id) →
          ¬ (w = "owner" ∧ i = (s.cpu k).id + 1) → g' w i = s.g w i)
    (hok : CpuOK g' c') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨ids_upd' h k c' hid, fun c => ?_, fun v hv => ?_⟩
  · by_cases hck : c = k
    · subst hck; simpa [upd_same] using hok
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      refine (h.cpu c).frame (hg _ _ (by simp [relevant]) (fun e => hne e.2) (by simp))
        (hg _ _ (by simp [relevant]) (by simp) (fun e => hne (by omega)))
        (hg _ _ (by simp [relevant]) (fun e => hne e.2) (by simp))
        (hg _ _ (by simp [relevant]) (fun e => hne e.2) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
  · exact h.pteCpu v (by rw [← hg "pte" v (by simp [relevant]) (by simp) (by simp)]; exact hv)

/-! ## Closers -/

/-- A chosen value is below its bound. -/
theorem choose_lt (v n : Nat) (h : 0 < n) : (if v < n then v else 0) < n := by
  by_cases hv : v < n
  · rw [ite_eq_left hv]; exact hv
  · rw [ite_eq_right hv]; exact h

set_option hygiene false in
/-- `k`'s CpuOK at a plain pc: the ranges by arithmetic, the page
predicates from its old clauses, the rest from the instruction. -/
macro "sp_ok " hp:ident : tactic =>
  `(tactic| (have ⟨kpcMax, kdead, kcur, kme, kself, klS, kholds, krun, ksp, kheldInit, kheld3, kheldVal, kpteUnborn,
                   kownM, kownC, kcr3Val, kjoined0, kjoinedT, ktVal, ktOwn, kcr3T, ktCr3, kdead0, kdead1, kdeadVal,
                   kdeadCr3, kdesCr3, kopnZero,
                   kmapHeld, kmapI, kmapI4, kmapI32, kmapLo, kmapHi, kmapLo', kmapHi', kmapVa, kmapF, kmapE, kmapX, kmapW,
                   kunHeld0, kunVa, kunN, kunI, kunI4, kunIEnd, kunLo, kunHi, kunLo', kunHi', kunAll, kunRec, kunRec',
                   kunOpn, kunOpn', kunChain, kunChain', kunHead0, kunHead, kunHead', kunE, kunX, kunF,
                   kdead2, kpLive, kpVa, kpE, kpX, kpPr5, kpPr, kprotC, kpPrm0, kpOld0, kpOld1, kpOld2, kpOld3, kpOld4, kpOld5, kpOld6, kpWord1, kpWord2⟩ := hk
             constructor <;> (try intro hh) <;> (try intro hh2) <;> (try intro hh3) <;> (try intro hh4) <;>
               simp only [$hp:ident, holdsL, inOp, upd_apply, Store.set_other, Store.set_def, String.reduceEq, ↓reduceIte,
                          ite_true, ite_false, true_and, and_true, false_and, and_false, false_or, or_false,
                          Nat.add_eq, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ne_eq,
                          true_implies, false_implies, imp_self, forall_const, not_true_eq_false,
                          not_false_eq_true, and_imp, pg, prevOf, Nat.add_one_ne_zero, Nat.succ_ne_zero,
                          Nat.add_sub_cancel] at * <;>
               first | omega | assumption | apply mappedBelow_zero | apply clearedBelow_zero | apply recBelow_zero
                     | apply chainBelow_zero | (apply clearedFrom_four; omega) | (apply mappedFrom_four; omega)
                     | (apply choose_lt; omega)
                     | (apply kownM; omega) | (apply kownC; omega)
                     | (split <;> assumption) | (simp only [VM.Prot.Code] at * <;> omega)))

set_option hygiene false in
/-- The obligations of `Inv.local` at a pc that writes no relevant
word; `k`'s CpuOK by `sp_ok`. -/
macro "sp_close " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?hg ?hok
             case hg => intro w i hw _ _; first | rfl | (rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
             case hok => sp_ok $hp))

set_option hygiene false in
macro "sp_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch2 " hp:ident hc:ident hc2:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
             simp only [$hc:ident, $hc2:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl,
                        or_true, true_or, or_false, false_or]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch3 " hp:ident hc:ident hc2:ident hc3:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
             simp only [$hc:ident, $hc2:ident, $hc3:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl,
                        or_true, true_or, or_false, false_or, Nat.reduceEqDiff]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch4 " hp:ident hc:ident hc2:ident hc3:ident hc4:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
             simp only [$hc:ident, $hc2:ident, $hc3:ident, $hc4:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl,
                        or_true, true_or, or_false, false_or, Nat.reduceEqDiff]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch5 " hp:ident hc:ident hc2:ident hc3:ident hc4:ident hc5:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
             simp only [$hc:ident, $hc2:ident, $hc3:ident, $hc4:ident, $hc5:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl,
                        or_true, true_or, or_false, false_or, Nat.reduceEqDiff]
             sp_close $hp))

/-! ## The special steps -/

/-- pc 0: this CPU's `current` word. -/
theorem Inv.cur0 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  refine Inv.local k _ _ h rfl ?_ ?_
  · intro w i hw hne _
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Store.set_def, true_and]
      by_cases e : i = (s.cpu k).id
      · exact absurd ⟨by simp, e⟩ hne
      · simp [e]
    all_goals simp [Store.set_def]
  · sp_ok hp

set_option maxHeartbeats 1000000 in
/-- The CAS on the space's lock word, at pcs 17, 47, 89 and 108: if the
lock was free this CPU is the holder. -/
theorem Inv.cas (k : Fin n) (v : Nat)
    (h : Inv s) (hp : (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 108) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl := hk.lS (by omega)
  have hself := hk.self (by omega)
  rcases hp with hp | hp | hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    simp only [hl]
    by_cases e : s.g "owner" ((s.cpu k).id + 1) = 0
    · simp only [e, ite_true]
      refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) ?_
      sp_ok hp
    · simp only [e, ite_false]
      refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) ?_
      sp_ok hp

set_option maxHeartbeats 4000000 in
/-- The release, at pcs 30, 71, 96 and 132. After the batch's release the
whole run is empty. -/
theorem Inv.release (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 71 ∨ (s.cpu k).pc = 96 ∨ (s.cpu k).pc = 132) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl := hk.lS (by omega)
  rcases hp with hp | hp | hp | hp
  · step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    simp only [hl]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) ?_
    sp_ok hp
  rotate_left
  · step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    simp only [hl]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) ?_
    sp_ok hp
  · step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    simp only [hl]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) ?_
    sp_ok hp
  · have hall : clearedFrom (s.g "pte") (s.cpu k).id 0 :=
      clearedFrom_of_below (by have := hk.unIEnd (by omega); omega) (hk.unLo (by omega))
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    simp only [hl]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) ?_
    sp_ok hp

/-- pc 33: the map loop is done, the whole run is mapped; `held` says so. -/
theorem Inv.mapDone (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 33) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hall : mappedFrom (s.g "pte") (s.cpu k).id 0 :=
    mappedFrom_of_below (by have := hk.mapI32 hp; omega) (hk.mapLo (by omega))
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  sp_close hp

set_option maxHeartbeats 4000000 in
/-- pcs 15, 45, 87 and 106: `self` is this CPU's thread, read through `me`. -/
theorem Inv.loadSelf (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 15 ∨ (s.cpu k).pc = 45 ∨ (s.cpu k).pc = 87 ∨ (s.cpu k).pc = 106) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hme := hk.me (by omega)
  rcases hp with hp | hp | hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    simp only [hme]
    sp_close hp

/-- pc 23: the entry of page `i` of the run is read through `e`; it is
empty, as the pages from `i` on are. -/
theorem Inv.loadXMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 23) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.mapE (by omega)
  have hi := hk.mapI (by omega)
  have hx : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = 0 := (hk.mapHi (by omega)).h _ (Nat.le_refl _) hi
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [he, hx]
  sp_close hp

/-- pc 56: the entry of page `i` of the run is read through `e`; it
names the page, as the pages from `i` on do. -/
theorem Inv.loadXUn (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 56) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.unE (by omega)
  have hi := hk.unI (by omega)
  have hx : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unHi (by omega)).h _ (Nat.le_refl _) hi
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [he, hx]
  sp_close hp

/-- After `k` writes an entry of its own page: no other CPU's pages change. -/
theorem other_pte {g : Store} {id a w : Nat} (c : Fin n) (hid : (s.cpu c).id ≠ id) (ha : a = pg id ((s.cpu k).l "i"))
    (hi : (s.cpu k).l "i" < 4) :
    ∀ j, j < 4 → (g.set "pte" a w) "pte" (pg (s.cpu c).id j) = g "pte" (pg (s.cpu c).id j) := by
  intro j hj
  simp only [Store.set_def, true_and]
  have : pg (s.cpu c).id j ≠ a := by rw [ha]; exact pg_ne_of_id hid hj hi
  simp [this]

set_option hygiene false in
/-- The frame of another CPU `c` after `k` wrote one of its own words:
every hypothesis of `CpuOK.frame` by `simp`, the one the write could
touch by the given tactic. -/
macro "sp_frame " c:ident tac:tactic : tactic =>
  `(tactic| (refine (h.cpu $c).frame ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
             first | (simp [Store.set_def]; done) | (intro j hj; simp [Store.set_def]; done) | ($tac:tactic)))

/-- pc 29: the entry of page `i` of the run comes to name its frame. -/
theorem Inv.storeMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 29) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.mapE (by omega)
  have hw := hk.mapW (Or.inr hp)
  have hi := hk.mapI (by omega)
  have hlo := hk.mapLo (by omega)
  have hhi := hk.mapHi (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [he, hw]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hlo' : mappedBelow ((s.g.set "pte" (pg (s.cpu c).id ((s.cpu c).l "i")) (pg (s.cpu c).id ((s.cpu c).l "i"))) "pte")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj => ?_⟩
        simp only [Store.set_def, true_and]
        by_cases hj' : j = (s.cpu c).l "i"
        · subst hj'; simp
        · have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => hj' (pg_inj (by omega) hi e).2
          simp only [this, ite_false]; exact hlo.h j (by omega)
      have hhi' : clearedFrom ((s.g.set "pte" (pg (s.cpu c).id ((s.cpu c).l "i")) (pg (s.cpu c).id ((s.cpu c).l "i"))) "pte")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj hj4 => ?_⟩
        simp only [Store.set_def, true_and]
        have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => by have := (pg_inj hj4 hi e).2; omega
        simp only [this, ite_false]; exact hhi.h j (by omega) hj4
      sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (exact other_pte c hne rfl hi)
  · simp only [Store.set_def] at hv
    by_cases e : v = pg (s.cpu k).id ((s.cpu k).l "i")
    · exact ⟨k, (s.cpu k).l "i", hi, by rw [e, hidk]⟩
    · simp [e] at hv; exact h.pteCpu v hv

/-- pc 63: the clear of page `i` of the run. -/
theorem Inv.storeClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 63) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.unE (by omega)
  have hi := hk.unI (by omega)
  have hlo := hk.unLo (by omega)
  have hhi := hk.unHi (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [he]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hlo' : clearedBelow ((s.g.set "pte" (pg (s.cpu c).id ((s.cpu c).l "i")) 0) "pte")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj => ?_⟩
        simp only [Store.set_def, true_and]
        by_cases hj' : j = (s.cpu c).l "i"
        · subst hj'; simp
        · have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => hj' (pg_inj (by omega) hi e).2
          simp only [this, ite_false]; exact hlo.h j (by omega)
      have hhi' : mappedFrom ((s.g.set "pte" (pg (s.cpu c).id ((s.cpu c).l "i")) 0) "pte")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj hj4 => ?_⟩
        simp only [Store.set_def, true_and]
        have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => by have := (pg_inj hj4 hi e).2; omega
        simp only [this, ite_false]; exact hhi.h j (by omega) hj4
      sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (exact other_pte c hne rfl hi)
  · simp only [Store.set_def] at hv
    by_cases e : v = pg (s.cpu k).id ((s.cpu k).l "i")
    · simp [e] at hv
    · simp [e] at hv; exact h.pteCpu v hv

/-- pc 61: slot `i` of the space's record comes to name frame `i` of the run. -/
theorem Inv.opSet (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 61) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hf := hk.unF (by omega)
  have hi := hk.unI (by omega)
  have hS := hk.sp (by omega)
  have hrec := hk.unRec (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [hf, hS]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hrec' : recBelow ((s.g.set "opframe" (((s.cpu c).id + 1) * 16 + (s.cpu c).l "i") (pg (s.cpu c).id ((s.cpu c).l "i"))) "opframe")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj => ?_⟩
        simp only [Store.set_def, true_and]
        by_cases hj' : j = (s.cpu c).l "i"
        · subst hj'; simp
        · have : ((s.cpu c).id + 1) * 16 + j ≠ ((s.cpu c).id + 1) * 16 + (s.cpu c).l "i" := by omega
          simp only [this, ite_false]; exact hrec.h j (by omega)
      sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (intro j hj; simp only [Store.set_def, true_and]; split <;> first | rfl | (exfalso; omega))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

/-- pc 62: the record grows by the slot; the frame is still mapped. -/
theorem Inv.opGrow (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 62) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hS := hk.sp (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [hS]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (simp only [Store.set_def, true_and]; split <;> first | rfl | (exfalso; omega))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

/-- pc 64: frame `i` of the run is linked behind the chain's head. -/
theorem Inv.link (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 64) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hf := hk.unF (by omega)
  have hi := hk.unI (by omega)
  have hhead := hk.unHead (by omega)
  have hchain := hk.unChain (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [hf, hhead]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hchain' : chainBelow ((s.g.set "next" (pg (s.cpu c).id ((s.cpu c).l "i")) (prevOf (s.cpu c).id ((s.cpu c).l "i"))) "next")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj => ?_⟩
        simp only [Store.set_def, true_and]
        by_cases hj' : j = (s.cpu c).l "i"
        · subst hj'; simp
        · have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => hj' (pg_inj (by omega) hi e).2
          simp only [this, ite_false]; exact hchain.h j (by omega)
      sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (intro j hj; simp only [Store.set_def, true_and, pg]; split <;> first | rfl | (exfalso; omega))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

/-- pc 70: the record is empty again. -/
theorem Inv.opClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 70) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hS := hk.sp (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [hS]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (simp only [Store.set_def, true_and]; split <;> first | rfl | (exfalso; omega))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

set_option maxHeartbeats 1000000 in
/-- The switch's three ghost stores, pcs 80, 81 and 82: this CPU's own
switch words. -/
theorem Inv.switch (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 80 ∨ (s.cpu k).pc = 81 ∨ (s.cpu k).pc = 82) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have htv := hk.tVal (by omega)
  have hg : ∀ (w' : String) (val : Nat), (w' = "cr3" ∨ w' = "joined") →
      ∀ w i, relevant w → ¬ ((w = "current" ∨ w = "cr3" ∨ w = "joined") ∧ i = (s.cpu k).id) →
      ¬ (w = "owner" ∧ i = (s.cpu k).id + 1) → (s.g.set w' (s.cpu k).id val) w i = s.g w i := by
    intro w' val hw' w i _ hne _
    simp only [Store.set_def]
    by_cases hw : w = w'
    · subst hw
      by_cases e : i = (s.cpu k).id
      · exact absurd ⟨by rcases hw' with rfl | rfl <;> simp, e⟩ hne
      · simp [e]
    · simp [hw]
  rcases hp with hp | hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    refine Inv.local k _ _ h rfl (hg _ _ (by simp)) ?_
    sp_ok hp

/-- pc 114: the entry of the run's first page is read through `e`; the
run is mapped, so it names the page. -/
theorem Inv.loadXProt (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 114) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.pE (by omega)
  have hlive := hk.pLive (by omega)
  have hx : s.g "pte" (pg (s.cpu k).id 0) = pg (s.cpu k).id 0 :=
    (hk.ownM (by omega) (by omega) (by omega) hlive.1).h 0 (Nat.le_refl _) (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [he, hx]
  sp_close hp

/-- pc 119: the entry's permission word is read through `e`. -/
theorem Inv.loadOld (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 119) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.pE (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [he]
  sp_close hp

set_option maxHeartbeats 4000000 in
/-- pc 28, the permission half of the word `space_word` makes for the
map: this CPU's own page `i`'s `prm`, the entry still empty. -/
theorem Inv.storePrmMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.mapE (by omega)
  have hi := hk.mapI (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [he]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (intro j hj
                  have hne' : pg (s.cpu c).id j ≠ pg (s.cpu k).id ((s.cpu k).l "i") := pg_ne_of_id hne hj hi
                  simp [Store.set_def, hne'])
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

set_option maxHeartbeats 4000000 in
/-- pcs 122 and 130, the store of the entry's permission word: the
narrowing's and the widening's. It writes this CPU's own first page's
`prm` and nothing else the invariant reads but through `pOld*`. -/
theorem Inv.storePrm (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 122 ∨ (s.cpu k).pc = 130) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.pE (by omega)
  rcases hp with hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    simp only [he]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_⟩
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; sp_ok hp
      · simp only [upd_ne _ _ _ _ hck]
        have hne := h.id_ne hck
        sp_frame c (intro j hj
                    have hne' : pg (s.cpu c).id j ≠ pg (s.cpu k).id 0 := pg_ne_of_id hne hj (by omega)
                    simp [Store.set_def, hne'])
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

/-! ## The step theorem -/

set_option maxHeartbeats 8000000 in
theorem inv_step_a (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : (s.cpu k).pc < 21) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 0 .. 21 with hp
  · omega
  · exact Inv.cur0 k v h hp   -- pc 0
  · sp_local hp   -- pc 1
  · sp_local hp   -- pc 2
  · sp_local hp   -- pc 3
  · sp_local hp   -- pc 4
  · by_cases hc : (s.cpu k).l "dead" = 0   -- pc 5
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 6
  · by_cases hc : (s.cpu k).l "op" = 0   -- pc 7
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 8
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 9
  · by_cases hc : (s.cpu k).l "i" < 4   -- pc 10
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 11
  · sp_local hp   -- pc 12
  · sp_local hp   -- pc 13
  · sp_local hp   -- pc 14
  · exact Inv.loadSelf k v h (Or.inl hp)   -- pc 15
  · sp_local hp   -- pc 16
  · exact Inv.cas k v h (Or.inl hp)   -- pc 17
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 18
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 19
  · exact absurd hp hk.dead.1   -- pc 20
  · omega

set_option maxHeartbeats 8000000 in
theorem inv_step_b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 21 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 43) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 21 .. 43 with hp
  · omega
  · sp_local hp   -- pc 21
  · sp_local hp   -- pc 22
  · exact Inv.loadXMap k v h hp   -- pc 23
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 24
    · sp_branch hp hc
    · sp_branch hp hc
  · exact absurd hp hk.dead.2.1   -- pc 25
  · exact absurd hp hk.dead.2.2.1   -- pc 26
  · sp_local hp   -- pc 27
  · exact Inv.storePrmMap k v h hp   -- pc 28
  · exact Inv.storeMap k v h hp   -- pc 29
  · exact Inv.release k v h (Or.inl hp)   -- pc 30
  · sp_local hp   -- pc 31
  · sp_local hp   -- pc 32
  · exact Inv.mapDone k v h hp   -- pc 33
  · sp_local hp   -- pc 34
  · sp_local hp   -- pc 35
  · by_cases hc : (s.cpu k).l "op" = 1   -- pc 36
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 37
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 38
  · sp_local hp   -- pc 39
  · by_cases hc : 16 < (s.cpu k).l "n"   -- pc 40
    · sp_branch hp hc
    · sp_branch hp hc
  · exact absurd hp hk.dead.2.2.2.1   -- pc 41
  · exact absurd hp hk.dead.2.2.2.2.1   -- pc 42
  · omega

set_option maxHeartbeats 8000000 in
theorem inv_step_c (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 43 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 63) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 43 .. 63 with hp
  · omega
  · sp_local hp   -- pc 43
  · sp_local hp   -- pc 44
  · exact Inv.loadSelf k v h (Or.inr (Or.inl hp))   -- pc 45
  · sp_local hp   -- pc 46
  · exact Inv.cas k v h (Or.inr (Or.inl hp))   -- pc 47
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 48
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 49
  · exact absurd hp hk.dead.2.2.2.2.2.1   -- pc 50
  · sp_local hp   -- pc 51
  · sp_local hp   -- pc 52
  · sp_local hp   -- pc 53
  · by_cases hc : (s.cpu k).l "i" < (s.cpu k).l "n"   -- pc 54
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 55
  · exact Inv.loadXUn k v h hp   -- pc 56
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 57
    · sp_branch hp hc
    · sp_branch hp hc
  · exact absurd hp hk.dead.2.2.2.2.2.2.1   -- pc 58
  · exact absurd hp hk.dead.2.2.2.2.2.2.2.1   -- pc 59
  · sp_local hp   -- pc 60
  · exact Inv.opSet k v h hp   -- pc 61
  · exact Inv.opGrow k v h hp   -- pc 62
  · omega

set_option maxHeartbeats 8000000 in
theorem inv_step_d (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 63 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 84) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 63 .. 84 with hp
  · omega
  · exact Inv.storeClear k v h hp   -- pc 63
  · exact Inv.link k v h hp   -- pc 64
  · sp_local hp   -- pc 65
  · sp_local hp   -- pc 66
  · sp_local hp   -- pc 67
  · sp_local hp   -- pc 68
  · sp_local hp   -- pc 69
  · exact Inv.opClear k v h hp   -- pc 70
  · exact Inv.release k v h (Or.inr (Or.inl hp))   -- pc 71
  · sp_local hp   -- pc 72
  · sp_local hp   -- pc 73
  · sp_local hp   -- pc 74
  · by_cases hc : (s.cpu k).l "op" < 4   -- pc 75
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "op" = 2   -- pc 76
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 77
  · sp_local hp   -- pc 78
  · sp_local hp   -- pc 79
  · exact Inv.switch k v h (Or.inl hp)   -- pc 80
  · exact Inv.switch k v h (Or.inr (Or.inl hp))   -- pc 81
  · exact Inv.switch k v h (Or.inr (Or.inr hp))   -- pc 82
  · sp_local hp   -- pc 83
  · omega

set_option maxHeartbeats 8000000 in
theorem inv_step_e (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 84 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 84 .. 99 with hp
  · omega
  · by_cases hc : (s.cpu k).l "T" = 0   -- pc 84
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 85
  · sp_local hp   -- pc 86
  · exact Inv.loadSelf k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 87
  · sp_local hp   -- pc 88
  · exact Inv.cas k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 89
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 90
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 91
  · exact absurd hp hk.dead.2.2.2.2.2.2.2.2   -- pc 92
  · sp_local hp   -- pc 93
  · sp_local hp   -- pc 94
  · sp_local hp   -- pc 95
  · exact Inv.release k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 96
  · sp_local hp   -- pc 97
  · sp_local hp   -- pc 98
  · omega

set_option maxHeartbeats 8000000 in
/-- The protection: pcs 99 to 135, and the halted state after. -/
theorem inv_step_f (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 99 ≤ (s.cpu k).pc) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  by_cases h135 : 136 ≤ (s.cpu k).pc
  · step_halted progA progA_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 99 .. 136 with hp
  · omega
  · by_cases hc : (s.cpu k).l "dead" = 0 ∧ (s.cpu k).l "held" = 0   -- pc 99
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 100
  · by_cases hc : (s.cpu k).l "pr" = 3   -- pc 101
    · sp_branch hp hc
    · by_cases hc2 : (s.cpu k).l "pr" < 5
      · sp_branch2 hp hc hc2
      · by_cases hc3 : (s.cpu k).l "pr" = 8
        · sp_branch3 hp hc hc2 hc3
        · sp_branch3 hp hc hc2 hc3
  · sp_local hp   -- pc 102
  · sp_local hp   -- pc 103
  · sp_local hp   -- pc 104
  · sp_local hp   -- pc 105
  · exact Inv.loadSelf k v h (Or.inr (Or.inr (Or.inr hp)))   -- pc 106
  · sp_local hp   -- pc 107
  · exact Inv.cas k v h (Or.inr (Or.inr (Or.inr hp)))   -- pc 108
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 109
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 110
  · exact absurd hp hk.dead2.1   -- pc 111
  · sp_local hp   -- pc 112
  · sp_local hp   -- pc 113
  · exact Inv.loadXProt k v h hp   -- pc 114
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 115
    · sp_branch hp hc
    · sp_branch hp hc
  · exact absurd hp hk.dead2.2.1   -- pc 116
  · exact absurd hp hk.dead2.2.2   -- pc 117
  · sp_local hp   -- pc 118
  · exact Inv.loadOld k v h hp   -- pc 119
  · by_cases hc : (s.cpu k).l "old" = (s.cpu k).l "prot"   -- pc 120
    · sp_branch hp hc
    · by_cases hc2 : (s.cpu k).l "old" = 4
      · sp_branch2 hp hc hc2
      · by_cases hc3 : (s.cpu k).l "old" = 0
        · by_cases hc4 : (s.cpu k).l "prot" = 4
          · sp_branch4 hp hc hc2 hc3 hc4
          · sp_branch4 hp hc hc2 hc3 hc4
        · by_cases hc4 : (s.cpu k).l "old" = 8
          · by_cases hc5 : (s.cpu k).l "prot" = 4
            · sp_branch5 hp hc hc2 hc3 hc4 hc5
            · sp_branch5 hp hc hc2 hc3 hc4 hc5
          · sp_branch4 hp hc hc2 hc3 hc4
  · sp_local hp   -- pc 121
  · exact Inv.storePrm k v h (Or.inl hp)   -- pc 122
  · sp_local hp   -- pc 123
  · sp_local hp   -- pc 124
  · sp_local hp   -- pc 125
  · sp_local hp   -- pc 126
  · sp_local hp   -- pc 127
  · by_cases hc : (s.cpu k).l "old" = (s.cpu k).l "prot"   -- pc 128
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 129
  · exact Inv.storePrm k v h (Or.inr hp)   -- pc 130
  · sp_local hp   -- pc 131
  · exact Inv.release k v h (Or.inr (Or.inr (Or.inr hp)))   -- pc 132
  · sp_local hp   -- pc 133
  · sp_local hp   -- pc 134
  · sp_local hp   -- pc 135
  · omega

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases h1 : (s.cpu k).pc < 21
  · exact inv_step_a s k v h h1
  by_cases h2 : (s.cpu k).pc < 43
  · exact inv_step_b s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 63
  · exact inv_step_c s k v h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 84
  · exact inv_step_d s k v h (by omega) h4
  by_cases h5 : (s.cpu k).pc < 99
  · exact inv_step_e s k v h (by omega) h5
  exact inv_step_f s k v h (by omega)

theorem inv_reach {s : Sys n} (h : Model.Reach progA (init n) s) : Inv s :=
  Model.Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## Consequences of the invariant used below -/

/-- Each page of a run is empty or maps its own frame, whatever its CPU is doing. -/
theorem Inv.pte_page (h : Inv s) (c : Fin n) (j : Nat) (hj : j < 4) :
    s.g "pte" (pg (s.cpu c).id j) = 0 ∨ s.g "pte" (pg (s.cpu c).id j) = pg (s.cpu c).id j := by
  have hc := h.cpu c
  have hmax := hc.pcMax
  by_cases h4 : (s.cpu c).pc ≤ 4
  · exact Or.inl ((hc.pteUnborn h4).h j (Nat.zero_le _) hj)
  by_cases hm : 10 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33
  · by_cases hm' : 30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 31
    · by_cases hj' : j < (s.cpu c).l "i" + 1
      · exact Or.inr ((hc.mapLo' hm').h j hj')
      · exact Or.inl ((hc.mapHi' hm').h j (by omega) hj)
    · by_cases hj' : j < (s.cpu c).l "i"
      · exact Or.inr ((hc.mapLo (by omega)).h j hj')
      · exact Or.inl ((hc.mapHi (by omega)).h j (by omega) hj)
  by_cases hu : 54 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 72
  · by_cases h71 : (s.cpu c).pc = 72
    · exact Or.inl ((hc.unAll h71).h j (Nat.zero_le _) hj)
    by_cases hu' : 64 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 66
    · by_cases hj' : j < (s.cpu c).l "i" + 1
      · exact Or.inl ((hc.unLo' hu').h j hj')
      · exact Or.inr ((hc.unHi' hu').h j (by omega) hj)
    · by_cases hj' : j < (s.cpu c).l "i"
      · exact Or.inl ((hc.unLo (by omega)).h j hj')
      · exact Or.inr ((hc.unHi (by omega)).h j (by omega) hj)
  rcases hc.heldVal with h0 | h1
  · exact Or.inr ((hc.ownM (by omega) hm hu h0).h j (Nat.zero_le _) hj)
  · exact Or.inl ((hc.ownC (by omega) hm hu (by omega)).h j (Nat.zero_le _) hj)

/-- An entry names its own page's frame or nothing. -/
theorem Inv.pte_diag (h : Inv s) (v : Nat) : s.g "pte" v = 0 ∨ s.g "pte" v = v := by
  by_cases hv : s.g "pte" v = 0
  · exact Or.inl hv
  · obtain ⟨c, j, hj, rfl⟩ := h.pteCpu v hv
    rw [← h.ids c] at hv ⊢
    exact h.pte_page c j hj

/-- A frame is mapped at its own page only. -/
theorem Inv.pte_unique (h : Inv s) (v f : Nat) (hv : s.g "pte" v = f) (hf : f ≠ 0) : v = f := by
  rcases h.pte_diag v with h0 | h1
  · rw [h0] at hv; exact absurd hv.symm hf
  · rw [h1] at hv; exact hv

end VM.Space
