-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec
import vm.tlb

/-!
# vm/space.lean

Map and the batched unmap on a space's user half (PLAN.md, item 9,
address spaces, stage B), as vm/space.c: `space_map(S, va, f)` writes
the leaf entry of user page `va` of space `S` to name frame `f`;
`space_unmap_run(S, va, n)` clears the entries of the `n` pages from
`va`, one batch, runs the shootdown protocol of vm/tlb.lean once for
the batch over the space's CPU set, and returns the frames as a chain,
each of which is by then in no TLB and no table (`unmap_clean` below).
Both run under the space's adaptive lock, through its specification
(concurrency/adaptive_spec.lean). The protocol is vm/kva.lean's, with
the owner the space's user half instead of the kernel half: the
snapshot is the space's set, not every CPU, and the set changes as
CPUs switch spaces, which the test program does.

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

The trusted primitives this module calls, each named by the call's
text and modelled by the statement inside the call (arch/x86_64/
INVARIANTS.md, "vm/space_prims.h"): `l = &S->lock` names the space's
lock, lock `S` of the model; `e = mmu_upte(S, va)` returns the leaf
entry of `va` in `S`, making the tables above it, and the model names
the entry by its page (`e = va`); `word = space_word(f)` and `f =
space_frame(x)` are the encoding of a present user entry and its
inverse, and the model identifies the word with the frame;
`tlb_unmap_fence()` is the HAL's fence; `xcall2(XCALL_TLB_FLUSH, va,
n, S->cpus)` reads the space's set and flushes the `n` pages from `va`
on every member, returning when each has acknowledged
(concurrency/INVARIANTS.md, "Cross-call"): one `prim` to the program
and tlb.lean's `snapshot` followed by every member's `ack`;
`space_switch(T)` is the HAL's join then load (arch/x86_64/hal/mmu.c),
three ghost stores to the program and tlb.lean's `join` and `load`;
`space_bad_run` panics on a batch longer than the record.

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
tlb.lean's invariant therefore holds of every state the kernel and the
hardware together can reach, the program is never asked for a step
the machine forbids (`creachC_sim`), and `unmap_clean_c` reads off
`free_uncached` and `free_unreferenced`: every frame of the chain
`space_unmap_run` returns is in no CPU's TLB and in no table.

The test program: CPU `c` owns space `c + 1` (space 0 is the kernel
space, whose user half is empty) and a run of `K` pages of it, page
and frame `c * K + 1 + j` for `j < K`; at random it maps the run page
by page, unmaps it as one batch, or switches to its space or to the
kernel space; `held` is the ghost flag that the run is unmapped. The
abstraction reads the space of a page off its number, since the test
gives each space its own pages; what the CPUs share is the TLB
machine, through the sets.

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
def joinedOf (c : Expr) : Ref := Ref.at "joined" c

def acquireCall (acq : Stmt) : Stmt := .call "adaptive_acquire(l)" acq
def releaseCall (rel : Stmt) : Stmt := .call "adaptive_release(l)" rel
/-- The space's lock is lock `S` of the model. -/
def lockCall : Stmt := .call "l = &S->lock" (.assign "l" (.var "S"))

/-- `space_map(S, va, f)`: the entry of an unmapped page comes to name
`f`. No flush: a CPU holds no pair for an entry that was empty. -/
def map (acq rel : Stmt) : Stmt :=
  .seq lockCall
  (.seq (acquireCall acq)
  (.seq (.call "e = mmu_upte(S, va)" (.assign "e" (.var "va")))
  (.seq (.load "x" (pteOf (.var "e")))
  (.seq (.ite (.ne (.var "x") (.lit 0))
          (.prim "space_bad_map")
          (.seq (.call "word = space_word(f)" (.assign "word" (.var "f")))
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

/-- Pages per CPU in the test program. -/
def K : Nat := 4

/-- What every CPU in the proof runs, forever: its space is `cpu + 1`,
its run starts at page `cpu * K + 1` and its frames are its pages; it
maps the run page by page, unmaps it as a batch, or switches to its
space or to the kernel space. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.seq (.ghost (.assign "held" (.lit 1)))
  (.seq (.assign "run" (.add (.mul .cpu (.lit K)) (.lit 1)))
  (.seq (.assign "S" (.add .cpu (.lit 1)))
  (.«while» .tt
    (.seq (.choose "op" (.lit 4))
    (.ite (.eq (.var "op") (.lit 0))
      (.ite (.ne (.var "held") (.lit 0))
        (.seq (.assign "i" (.lit 0))
        (.seq (.«while» (.lt (.var "i") (.lit K))
                (.seq (.assign "va" (.add (.var "run") (.var "i")))
                (.seq (.assign "f" (.var "va"))
                (.seq (.call "space_map(S, va, f)" (map acq rel))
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
        (.seq (.ite (.eq (.var "op") (.lit 2)) (.assign "T" (.var "S")) (.assign "T" (.lit 0)))
              switchCall))))))))

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0
/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0

theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .assign "held" (.lit 1),   -- 2
      .assign "run" (.add (.mul .cpu (.lit 4)) (.lit 1)),   -- 3
      .assign "S" (.add .cpu (.lit 1)),   -- 4
      .br .tt 82,   -- 5
      .choose "op" (.lit 4),   -- 6
      .br (.eq (.var "op") (.lit 0)) 35,   -- 7
      .br (.ne (.var "held") (.lit 0)) 34,   -- 8
      .assign "i" (.lit 0),   -- 9
      .br (.lt (.var "i") (.lit 4)) 32,   -- 10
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
      .jmp 29,   -- 26
      .assign "word" (.var "f"),   -- 27
      .store (Ref.at "pte" (.var "e")) (.var "word"),   -- 28
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 29
      .assign "i" (.add (.var "i") (.lit 1)),   -- 30
      .jmp 10,   -- 31
      .assign "held" (.lit 0),   -- 32
      .jmp 34,   -- 33
      .jmp 81,   -- 34
      .br (.eq (.var "op") (.lit 1)) 74,   -- 35
      .br (.eq (.var "held") (.lit 0)) 73,   -- 36
      .assign "va" (.var "run"),   -- 37
      .assign "n" (.lit 4),   -- 38
      .br (.lt (.sym "SPACE_RUN_MAX" 16) (.var "n")) 42,   -- 39
      .prim "space_bad_run",   -- 40
      .jmp 42,   -- 41
      .assign "l" (.var "S"),   -- 42
      .assign "me" .cpu,   -- 43
      .load "self" (Ref.at "current" (.var "me")),   -- 44
      .br .tt 51,   -- 45
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 46
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 50,   -- 47
      .jmp 51,   -- 48
      .jmp 50,   -- 49
      .jmp 45,   -- 50
      .assign "head" (.sym "FRAME_NONE" 0),   -- 51
      .assign "i" (.lit 0),   -- 52
      .br (.lt (.var "i") (.var "n")) 67,   -- 53
      .assign "e" (.add (.var "va") (.var "i")),   -- 54
      .load "x" (Ref.at "pte" (.var "e")),   -- 55
      .br (.eq (.var "x") (.lit 0)) 59,   -- 56
      .prim "space_bad_unmap",   -- 57
      .jmp 65,   -- 58
      .assign "f" (.var "x"),   -- 59
      .store (Ref.at "opframe" (.add (.mul (.var "S") (.sym "SPACE_RUN_MAX" 16)) (.var "i"))) (.var "f"),   -- 60
      .store (Ref.at "opn" (.var "S")) (.add (.var "i") (.lit 1)),   -- 61
      .store (Ref.at "pte" (.var "e")) (.lit 0),   -- 62
      .store (Ref.at "next" (.var "f")) (.var "head"),   -- 63
      .assign "head" (.var "f"),   -- 64
      .assign "i" (.add (.var "i") (.lit 1)),   -- 65
      .jmp 53,   -- 66
      .fence,   -- 67
      .prim "space_flush",   -- 68
      .store (Ref.at "opn" (.var "S")) (.lit 0),   -- 69
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 70
      .assign "held" (.lit 1),   -- 71
      .jmp 73,   -- 72
      .jmp 81,   -- 73
      .br (.eq (.var "op") (.lit 2)) 77,   -- 74
      .assign "T" (.var "S"),   -- 75
      .jmp 78,   -- 76
      .assign "T" (.lit 0),   -- 77
      .store (Ref.at "joined" .cpu) (.add (.var "T") (.lit 1)),   -- 78
      .store (Ref.at "cr3" .cpu) (.var "T"),   -- 79
      .store (Ref.at "joined" .cpu) (.lit 0),   -- 80
      .jmp 5   -- 81
    ] := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread owns its space's lock: from a successful CAS to
the release, in the map path and in the batch path. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 18 ∧ c.l "old" = 0) ∨ c.pc = 19 ∨ (22 ≤ c.pc ∧ c.pc ≤ 29) ∨
  (c.pc = 47 ∧ c.l "old" = 0) ∨ c.pc = 48 ∨ (51 ≤ c.pc ∧ c.pc ≤ 70)

/-- A batch may be in flight on this CPU: the record may be nonempty.
From the loop's head to the record's clear. -/
def inOp (c : Cpu) : Prop := 53 ≤ c.pc ∧ c.pc ≤ 69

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
  pcMax : c.pc ≤ 82
  dead : c.pc ≠ 20 ∧ c.pc ≠ 25 ∧ c.pc ≠ 26 ∧ c.pc ≠ 40 ∧ c.pc ≠ 41 ∧ c.pc ≠ 49 ∧ c.pc ≠ 57 ∧ c.pc ≠ 58
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me : ((15 ≤ c.pc ∧ c.pc ≤ 31) ∨ (44 ≤ c.pc ∧ c.pc ≤ 72)) → c.l "me" = c.id
  self : ((16 ≤ c.pc ∧ c.pc ≤ 31) ∨ (45 ≤ c.pc ∧ c.pc ≤ 72)) → c.l "self" = c.id + 1
  lS : ((14 ≤ c.pc ∧ c.pc ≤ 31) ∨ (43 ≤ c.pc ∧ c.pc ≤ 72)) → c.l "l" = c.id + 1
  holds : holdsL c → g "owner" (c.id + 1) = c.id + 1
  run : 4 ≤ c.pc → c.l "run" = c.id * 4 + 1
  sp : 5 ≤ c.pc → c.l "S" = c.id + 1
  heldInit : c.pc ≤ 2 → c.l "held" = 0
  held3 : (c.pc = 3 ∨ c.pc = 4) → c.l "held" = 1
  heldVal : c.l "held" = 0 ∨ c.l "held" = 1
  pteUnborn : c.pc ≤ 4 → clearedFrom (g "pte") c.id 0
  /-- The run is mapped or unmapped as `held` says, outside the two
  bodies and the ghost updates after them. -/
  ownM : 5 ≤ c.pc → ¬ (10 ≤ c.pc ∧ c.pc ≤ 32) → ¬ (53 ≤ c.pc ∧ c.pc ≤ 71) → c.l "held" = 0 →
    mappedFrom (g "pte") c.id 0
  ownC : 5 ≤ c.pc → ¬ (10 ≤ c.pc ∧ c.pc ≤ 32) → ¬ (53 ≤ c.pc ∧ c.pc ≤ 71) → c.l "held" ≠ 0 →
    clearedFrom (g "pte") c.id 0
  -- the ghost switch words: the loaded space is the kernel's or this
  -- CPU's own; the joined word is empty outside the switch's middle
  cr3Val : g "cr3" c.id = 0 ∨ g "cr3" c.id = c.id + 1
  joined0 : ¬ (c.pc = 79 ∨ c.pc = 80) → g "joined" c.id = 0
  joinedT : (c.pc = 79 ∨ c.pc = 80) → g "joined" c.id = c.l "T" + 1
  tVal : (c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 80)) → c.l "T" = 0 ∨ c.l "T" = c.id + 1
  tOwn : c.pc = 76 → c.l "T" = c.id + 1
  cr3T : c.pc = 80 → g "cr3" c.id = c.l "T"
  -- the record is empty outside the batch
  opnZero : ¬ (53 ≤ c.pc ∧ c.pc ≤ 69) → g "opn" (c.id + 1) = 0
  -- the map loop
  mapHeld : (9 ≤ c.pc ∧ c.pc ≤ 32) → c.l "held" = 1
  mapI : (11 ≤ c.pc ∧ c.pc ≤ 30) → c.l "i" < 4
  mapI4 : (c.pc = 10 ∨ c.pc = 31 ∨ c.pc = 32) → c.l "i" ≤ 4
  mapI32 : c.pc = 32 → c.l "i" = 4
  mapLo : ((10 ≤ c.pc ∧ c.pc ≤ 28) ∨ (31 ≤ c.pc ∧ c.pc ≤ 32)) → mappedBelow (g "pte") c.id (c.l "i")
  mapHi : ((10 ≤ c.pc ∧ c.pc ≤ 28) ∨ (31 ≤ c.pc ∧ c.pc ≤ 32)) → clearedFrom (g "pte") c.id (c.l "i")
  mapLo' : (29 ≤ c.pc ∧ c.pc ≤ 30) → mappedBelow (g "pte") c.id (c.l "i" + 1)
  mapHi' : (29 ≤ c.pc ∧ c.pc ≤ 30) → clearedFrom (g "pte") c.id (c.l "i" + 1)
  mapVa : (12 ≤ c.pc ∧ c.pc ≤ 30) → c.l "va" = pg c.id (c.l "i")
  mapF : (13 ≤ c.pc ∧ c.pc ≤ 29) → c.l "f" = pg c.id (c.l "i")
  mapE : (23 ≤ c.pc ∧ c.pc ≤ 29) → c.l "e" = pg c.id (c.l "i")
  mapX : (24 ≤ c.pc ∧ c.pc ≤ 27) → c.l "x" = 0
  mapW : c.pc = 28 → c.l "word" = pg c.id (c.l "i")
  -- the batch
  unHeld0 : (37 ≤ c.pc ∧ c.pc ≤ 71) → c.l "held" = 0
  unVa : (38 ≤ c.pc ∧ c.pc ≤ 71) → c.l "va" = c.id * 4 + 1
  unN : (39 ≤ c.pc ∧ c.pc ≤ 71) → c.l "n" = 4
  unI : (54 ≤ c.pc ∧ c.pc ≤ 65) → c.l "i" < 4
  unI4 : (c.pc = 53 ∨ c.pc = 66) → c.l "i" ≤ 4
  unIEnd : (67 ≤ c.pc ∧ c.pc ≤ 71) → c.l "i" = 4
  unLo : ((53 ≤ c.pc ∧ c.pc ≤ 62) ∨ (66 ≤ c.pc ∧ c.pc ≤ 70)) → clearedBelow (g "pte") c.id (c.l "i")
  unHi : ((53 ≤ c.pc ∧ c.pc ≤ 62) ∨ (66 ≤ c.pc ∧ c.pc ≤ 70)) → mappedFrom (g "pte") c.id (c.l "i")
  unLo' : (63 ≤ c.pc ∧ c.pc ≤ 65) → clearedBelow (g "pte") c.id (c.l "i" + 1)
  unHi' : (63 ≤ c.pc ∧ c.pc ≤ 65) → mappedFrom (g "pte") c.id (c.l "i" + 1)
  unAll : c.pc = 71 → clearedFrom (g "pte") c.id 0
  unRec : ((53 ≤ c.pc ∧ c.pc ≤ 60) ∨ (66 ≤ c.pc ∧ c.pc ≤ 70)) → recBelow (g "opframe") c.id (c.l "i")
  unRec' : (61 ≤ c.pc ∧ c.pc ≤ 65) → recBelow (g "opframe") c.id (c.l "i" + 1)
  unOpn : ((53 ≤ c.pc ∧ c.pc ≤ 61) ∨ (66 ≤ c.pc ∧ c.pc ≤ 69)) → g "opn" (c.id + 1) = c.l "i"
  unOpn' : (62 ≤ c.pc ∧ c.pc ≤ 65) → g "opn" (c.id + 1) = c.l "i" + 1
  unChain : ((53 ≤ c.pc ∧ c.pc ≤ 63) ∨ (66 ≤ c.pc ∧ c.pc ≤ 71)) → chainBelow (g "next") c.id (c.l "i")
  unChain' : (64 ≤ c.pc ∧ c.pc ≤ 65) → chainBelow (g "next") c.id (c.l "i" + 1)
  unHead0 : c.pc = 52 → c.l "head" = 0
  unHead : ((53 ≤ c.pc ∧ c.pc ≤ 64) ∨ (66 ≤ c.pc ∧ c.pc ≤ 71)) → c.l "head" = prevOf c.id (c.l "i")
  unHead' : c.pc = 65 → c.l "head" = pg c.id (c.l "i")
  unE : (55 ≤ c.pc ∧ c.pc ≤ 62) → c.l "e" = pg c.id (c.l "i")
  unX : (56 ≤ c.pc ∧ c.pc ≤ 59) → c.l "x" = pg c.id (c.l "i")
  unF : (60 ≤ c.pc ∧ c.pc ≤ 64) → c.l "f" = pg c.id (c.l "i")

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  /-- An entry that names a frame is a page of some CPU's run. -/
  pteCpu : ∀ v, s.g "pte" v ≠ 0 → ∃ c : Fin n, ∃ j, j < 4 ∧ v = pg c.val j

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor <;> simp [init, holdsL, inOp] <;> exact ⟨fun _ _ _ => rfl⟩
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
    (hopn : g' "opn" (c.id + 1) = g "opn" (c.id + 1)) : CpuOK g' c where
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

/-- The words the invariant reads. -/
def relevant (w : String) : Prop :=
  w = "current" ∨ w = "owner" ∨ w = "pte" ∨ w = "opframe" ∨ w = "opn" ∨ w = "next" ∨ w = "cr3" ∨ w = "joined"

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
  · exact h.pteCpu v (by rw [← hg "pte" v (by simp [relevant]) (by simp) (by simp)]; exact hv)

/-! ## Closers -/

set_option hygiene false in
/-- `k`'s CpuOK at a plain pc: the ranges by arithmetic, the page
predicates from its old clauses, the rest from the instruction. -/
macro "sp_ok " hp:ident : tactic =>
  `(tactic| (have ⟨kpcMax, kdead, kcur, kme, kself, klS, kholds, krun, ksp, kheldInit, kheld3, kheldVal, kpteUnborn,
                   kownM, kownC, kcr3Val, kjoined0, kjoinedT, ktVal, ktOwn, kcr3T, kopnZero,
                   kmapHeld, kmapI, kmapI4, kmapI32, kmapLo, kmapHi, kmapLo', kmapHi', kmapVa, kmapF, kmapE, kmapX, kmapW,
                   kunHeld0, kunVa, kunN, kunI, kunI4, kunIEnd, kunLo, kunHi, kunLo', kunHi', kunAll, kunRec, kunRec',
                   kunOpn, kunOpn', kunChain, kunChain', kunHead0, kunHead, kunHead', kunE, kunX, kunF⟩ := hk
             constructor <;> (try intro hh) <;> (try intro hh2) <;> (try intro hh3) <;> (try intro hh4) <;>
               simp only [$hp:ident, holdsL, inOp, upd_apply, Store.set_other, Store.set_def, String.reduceEq, ↓reduceIte,
                          ite_true, ite_false, true_and, and_true, false_and, and_false, false_or, or_false,
                          Nat.add_eq, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ne_eq,
                          true_implies, false_implies, imp_self, forall_const, not_true_eq_false,
                          not_false_eq_true, and_imp, pg, prevOf, Nat.add_one_ne_zero, Nat.succ_ne_zero,
                          Nat.add_sub_cancel] at * <;>
               first | omega | assumption | apply mappedBelow_zero | apply clearedBelow_zero | apply recBelow_zero
                     | apply chainBelow_zero | (apply clearedFrom_four; omega) | (apply mappedFrom_four; omega)
                     | (apply kownM; omega) | (apply kownC; omega)))

set_option hygiene false in
/-- The obligations of `Inv.local` at a pc that writes no relevant
word; `k`'s CpuOK by `sp_ok`. -/
macro "sp_close " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?hg ?hok
             case hg => intro w i hw _ _; first | rfl | (rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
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

/-! ## The special steps -/

/-- pc 0: this CPU's `current` word. -/
theorem Inv.cur0 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  refine Inv.local k _ _ h rfl ?_ ?_
  · intro w i hw hne _
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Store.set_def, true_and]
      by_cases e : i = (s.cpu k).id
      · exact absurd ⟨by simp, e⟩ hne
      · simp [e]
    all_goals simp [Store.set_def]
  · sp_ok hp

set_option maxHeartbeats 1000000 in
/-- The CAS on the space's lock word, at pc 17 and pc 46: if the lock
was free this CPU is the holder. -/
theorem Inv.cas (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 46) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl := hk.lS (by omega)
  have hself := hk.self (by omega)
  rcases hp with hp | hp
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

/-- The release, at pc 29 and pc 70. After the batch's release the
whole run is empty. -/
theorem Inv.release (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 70) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl := hk.lS (by omega)
  rcases hp with hp | hp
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

/-- pc 32: the map loop is done, the whole run is mapped; `held` says so. -/
theorem Inv.mapDone (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 32) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hall : mappedFrom (s.g "pte") (s.cpu k).id 0 :=
    mappedFrom_of_below (by have := hk.mapI32 hp; omega) (hk.mapLo (by omega))
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  sp_close hp

/-- pc 15 and pc 44: `self` is this CPU's thread, read through `me`. -/
theorem Inv.loadSelf (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 15 ∨ (s.cpu k).pc = 44) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hme := hk.me (by omega)
  rcases hp with hp | hp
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

/-- pc 55: the entry of page `i` of the run is read through `e`; it
names the page, as the pages from `i` on do. -/
theorem Inv.loadXUn (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 55) : Inv (step progA s k v) := by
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
  `(tactic| (refine (h.cpu $c).frame ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
             first | (simp [Store.set_def]; done) | (intro j hj; simp [Store.set_def]; done) | ($tac:tactic)))

/-- pc 28: the entry of page `i` of the run comes to name its frame. -/
theorem Inv.storeMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.mapE (by omega)
  have hw := hk.mapW hp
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

/-- pc 62: the clear of page `i` of the run. -/
theorem Inv.storeClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 62) : Inv (step progA s k v) := by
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

/-- pc 60: slot `i` of the space's record comes to name frame `i` of the run. -/
theorem Inv.opSet (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 60) : Inv (step progA s k v) := by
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

/-- pc 61: the record grows by the slot; the frame is still mapped. -/
theorem Inv.opGrow (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 61) : Inv (step progA s k v) := by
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

/-- pc 63: frame `i` of the run is linked behind the chain's head. -/
theorem Inv.link (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 63) : Inv (step progA s k v) := by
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

/-- pc 69: the record is empty again. -/
theorem Inv.opClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 69) : Inv (step progA s k v) := by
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

/-- The switch's three ghost stores, pcs 78, 79 and 80: this CPU's own
switch words. -/
theorem Inv.switch (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 78 ∨ (s.cpu k).pc = 79 ∨ (s.cpu k).pc = 80) :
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

/-! ## The step theorem -/

set_option maxHeartbeats 2000000 in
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
  · sp_local hp   -- pc 5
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

set_option maxHeartbeats 2000000 in
theorem inv_step_b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 21 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 42) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 21 .. 42 with hp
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
  · exact Inv.storeMap k v h hp   -- pc 28
  · exact Inv.release k v h (Or.inl hp)   -- pc 29
  · sp_local hp   -- pc 30
  · sp_local hp   -- pc 31
  · exact Inv.mapDone k v h hp   -- pc 32
  · sp_local hp   -- pc 33
  · sp_local hp   -- pc 34
  · by_cases hc : (s.cpu k).l "op" = 1   -- pc 35
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 36
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 37
  · sp_local hp   -- pc 38
  · by_cases hc : 16 < (s.cpu k).l "n"   -- pc 39
    · sp_branch hp hc
    · sp_branch hp hc
  · exact absurd hp hk.dead.2.2.2.1   -- pc 40
  · exact absurd hp hk.dead.2.2.2.2.1   -- pc 41
  · omega

set_option maxHeartbeats 2000000 in
theorem inv_step_c (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 42 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 62) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 42 .. 62 with hp
  · omega
  · sp_local hp   -- pc 42
  · sp_local hp   -- pc 43
  · exact Inv.loadSelf k v h (Or.inr hp)   -- pc 44
  · sp_local hp   -- pc 45
  · exact Inv.cas k v h (Or.inr hp)   -- pc 46
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 47
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 48
  · exact absurd hp hk.dead.2.2.2.2.2.1   -- pc 49
  · sp_local hp   -- pc 50
  · sp_local hp   -- pc 51
  · sp_local hp   -- pc 52
  · by_cases hc : (s.cpu k).l "i" < (s.cpu k).l "n"   -- pc 53
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 54
  · exact Inv.loadXUn k v h hp   -- pc 55
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 56
    · sp_branch hp hc
    · sp_branch hp hc
  · exact absurd hp hk.dead.2.2.2.2.2.2.1   -- pc 57
  · exact absurd hp hk.dead.2.2.2.2.2.2.2   -- pc 58
  · sp_local hp   -- pc 59
  · exact Inv.opSet k v h hp   -- pc 60
  · exact Inv.opGrow k v h hp   -- pc 61
  · omega

set_option maxHeartbeats 2000000 in
theorem inv_step_d (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 62 ≤ (s.cpu k).pc) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  by_cases h82 : 82 ≤ (s.cpu k).pc
  · step_halted progA progA_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 62 .. 82 with hp
  · omega
  · exact Inv.storeClear k v h hp   -- pc 62
  · exact Inv.link k v h hp   -- pc 63
  · sp_local hp   -- pc 64
  · sp_local hp   -- pc 65
  · sp_local hp   -- pc 66
  · sp_local hp   -- pc 67
  · sp_local hp   -- pc 68
  · exact Inv.opClear k v h hp   -- pc 69
  · exact Inv.release k v h (Or.inr hp)   -- pc 70
  · sp_local hp   -- pc 71
  · sp_local hp   -- pc 72
  · sp_local hp   -- pc 73
  · by_cases hc : (s.cpu k).l "op" = 2   -- pc 74
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 75
  · sp_local hp   -- pc 76
  · sp_local hp   -- pc 77
  · exact Inv.switch k v h (Or.inl hp)   -- pc 78
  · exact Inv.switch k v h (Or.inr (Or.inl hp))   -- pc 79
  · exact Inv.switch k v h (Or.inr (Or.inr hp))   -- pc 80
  · sp_local hp   -- pc 81
  · omega

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases h1 : (s.cpu k).pc < 21
  · exact inv_step_a s k v h h1
  by_cases h2 : (s.cpu k).pc < 42
  · exact inv_step_b s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 62
  · exact inv_step_c s k v h (by omega) h3
  exact inv_step_d s k v h (by omega)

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
  by_cases hm : 10 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 32
  · by_cases hm' : 29 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 30
    · by_cases hj' : j < (s.cpu c).l "i" + 1
      · exact Or.inr ((hc.mapLo' hm').h j hj')
      · exact Or.inl ((hc.mapHi' hm').h j (by omega) hj)
    · by_cases hj' : j < (s.cpu c).l "i"
      · exact Or.inr ((hc.mapLo (by omega)).h j hj')
      · exact Or.inl ((hc.mapHi (by omega)).h j (by omega) hj)
  by_cases hu : 53 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 71
  · by_cases h71 : (s.cpu c).pc = 71
    · exact Or.inl ((hc.unAll h71).h j (Nat.zero_le _) hj)
    by_cases hu' : 63 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 65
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

/-! ## The link to the TLB machine

A program state, read as a state of vm/tlb.lean. The pages are the
kernel root, which has no entries here (the kernel half's mappings are
kva.lean's business and this module never touches them), each space's
root with one table below it at index 0 (standing for the whole of the
space's user-half paging structures, which the HAL makes under the
space's lock and stage C frees), and the frames. The split is 1, so
page `v` of space `S` is the path `[0, v]`: a user path, owned by the
space. Which space a page belongs to is read off its number, as the
test program numbers them. -/

inductive KPage where
  | kroot
  | uroot (S : Nat)
  | utab (S : Nat)
  | frame (f : Nat)

/-! No `DecidableEq` for `KPage`: tlb.lean decides equality of pages
classically, and the `if`s this file states must carry the same
instance to be the machine's. -/

/-- The tables: a space's root names its table at index 0; the table's
entry `v` names the frame `pte[v]` when `v` is the space's page and
there is one. -/
def memOf (s : Sys n) : KPage → Nat → Option KPage
  | .uroot S, i => if i = 0 then some (.utab S) else none
  | .utab S, v => if spaceOf v = S ∧ s.g "pte" v ≠ 0 then some (.frame (s.g "pte" v)) else none
  | _, _ => none

/-- `pte[v] = f` for some entry: `f` is reachable. -/
def mappedIn (s : Sys n) (f : Nat) : Prop := f ≠ 0 ∧ ∃ v, s.g "pte" v = f

/-- The record of the frame's space names it (a slot below the count
and below the record's capacity). -/
def inRec (s : Sys n) (f : Nat) : Prop :=
  ∃ i, i < s.g "opn" (spaceOf f) ∧ i < 16 ∧ s.g "opframe" (spaceOf f * 16 + i) = f

/-- The status: reachable when some entry names the frame, detached by
its space's user half when the space's record does and no entry, free
otherwise. -/
noncomputable def statusOf (s : Sys n) : KPage → Status Nat
  | .frame f => if mappedIn s f then .reachable
                else if f ≠ 0 ∧ inRec s f then .detached (.user (spaceOf f)) else .free
  | _ => .reachable

/-- The space CPU `c` is joining, off its ghost word: none when the
word is empty or names the space it has loaded (the switch's second
store has happened or the switch was to the loaded space). -/
def joinedSp (s : Sys n) (c : Fin n) : Option Nat :=
  if s.g "joined" c.val = 0 ∨ s.g "joined" c.val = s.g "cr3" c.val + 1 then none
  else some (s.g "joined" c.val - 1)

/-- The entries a batch has cleared so far, from the pc and the loop
counter of its CPU. -/
def clearedOf (c : Cpu) : Nat :=
  if (53 ≤ c.pc ∧ c.pc ≤ 62) ∨ c.pc = 66 ∨ (67 ≤ c.pc ∧ c.pc ≤ 69) then c.l "i"
  else if 63 ≤ c.pc ∧ c.pc ≤ 65 then c.l "i" + 1 else 0

/-- The phase of the batch, from the pc of its CPU: 1 (written) from
the first clear to the cross-call, 3 (every member has acknowledged)
after it, 0 when no entry is cleared yet or the batch is done. The
cross-call is the snapshot and the acknowledgements at once. -/
def phaseOf (c : Cpu) : Nat :=
  if 53 ≤ c.pc ∧ c.pc ≤ 68 then (if clearedOf c = 0 then 0 else 1)
  else if c.pc = 69 then 3 else 0

/-- The paths of the batch: the cleared pages of the run, in order. -/
def pathsOf (c : Cpu) : List Path := (List.range (clearedOf c)).map (fun j => [0, pg c.id j])

/-- The owner's operation, for the CPU that owns the space, agrees
with the program. -/
def OpsOK (c : Cpu) (o : Option (Op (Fin n))) : Prop :=
  (o = none ∧ phaseOf c = 0) ∨
  (phaseOf c = 1 ∧ o = some { paths := pathsOf c, phase := .written }) ∨
  (∃ r, phaseOf c = 3 ∧ (∀ c', ¬ r c') ∧ o = some { paths := pathsOf c, phase := .flushing r })

/-- `st` is the program state `s` with some TLB contents. -/
structure Abs (s : Sys n) (st : St KPage Nat (Fin n)) : Prop where
  split : st.split = 1
  root : ∀ S, st.root S = .uroot S
  kroot : st.kroot = .kroot
  mem : st.mem = memOf s
  cr3 : ∀ c, st.cr3 c = s.g "cr3" c.val
  joined : ∀ c, st.joined c = joinedSp s c
  cpuset : ∀ S c, st.cpuset S c ↔ (st.cr3 c = S ∨ st.joined c = some S)
  status : st.status = statusOf s
  opsKern : st.ops .kern = none
  opsUser : ∀ c : Fin n, OpsOK (s.cpu c) (st.ops (.user ((s.cpu c).id + 1)))
  opsOther : ∀ S, (∀ c : Fin n, S ≠ (s.cpu c).id + 1) → st.ops (.user S) = none

/-- The TLB machine's state for `s` with TLB contents `t`, no
operation in flight. -/
noncomputable def absOf (s : Sys n) (t : Fin n → Path → KPage → Prop) : St KPage Nat (Fin n) :=
  { split := 1, root := fun S => .uroot S, kroot := .kroot, mem := memOf s, cr3 := fun c => s.g "cr3" c.val,
    joined := fun c => joinedSp s c, tlb := t,
    cpuset := fun S c => s.g "cr3" c.val = S ∨ joinedSp s c = some S,
    status := statusOf s, ops := fun _ => none }

theorem absOf_abs (hno : ∀ c, phaseOf (s.cpu c) = 0) (t : Fin n → Path → KPage → Prop) : Abs s (absOf s t) where
  split := rfl
  root := fun _ => rfl
  kroot := rfl
  mem := rfl
  cr3 := fun _ => rfl
  joined := fun _ => rfl
  cpuset := fun _ _ => Iff.rfl
  status := rfl
  opsKern := rfl
  opsUser := fun c => Or.inl ⟨rfl, hno c⟩
  opsOther := fun _ _ => rfl

theorem inRec_init (f : Nat) : ¬ inRec (init n) f := fun ⟨_, h, _, _⟩ => by simp [init] at h

/-- The machine's invariant holds of the initial program state with an
empty TLB: every space's root names its empty table, every CPU has the
kernel space loaded, every frame is free. -/
theorem abs_init_inv : VM.Inv (absOf (init n) (fun _ _ _ => False)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c p x h; exact absurd h id
  · intro c; exact Or.inl rfl
  · intro c S' h; exact Or.inr h
  · intro S; rfl
  · rfl
  · intro P i x hP hx
    cases P with
    | uroot S => simp only [absOf, memOf] at hx; split at hx <;> cases hx; rfl
    | utab S => simp [absOf, memOf, init] at hx
    | kroot => simp [absOf, memOf] at hx
    | frame f => simp [absOf, memOf] at hx
  · intro P i x o hP hx
    cases P with
    | frame f =>
      have h1 : ¬ mappedIn (init n) f := fun ⟨a, _, b⟩ => a b.symm
      have h2 : ¬ (f ≠ 0 ∧ inRec (init n) f) := fun ⟨_, b⟩ => inRec_init f b
      simp only [absOf, statusOf, h1, h2, ite_false] at hP
      cases hP
    | _ => simp [absOf, statusOf] at hP
  · intro P i x o hx ho
    cases x with
    | frame f =>
      have h1 : ¬ mappedIn (init n) f := fun ⟨a, _, b⟩ => a b.symm
      have h2 : ¬ (f ≠ 0 ∧ inRec (init n) f) := fun ⟨_, b⟩ => inRec_init f b
      simp only [absOf, statusOf, h1, h2, ite_false] at ho
      cases ho
    | _ => simp [absOf, statusOf] at ho
  · intro x hx P i hP
    cases P with
    | uroot S => simp only [absOf, memOf] at hP; split at hP <;> cases hP; simp [absOf, statusOf] at hx
    | _ => simp [absOf, memOf, init] at hP
  · intro x hx i
    cases x with
    | kroot => simp [absOf, statusOf] at hx
    | uroot S => simp [absOf, statusOf] at hx
    | utab S => simp [absOf, statusOf] at hx
    | frame f => rfl
  · intro P i P' i' x hP hP'
    cases P <;> cases P' <;> simp [absOf, memOf, init] at hP hP' <;> simp [hP, hP']
    · obtain ⟨h1, h2⟩ := hP; obtain ⟨h3, h4⟩ := hP'; subst h2; exact (KPage.utab.inj h4).symm
  · intro S P i hP; cases P <;> simp [absOf, memOf, init] at hP
  · intro P i hP; cases P <;> simp [absOf, memOf, init] at hP
  · intro S S' h; simp only [absOf, KPage.uroot.injEq] at h; exact h
  · intro S; simp [absOf]
  · intro op h; simp [absOf] at h
  · intro S op h; simp [absOf] at h

/-! ### Stutters -/

theorem mappedIn_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (f : Nat) :
    mappedIn s' f ↔ mappedIn s f := by simp [mappedIn, hg]

theorem inRec_same {s s' : Sys n} (hopn : ∀ S, s'.g "opn" S = s.g "opn" S) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (f : Nat) : inRec s' f ↔ inRec s f := by simp [inRec, hopn, hopf]

theorem memOf_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) : memOf s' = memOf s := by
  funext pg i; cases pg <;> simp [memOf, hg]

theorem statusOf_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hopn : ∀ S, s'.g "opn" S = s.g "opn" S) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j) :
    statusOf s' = statusOf s := by
  funext pg; cases pg with
  | frame f =>
    by_cases hmm : mappedIn s f
    · simp only [statusOf, hmm, (mappedIn_same hg f).2 hmm, ite_true]
    · simp only [statusOf, hmm, mt (mappedIn_same hg f).1 hmm, ite_false, inRec_same hopn hopf f]
  | kroot => rfl
  | uroot S => rfl
  | utab S => rfl

theorem joinedSp_same {s s' : Sys n} (hcr3 : ∀ c, s'.g "cr3" c = s.g "cr3" c) (hj : ∀ c, s'.g "joined" c = s.g "joined" c)
    (c : Fin n) : joinedSp s' c = joinedSp s c := by unfold joinedSp; rw [hcr3 c.val, hj c.val]

/-- `OpsOK` depends on the phase, the cleared count and the id alone. -/
theorem OpsOK.same {c c' : Cpu} {o : Option (Op (Fin n))} (h : OpsOK c o)
    (hph : phaseOf c' = phaseOf c) (hpa : pathsOf c' = pathsOf c) : OpsOK c' o := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, h1, h2, h3⟩
  · exact Or.inl ⟨h1, hph.trans h2⟩
  · exact Or.inr (Or.inl ⟨hph.trans h1, by rw [h2, hpa]⟩)
  · exact Or.inr (Or.inr ⟨r, hph.trans h1, h2, by rw [h3, hpa]⟩)

/-- The machine's state is unchanged by a program step that leaves the
entries, the records, every CPU's loaded and joined space, and every
CPU's phase and paths alone. -/
theorem Abs.stutter {s s' : Sys n} {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : ∀ S, s'.g "opn" S = s.g "opn" S)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hcr3 : ∀ c, s'.g "cr3" c = s.g "cr3" c) (hjoined : ∀ c : Fin n, joinedSp s' c = joinedSp s c)
    (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c)) (hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c)) :
    Abs s' st :=
  ⟨hA.split, hA.root, hA.kroot, hA.mem.trans (memOf_same hpte).symm, fun c => (hA.cr3 c).trans (hcr3 c.val).symm,
   fun c => (hA.joined c).trans (hjoined c).symm, hA.cpuset,
   hA.status.trans (statusOf_same hpte hopn hopf).symm, hA.opsKern,
   fun c => by rw [hid]; exact (hA.opsUser c).same (hph c) (hpa c),
   fun S hS => hA.opsOther S (fun c => by rw [← hid]; exact hS c)⟩

theorem pathsOf_same {c c' : Cpu} (hid : c'.id = c.id) (hcl : clearedOf c' = clearedOf c) :
    pathsOf c' = pathsOf c := by simp [pathsOf, hid, hcl]

theorem phaseOf_same {c c' : Cpu} (hcl : clearedOf c' = clearedOf c)
    (h : (53 ≤ c'.pc ∧ c'.pc ≤ 68 ∧ 53 ≤ c.pc ∧ c.pc ≤ 68) ∨
         (¬ (53 ≤ c'.pc ∧ c'.pc ≤ 69) ∧ ¬ (53 ≤ c.pc ∧ c.pc ≤ 69)) ∨
         (c.pc = 52 ∧ c'.pc = 53 ∧ clearedOf c' = 0)) :
    phaseOf c' = phaseOf c := by
  unfold phaseOf
  rw [hcl]
  rcases h with ⟨a, b, d, e⟩ | ⟨a, b⟩ | ⟨a, b, d⟩
  · simp only [a, b, d, e, and_self, ite_true]
  · (repeat' split) <;> omega
  · rw [hcl] at d; rw [a, b]; simp [d]

/-- An `if` in function position, applied. -/
theorem sp_ite_app {α β : Type} {P : Prop} [Decidable P] (f g : α → β) (a : α) :
    (if P then f else g) a = if P then f a else g a := by split <;> rfl

set_option hygiene false in
/-- The cleared count and the phase after a plain step: by the pc. -/
macro "sp_cl " hpc:ident : tactic =>
  `(tactic| ((try simp only [clearedOf, upd_apply, String.reduceEq, ite_true, ite_false, $hpc:ident, Nat.reduceLeDiff,
                             Nat.reduceEqDiff, true_and, and_true, false_and, and_false, true_or, or_true, false_or,
                             or_false, ↓reduceIte, Nat.reduceAdd, not_true_eq_false, not_false_eq_true, ne_eq]) <;> omega))

set_option hygiene false in
/-- Close a stutter goal after `step_simp`: the post-state's entries,
records, switch words, phases and paths are the old ones. -/
macro "sp_stutter " hpc:ident : tactic =>
  `(tactic| (refine hA.stutter ?_ ?_ ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_)
             · intro v; first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro S; first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro j; first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro c; first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro c; apply joinedSp_same <;> intro c' <;>
                 first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro c; by_cases hck : c = k
               · subst hck; simp
               · simp [upd_ne _ _ _ _ hck]
             · by_cases hck : c = k
               · subst hck; simp only [upd_same]
                 (try split) <;> (apply phaseOf_same <;> sp_cl $hpc)
               · simp [upd_ne _ _ _ _ hck]
             · by_cases hck : c = k
               · subst hck; simp only [upd_same]
                 (try split) <;> (refine pathsOf_same rfl ?_; sp_cl $hpc)
               · simp [upd_ne _ _ _ _ hck]))

/-- A step by `k` from a pc that is none of the protocol's (the entry
write at 28, the record's writes at 60 and 61, the clear at 62, the
cross-call at 68, the done at 69, the switch's stores at 78, 79 and
80) is a stutter of the machine. -/
theorem stutter_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc ≠ 28 ∧ (s.cpu k).pc ≠ 60 ∧ (s.cpu k).pc ≠ 61 ∧ (s.cpu k).pc ≠ 62 ∧
          (s.cpu k).pc ≠ 68 ∧ (s.cpu k).pc ≠ 69 ∧ (s.cpu k).pc ≠ 78 ∧ (s.cpu k).pc ≠ 79 ∧ (s.cpu k).pc ≠ 80) :
    Abs (step progA s k v) st := by
  have hk := h.cpu k
  by_cases h82 : 82 ≤ (s.cpu k).pc
  · have hnone : progA[(s.cpu k).pc]? = none := by
      rw [progA_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact hA
  -- the two CAS pcs: the lock word's write is to an irrelevant word either way
  by_cases hcas : (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 46
  · rcases hcas with hpc | hpc
    all_goals
      step_simp hpc progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
      by_cases e : s.g "owner" ((s.cpu k).l "l") = 0
      · simp only [e, eq_self_iff_true, ite_true]
        sp_stutter hpc
      · simp only [e, ite_false]
        sp_stutter hpc
  pc_cases (s.cpu k).pc : 82 with hpc
  all_goals first
    | omega
    | (have hdead := hk.dead; omega)
    | (step_simp hpc progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
       sp_stutter hpc)

/-! ### The protocol's steps -/

/-- Not mapped when its own entry is empty. -/
theorem Inv.not_mapped (h : Inv s) (f : Nat) (hf : s.g "pte" f = 0) : ¬ mappedIn s f := by
  rintro ⟨hf0, v, hv⟩
  have := h.pte_unique v f hv hf0
  subst this; rw [hf] at hv; exact hf0 hv.symm

/-- The walk to a space's table, and the owner of a path below it. -/
theorem parent_utab {st : St KPage Nat (Fin n)} (hA : Abs s st) (S j : Nat) :
    st.parent S [0] j = some (.utab S) := by
  simp [St.parent, VM.hd, St.base, hA.split, hA.root, hA.mem, walkFrom, memOf]

theorem ownerOf_user {st : St KPage Nat (Fin n)} (hA : Abs s st) (S j : Nat) :
    st.ownerOf S [0, j] = .user S := by
  simp [St.ownerOf, hA.split]

/-- A frame's subtree is itself. -/
theorem inSub_frame (m : KPage → Nat → Option KPage) (hm : ∀ f i, m (.frame f) i = none) (f : Nat) (y : KPage) :
    inSub m (.frame f) y ↔ y = .frame f := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | nil => simp [walkFrom] at hr; exact hr.symm
    | cons i r' => simp [walkFrom, hm] at hr
  · rintro rfl; exact ⟨[], rfl⟩

/-! The tables and statuses after each write, stated on any `s'` whose
words are the old ones but for the write. -/

theorem mappedIn_set {s s' : Sys n} (a w : Nat) (hg : ∀ v, s'.g "pte" v = if v = a then w else s.g "pte" v)
    (f : Nat) : mappedIn s' f ↔ f ≠ 0 ∧ (f = w ∨ ∃ v, v ≠ a ∧ s.g "pte" v = f) := by
  constructor
  · rintro ⟨hf, v, hv⟩
    rw [hg] at hv
    refine ⟨hf, ?_⟩
    by_cases hva : v = a
    · left; simp only [hva, ite_true] at hv; exact hv.symm
    · right; simp only [hva, ite_false] at hv; exact ⟨v, hva, hv⟩
  · rintro ⟨hf, hw | ⟨v, hva, hv⟩⟩
    · exact ⟨hf, a, by rw [hg]; simp [hw]⟩
    · exact ⟨hf, v, by rw [hg]; simp [hva, hv]⟩

/-- After `map`: entry `a` of its space's table names frame `a`. -/
theorem memOf_map {s s' : Sys n} (a : Nat) (ha : a ≠ 0) (hg : ∀ v, s'.g "pte" v = if v = a then a else s.g "pte" v) :
    memOf s' = fun pg i => if pg = .utab (spaceOf a) ∧ i = a then some (.frame a) else memOf s pg i := by
  funext pg i
  cases pg with
  | utab S =>
    simp only [memOf, hg]
    by_cases hi : i = a
    · subst hi
      by_cases hS : spaceOf i = S
      · subst hS; simp [ha]
      · simp [hS, Ne.symm hS]
    · simp [hi]
  | uroot S => simp [memOf]
  | kroot => simp [memOf]
  | frame f => simp [memOf]

theorem statusOf_map {s s' : Sys n} (a : Nat) (ha : a ≠ 0) (hpte : s.g "pte" a = 0)
    (hg : ∀ v, s'.g "pte" v = if v = a then a else s.g "pte" v)
    (hopn : ∀ S, s'.g "opn" S = s.g "opn" S) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (y : KPage) : statusOf s' y = if y = .frame a then .reachable else statusOf s y := by
  cases y with
  | frame f =>
    by_cases hf : f = a
    · subst hf
      have hm : mappedIn s' f := (mappedIn_set f f hg f).2 ⟨ha, Or.inl rfl⟩
      simp [statusOf, hm]
    · have hm : mappedIn s' f ↔ mappedIn s f := by
        rw [mappedIn_set a a hg f]
        constructor
        · rintro ⟨hf0, hfa | ⟨v, _, hv⟩⟩
          · exact absurd hfa hf
          · exact ⟨hf0, v, hv⟩
        · rintro ⟨hf0, v, hv⟩
          refine ⟨hf0, Or.inr ⟨v, ?_, hv⟩⟩
          rintro rfl; rw [hpte] at hv; exact hf0 hv.symm
      simp only [KPage.frame.injEq, hf, ite_false, statusOf, inRec_same hopn hopf f]
      by_cases hmm : mappedIn s f
      · simp only [hmm, hm.2 hmm, ite_true]
      · simp only [hmm, mt hm.1 hmm, ite_false]
  | kroot => simp [statusOf]
  | uroot S => simp [statusOf]
  | utab S => simp [statusOf]

/-- After the clear: entry `a` of its space's table is empty. -/
theorem memOf_unmap {s s' : Sys n} (a : Nat) (hg : ∀ v, s'.g "pte" v = if v = a then 0 else s.g "pte" v) :
    memOf s' = fun pg i => if pg = .utab (spaceOf a) ∧ i = a then none else memOf s pg i := by
  funext pg i
  cases pg with
  | utab S =>
    simp only [memOf, hg]
    by_cases hi : i = a
    · subst hi
      by_cases hS : spaceOf i = S
      · subst hS; simp
      · simp [hS, Ne.symm hS]
    · simp [hi]
  | uroot S => simp [memOf]
  | kroot => simp [memOf]
  | frame f => simp [memOf]

/-- After the clear of page `a`, which its space's record names: `a`
is detached by that space, nothing else changes. -/
theorem statusOf_unmap {s s' : Sys n} (h : Inv s) (a : Nat) (ha : a ≠ 0) (hpte : s.g "pte" a = a)
    (hg : ∀ v, s'.g "pte" v = if v = a then 0 else s.g "pte" v)
    (hopn : ∀ S, s'.g "opn" S = s.g "opn" S) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hrec : inRec s a) (y : KPage) :
    statusOf s' y = if y = .frame a then .detached (.user (spaceOf a)) else statusOf s y := by
  cases y with
  | frame f =>
    by_cases hf : f = a
    · subst hf
      have hm : ¬ mappedIn s' f := by
        rw [mappedIn_set f 0 hg f]
        rintro ⟨hf0, h0 | ⟨v, hvf, hv⟩⟩
        · exact hf0 h0
        · exact hvf (h.pte_unique v f hv hf0)
      have hr : inRec s' f := (inRec_same hopn hopf f).2 hrec
      simp [statusOf, hm, hr, ha]
    · have hm : mappedIn s' f ↔ mappedIn s f := by
        rw [mappedIn_set a 0 hg f]
        constructor
        · rintro ⟨hf0, h0 | ⟨v, _, hv⟩⟩
          · exact absurd h0 hf0
          · exact ⟨hf0, v, hv⟩
        · rintro ⟨hf0, v, hv⟩
          refine ⟨hf0, Or.inr ⟨v, ?_, hv⟩⟩
          rintro rfl; rw [hpte] at hv; exact hf hv.symm
      simp only [KPage.frame.injEq, hf, ite_false, statusOf, inRec_same hopn hopf f]
      by_cases hmm : mappedIn s f
      · simp only [hmm, hm.2 hmm, ite_true]
      · simp only [hmm, mt hm.1 hmm, ite_false]
  | kroot => simp [statusOf]
  | uroot S => simp [statusOf]
  | utab S => simp [statusOf]

/-- A write to a slot of space `S`'s record at or beyond its count
changes no status. -/
theorem statusOf_slot {s s' : Sys n} (S i w : Nat) (hi : s.g "opn" S ≤ i) (hi16 : i < 16)
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : ∀ S', s'.g "opn" S' = s.g "opn" S')
    (hopf : ∀ j, s'.g "opframe" j = if j = S * 16 + i then w else s.g "opframe" j) : statusOf s' = statusOf s := by
  have hr : ∀ f, inRec s' f ↔ inRec s f := by
    intro f; unfold inRec; simp only [hopn]
    constructor
    · rintro ⟨j, hj, hj16, hjf⟩; rw [hopf] at hjf
      have : spaceOf f * 16 + j ≠ S * 16 + i := by
        intro e
        have h1 : spaceOf f = S := by omega
        have h2 : j = i := by omega
        subst h1 h2; omega
      simp only [this, ite_false] at hjf; exact ⟨j, hj, hj16, hjf⟩
    · rintro ⟨j, hj, hj16, hjf⟩; refine ⟨j, hj, hj16, ?_⟩; rw [hopf]
      have : spaceOf f * 16 + j ≠ S * 16 + i := by
        intro e
        have h1 : spaceOf f = S := by omega
        have h2 : j = i := by omega
        subst h1 h2; omega
      simp only [this, ite_false]; exact hjf
  funext y
  cases y with
  | frame f =>
    have hm := mappedIn_same hg f
    simp only [statusOf, hr f]
    by_cases hmm : mappedIn s f
    · simp only [hmm, hm.2 hmm, ite_true]
    · simp only [hmm, mt hm.1 hmm, ite_false]
  | kroot => rfl
  | uroot S => rfl
  | utab S => rfl

/-- Space `S`'s count grows by a slot whose frame is still mapped: no
status changes. -/
theorem statusOf_grow {s s' : Sys n} (S i a : Nat) (hcnt : s.g "opn" S = i) (hslot : s.g "opframe" (S * 16 + i) = a)
    (ha : a ≠ 0) (hpte : s.g "pte" a = a)
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : ∀ S', s'.g "opn" S' = if S' = S then i + 1 else s.g "opn" S')
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j) : statusOf s' = statusOf s := by
  funext y
  cases y with
  | frame f =>
    have hm := mappedIn_same hg f
    simp only [statusOf]
    by_cases hmm : mappedIn s f
    · simp only [hmm, hm.2 hmm, ite_true]
    · have hfa : f ≠ a := fun e => hmm (by rw [e]; exact ⟨ha, a, hpte⟩)
      have hr : inRec s' f ↔ inRec s f := by
        unfold inRec; simp only [hopn, hopf]
        by_cases hS : spaceOf f = S
        · simp only [hS, ite_true, hcnt]
          constructor
          · rintro ⟨j, hj, hj16, hjf⟩
            have : j ≠ i := fun e => hfa (by rw [← hjf, e, hslot])
            exact ⟨j, by omega, hj16, hjf⟩
          · rintro ⟨j, hj, hj16, hjf⟩; exact ⟨j, by omega, hj16, hjf⟩
        · simp only [hS, ite_false]
      simp only [hmm, mt hm.1 hmm, ite_false, hr]
  | kroot => rfl
  | uroot S => rfl
  | utab S => rfl

/-- After space `S`'s `done`: its detached frames are free; the machine
also clears the detached pages' entries, of which a frame has none. -/
theorem statusOf_done {s s' : Sys n} (S : Nat) (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hopn : ∀ S', s'.g "opn" S' = if S' = S then 0 else s.g "opn" S') (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j) :
    statusOf s' = fun y => if statusOf s y = .detached (.user S) then .free else statusOf s y := by
  funext y
  cases y with
  | frame f =>
    have hm := mappedIn_same hg f
    by_cases hmm : mappedIn s f
    · simp [statusOf, hmm, hm.2 hmm]
    · simp only [statusOf, hmm, mt hm.1 hmm, ite_false]
      by_cases hS : spaceOf f = S
      · have h2 : ¬ (f ≠ 0 ∧ inRec s' f) := fun ⟨_, j, hj, _, _⟩ => by rw [hopn, hS] at hj; simp at hj
        simp only [h2, ite_false]
        by_cases hd : f ≠ 0 ∧ inRec s f
        · simp [hd, hS]
        · simp [hd]
      · have hr : inRec s' f ↔ inRec s f := by unfold inRec; simp [hopn, hopf, hS]
        simp only [hr]
        by_cases hd : f ≠ 0 ∧ inRec s f
        · simp [hd, hS]
        · simp [hd]
  | kroot => simp [statusOf]
  | uroot S' => simp [statusOf]
  | utab S' => simp [statusOf]

theorem memOf_done {s s' : Sys n} (S : Nat) (hg : ∀ v, s'.g "pte" v = s.g "pte" v) :
    (fun pg i => if statusOf s pg = .detached (.user S) then none else memOf s pg i) = memOf s' := by
  funext pg i
  rw [memOf_same hg]
  cases pg with
  | frame f => simp [memOf]
  | kroot => simp [statusOf]
  | uroot S' => simp [statusOf]
  | utab S' => simp [statusOf]

theorem ids_same (s : Sys n) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = (s.cpu c).id := by
  intro c
  by_cases hck : c = k
  · subst hck; simp [upd_same, hid]
  · simp [upd_ne _ _ _ _ hck]

/-- The operations after a step by `k` that leaves its phase and
paths alone, stated for the record's fields. -/
theorem ops_same {s s' : Sys n} {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c)) (hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c)) :
    (∀ c : Fin n, OpsOK (s'.cpu c) (st.ops (.user ((s'.cpu c).id + 1)))) ∧
    (∀ S, (∀ c : Fin n, S ≠ (s'.cpu c).id + 1) → st.ops (.user S) = none) :=
  ⟨fun c => by rw [hid]; exact (hA.opsUser c).same (hph c) (hpa c),
   fun S hS => hA.opsOther S (fun c => by rw [← hid]; exact hS c)⟩

/-- pc 28, the entry write: tlb.lean's `map`. -/
theorem map_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 28) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.mapE (by omega)
  have hw := hk.mapW hp
  have hi := hk.mapI (by omega)
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = 0 := (hk.mapHi (by omega)).h _ (Nat.le_refl _) hi
  have hop0 : s.g "opn" ((s.cpu k).id + 1) = 0 := hk.opnZero (by omega)
  have hnm := h.not_mapped _ hpte
  have hsp := spaceOf_pg (s.cpu k).id ((s.cpu k).l "i") hi
  have hfree : st.status (.frame (pg (s.cpu k).id ((s.cpu k).l "i"))) = .free := by
    have h2 : ¬ (pg (s.cpu k).id ((s.cpu k).l "i") ≠ 0 ∧ inRec s (pg (s.cpu k).id ((s.cpu k).l "i"))) :=
      fun ⟨_, j, hj, _, _⟩ => by rw [hsp, hop0] at hj; omega
    rw [hA.status]; simp only [statusOf, hnm, h2, ite_false]
  refine ⟨_, VM.Step.map ((s.cpu k).id + 1) [0] (pg (s.cpu k).id ((s.cpu k).l "i")) (.utab ((s.cpu k).id + 1))
            (.frame (pg (s.cpu k).id ((s.cpu k).l "i"))) (parent_utab hA _ _) ?_ hfree (fun h => by cases h), ?_⟩
  · rw [hA.mem]; simp [memOf, hpte]
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [he, hw]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsKern, ?_, ?_⟩
  · rw [hA.mem, ← hsp]
    exact (memOf_map (pg (s.cpu k).id ((s.cpu k).l "i")) (pg_pos _ _) (fun v => by simp [Store.set_def])).symm
  · funext y
    rw [hA.status]
    refine (statusOf_map (pg (s.cpu k).id ((s.cpu k).l "i")) (pg_pos _ _) hpte ?_ ?_ ?_ y).symm
    · intro v; simp [Store.set_def]
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  all_goals
    first
    | refine (ops_same hA (fun c => ?_) (fun c => ?_) (fun c => ?_)).1
    | refine (ops_same hA (fun c => ?_) (fun c => ?_) (fun c => ?_)).2
  all_goals
    by_cases hck : c = k
    · subst hck
      first
      | (simp only [upd_same]; done)
      | (simp only [upd_same]; apply phaseOf_same <;> simp [clearedOf, hp])
      | (simp only [upd_same]; refine pathsOf_same rfl ?_; simp [clearedOf, hp])
    · simp [upd_ne _ _ _ _ hck]

/-- A space of no CPU, read through the updated CPUs and the old. -/
theorem ne_ids_upd {s : Sys n} {k : Fin n} {c' : Cpu} {S : Nat}
    (hS : ∀ c : Fin n, S ≠ (upd s.cpu k c' c).id + 1) (hid : c'.id = (s.cpu k).id) : ∀ c : Fin n, S ≠ (s.cpu c).id + 1 := by
  intro c; have := hS c
  by_cases hck : c = k
  · subst hck; simp only [upd_same, hid] at this; exact this
  · simp only [upd_ne _ _ _ _ hck] at this; exact this

set_option hygiene false in
/-- The operations after a step by `k` at a pc that leaves its phase
and paths alone (the two obligations of `Abs` about `ops`). -/
macro "sp_ops " hp:ident : tactic =>
  `(tactic| (all_goals
               first
               | refine (ops_same hA (fun c => ?_) (fun c => ?_) (fun c => ?_)).1
               | refine (ops_same hA (fun c => ?_) (fun c => ?_) (fun c => ?_)).2
             all_goals
               by_cases hck : c = k
               · subst hck
                 first
                 | (simp only [upd_same]; done)
                 | (simp only [upd_same]; apply phaseOf_same <;> simp [clearedOf, $hp:ident])
                 | (simp only [upd_same]; refine pathsOf_same rfl ?_; simp [clearedOf, $hp:ident])
               · simp [upd_ne _ _ _ _ hck]))

/-- pc 60, the slot's store: a stutter; the slot is beyond the count. -/
theorem opset_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 60) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have hf := hk.unF (by omega)
  have hS := hk.sp (by omega)
  have hi := hk.unI (by omega)
  have hopn := hk.unOpn (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [hf, hS]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsKern, ?_, ?_⟩
  · rw [hA.mem]; refine (memOf_same ?_).symm; intro v; simp [Store.set_def]
  · rw [hA.status]
    refine (statusOf_slot ((s.cpu k).id + 1) ((s.cpu k).l "i") (pg (s.cpu k).id ((s.cpu k).l "i"))
              (Nat.le_of_eq hopn) (by omega) ?_ ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  sp_ops hp

/-- pc 61, the count's store: a stutter; the slot's frame is still mapped. -/
theorem opgrow_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 61) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have hS := hk.sp (by omega)
  have hi := hk.unI (by omega)
  have hopn := hk.unOpn (by omega)
  have hslot : s.g "opframe" (((s.cpu k).id + 1) * 16 + (s.cpu k).l "i") = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unRec' (by omega)).h _ (by omega)
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unHi (by omega)).h _ (Nat.le_refl _) hi
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [hS]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsKern, ?_, ?_⟩
  · rw [hA.mem]; refine (memOf_same ?_).symm; intro v; simp [Store.set_def]
  · rw [hA.status]
    refine (statusOf_grow ((s.cpu k).id + 1) ((s.cpu k).l "i") _ hopn hslot (pg_pos _ _) hpte ?_ ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  sp_ops hp

/-- The paths after one more clear. -/
theorem pathsOf_succ (id i : Nat) :
    (List.range (i + 1)).map (fun j => [0, pg id j]) = (List.range i).map (fun j => [0, pg id j]) ++ [[0, pg id i]] := by
  rw [List.range_succ, List.map_append]; rfl

/-- pc 62, the clear: tlb.lean's `unmap` by the space's user half,
opening the batch at its first clear and growing it after. -/
theorem unmap_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 62) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.unE (by omega)
  have hi := hk.unI (by omega)
  have hopn := hk.unOpn' (by omega)
  have hsp := spaceOf_pg (s.cpu k).id ((s.cpu k).l "i") hi
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unHi (by omega)).h _ (Nat.le_refl _) hi
  have hslot : s.g "opframe" (((s.cpu k).id + 1) * 16 + (s.cpu k).l "i") = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unRec' (by omega)).h _ (by omega)
  have hrec : inRec s (pg (s.cpu k).id ((s.cpu k).l "i")) :=
    ⟨(s.cpu k).l "i", by rw [hsp, hopn]; omega, by omega, by rw [hsp]; exact hslot⟩
  have hcl : clearedOf (s.cpu k) = (s.cpu k).l "i" := by simp [clearedOf, hp]
  have hmf : ∀ f i, st.mem (.frame f) i = none := fun f i => by rw [hA.mem]; rfl
  have hops := hA.opsUser k
  -- the owner's operation before: none at the first clear, written after
  have hprev : (st.ops (st.ownerOf ((s.cpu k).id + 1) ([0] ++ [pg (s.cpu k).id ((s.cpu k).l "i")])) = none ∧
                  pathsOf (s.cpu k) = []) ∨
      st.ops (st.ownerOf ((s.cpu k).id + 1) ([0] ++ [pg (s.cpu k).id ((s.cpu k).l "i")])) =
        some { paths := pathsOf (s.cpu k), phase := .written } := by
    simp only [List.cons_append, List.nil_append, ownerOf_user hA]
    rcases hops with ⟨ho, hph⟩ | ⟨hph, ho⟩ | ⟨r, hph, -, -⟩
    · left; refine ⟨ho, ?_⟩
      have : clearedOf (s.cpu k) = 0 := by
        unfold phaseOf at hph; simp only [hp, Nat.reduceLeDiff, and_self, ite_true] at hph
        split at hph <;> omega
      simp [pathsOf, this]
    · exact Or.inr ho
    · exfalso; unfold phaseOf at hph; simp only [hp, Nat.reduceLeDiff, and_self, ite_true] at hph
      split at hph <;> omega
  refine ⟨_, VM.Step.unmap ((s.cpu k).id + 1) [0] (pg (s.cpu k).id ((s.cpu k).l "i")) (.utab ((s.cpu k).id + 1))
            (.frame (pg (s.cpu k).id ((s.cpu k).l "i"))) (pathsOf (s.cpu k)) (parent_utab hA _ _) ?_ hprev
            (fun h => by cases h), ?_⟩
  · rw [hA.mem]; simp [memOf, hpte, hsp, pg_pos]
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [he]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, ?_⟩
  · rw [hA.mem, ← hsp]
    exact (memOf_unmap (pg (s.cpu k).id ((s.cpu k).l "i")) (fun v => by simp [Store.set_def])).symm
  · funext y
    simp only [hA.status, List.cons_append, List.nil_append, ownerOf_user hA, inSub_frame st.mem hmf]
    rw [← hsp]
    refine (statusOf_unmap h (pg (s.cpu k).id ((s.cpu k).l "i")) (pg_pos _ _) hpte ?_ ?_ ?_ hrec y).symm
    · intro v; simp [Store.set_def]
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  · simp [List.cons_append, List.nil_append, ownerOf_user hA, hA.opsKern]
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same, List.cons_append, List.nil_append, ownerOf_user hA, ite_true]
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · simp [phaseOf, clearedOf, hp]
      · congr 2
        simp only [pathsOf, clearedOf, hp, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_true, true_and, true_or,
                   or_true, false_or, or_false, ite_true, ite_false, Nat.reduceAdd]
        rw [pathsOf_succ]
    · simp only [upd_ne _ _ _ _ hck, List.cons_append, List.nil_append, ownerOf_user hA]
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).id + 1 := by have := h.id_ne hck; omega
      have : Owner.user ((s.cpu c).id + 1) ≠ Owner.user ((s.cpu k).id + 1) := fun e => hne (Owner.user.inj e)
      simp only [this, ite_false]
      exact hA.opsUser c
  · intro S hS
    simp only [List.cons_append, List.nil_append, ownerOf_user hA]
    have : Owner.user S ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
      have := hS k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    simp only [this, ite_false]
    exact hA.opsOther S (ne_ids_upd hS rfl)

/-- Reach composes. -/
theorem reach_trans {a b c : St KPage Nat (Fin n)} (h1 : VM.Reach a b) (h2 : VM.Reach b c) : VM.Reach a c := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact VM.Reach.step ih hs

/-- Every CPU of a list acknowledges an owner's operation in turn: the
operation's pending set loses the list, and nothing but the TLBs and
that operation changes. -/
theorem acks (o : Owner Nat) (st : St KPage Nat (Fin n)) (paths : List Path) (r : Fin n → Prop)
    (hop : st.ops o = some { paths := paths, phase := .flushing r }) :
    ∀ (L : List (Fin n)), L.Nodup → (∀ c ∈ L, r c) →
    ∃ st', VM.Reach st st' ∧ st'.split = st.split ∧ st'.root = st.root ∧ st'.kroot = st.kroot ∧
      st'.mem = st.mem ∧ st'.cr3 = st.cr3 ∧ st'.joined = st.joined ∧ st'.cpuset = st.cpuset ∧
      st'.status = st.status ∧ (∀ o', o' ≠ o → st'.ops o' = st.ops o') ∧
      st'.ops o = some { paths := paths, phase := .flushing (fun c => r c ∧ c ∉ L) } := by
  intro L
  induction L generalizing st r with
  | nil =>
    intro _ _
    refine ⟨st, VM.Reach.refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
    rw [hop]
    have : (fun c => r c ∧ c ∉ ([] : List (Fin n))) = r :=
      funext fun c => propext ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
    rw [this]
  | cons c L' ih =>
    intro hnd hr
    have hc : r c := hr c (List.mem_cons.2 (Or.inl rfl))
    have hnd' : L'.Nodup := (List.nodup_cons.1 hnd).2
    have hcL : c ∉ L' := (List.nodup_cons.1 hnd).1
    let st1 : St KPage Nat (Fin n) :=
      { st with tlb := fun c' p x => st.tlb c' p x ∧ ¬ (c' = c ∧ Op.touches { paths := paths, phase := .flushing r } p),
                ops := fun o' => if o' = o
                  then some { paths := paths, phase := .flushing (fun c' => r c' ∧ c' ≠ c) }
                  else st.ops o' }
    have hs1 : VM.Step st st1 := VM.Step.ack o { paths := paths, phase := .flushing r } r c hop rfl hc
    have hop1 : st1.ops o = some { paths := paths, phase := .flushing (fun c' => r c' ∧ c' ≠ c) } := by
      simp [st1]
    obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      ih st1 (fun c' => r c' ∧ c' ≠ c) hop1 hnd'
        (fun c' hc' => ⟨hr c' (List.mem_cons.2 (Or.inr hc')), fun e => hcL (e ▸ hc')⟩)
    refine ⟨st', reach_trans (VM.Reach.step VM.Reach.refl hs1) hre,
            h1, h2, h3, h4, h5, h6, h7, h8, fun o' ho' => (h9 o' ho').trans (by simp [st1, ho']), ?_⟩
    rw [h10]
    have hfun : (fun c' => (r c' ∧ c' ≠ c) ∧ c' ∉ L') = fun c' => r c' ∧ c' ∉ c :: L' := by
      funext c'
      apply propext
      constructor
      · rintro ⟨⟨hr', hne⟩, hnm⟩
        refine ⟨hr', fun hm => ?_⟩
        rcases List.mem_cons.1 hm with e | e
        · exact hne e
        · exact hnm e
      · rintro ⟨hr', hnm⟩
        exact ⟨⟨hr', fun e => hnm (List.mem_cons.2 (Or.inl e))⟩, fun hm => hnm (List.mem_cons.2 (Or.inr hm))⟩
    rw [hfun]

/-- pc 68, the cross-call: tlb.lean's `snapshot` of the space's set,
then every member's `ack`. On return every member of the snapshot has
flushed. -/
theorem flush_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 68) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hi4 := hk.unIEnd (by omega)
  have hph : phaseOf (s.cpu k) = 1 := by simp [phaseOf, clearedOf, hp, hi4]
  rcases hA.opsUser k with ⟨-, hw⟩ | ⟨-, ho⟩ | ⟨r, hw, -, -⟩
  all_goals try (exfalso; omega)
  -- the snapshot
  let S := (s.cpu k).id + 1
  let st1 : St KPage Nat (Fin n) :=
    { st with ops := fun o' => if o' = .user S
                      then some { paths := pathsOf (s.cpu k), phase := .flushing (st.members (.user S)) } else st.ops o' }
  have hs1 : VM.Step st st1 := VM.Step.snapshot (.user S) _ ho rfl
  have hop1 : st1.ops (.user S) = some { paths := pathsOf (s.cpu k), phase := .flushing (st.members (.user S)) } := by
    simp [st1]
  -- the members acknowledge: the CPUs in the space's set
  let L : List (Fin n) := (List.finRange n).filter (fun c => decide (st.cpuset S c))
  have hLnd : L.Nodup := (List.nodup_finRange n).filter _
  have hmemL : ∀ c, c ∈ L ↔ st.cpuset S c := by
    intro c
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hmembers : ∀ c, st.members (.user S) c ↔ st.cpuset S c := fun c => Iff.rfl
  obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    acks (.user S) st1 (pathsOf (s.cpu k)) (st.members (.user S)) hop1 L hLnd (fun c hc => (hmemL c).1 hc)
  refine ⟨st', reach_trans (VM.Reach.step VM.Reach.refl hs1) hre, ?_⟩
  have hst1 : st1.split = st.split ∧ st1.root = st.root ∧ st1.kroot = st.kroot ∧ st1.mem = st.mem ∧ st1.cr3 = st.cr3 ∧
      st1.joined = st.joined ∧ st1.cpuset = st.cpuset ∧ st1.status = st.status ∧ st1.ops .kern = st.ops .kern :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1]⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  refine ⟨h1.trans (hst1.1.trans hA.split), fun S' => (congrFun h2 S').trans (congrFun hst1.2.1 S' ▸ hA.root S'),
          h3.trans (hst1.2.2.1.trans hA.kroot), ?_,
          fun c => (congrFun h5 c).trans (congrFun hst1.2.2.2.2.1 c ▸ hA.cr3 c),
          fun c => (congrFun h6 c).trans (congrFun hst1.2.2.2.2.2.1 c ▸ hA.joined c),
          fun S' c => by rw [h7, hst1.2.2.2.2.2.2.1, h5, hst1.2.2.2.2.1, h6, hst1.2.2.2.2.2.1]; exact hA.cpuset S' c,
          ?_, ?_, ?_, ?_⟩
  · rw [h4, hst1.2.2.2.1, hA.mem]; refine (memOf_same ?_).symm; intro v; rfl
  · rw [h8, hst1.2.2.2.2.2.2.2.1, hA.status]; refine (statusOf_same ?_ ?_ ?_).symm
    · intro v; rfl
    · intro S'; rfl
    · intro j; rfl
  · rw [h9 .kern (by simp), hst1.2.2.2.2.2.2.2.2]; exact hA.opsKern
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine Or.inr (Or.inr ⟨fun c => st.members (.user S) c ∧ c ∉ L, ?_, ?_, ?_⟩)
      · simp [phaseOf]
      · intro c' hc'; exact hc'.2 ((hmemL c').2 ((hmembers c').1 hc'.1))
      · rw [h10]; congr 2; simp [pathsOf, clearedOf, hp]
    · simp only [upd_ne _ _ _ _ hck]
      have hne : Owner.user ((s.cpu c).id + 1) ≠ Owner.user S := fun e => by
        have := h.id_ne hck; have := Owner.user.inj e; omega
      rw [h9 _ hne]; simp only [st1, hne, ite_false]; exact hA.opsUser c
  · intro S' hS'
    have hne : Owner.user S' ≠ Owner.user S := fun e => by
      have := hS' k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    rw [h9 _ hne]; simp only [st1, hne, ite_false]
    exact hA.opsOther S' (ne_ids_upd hS' rfl)

/-- pc 69, the record's clear: tlb.lean's `done` for the space's user half. -/
theorem done_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 69) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hS := hk.sp (by omega)
  have hph : phaseOf (s.cpu k) = 3 := by simp [phaseOf, hp]
  rcases hA.opsUser k with ⟨-, hw⟩ | ⟨hw, -⟩ | ⟨r, -, hr, ho⟩
  all_goals try (exfalso; omega)
  refine ⟨_, VM.Step.done (.user ((s.cpu k).id + 1)) _ r ho rfl hr, ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  simp only [hS]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, ?_⟩
  · rw [hA.status, hA.mem]; refine memOf_done _ ?_; intro v; simp [Store.set_def]
  · rw [hA.status]
    refine (statusOf_done ((s.cpu k).id + 1) ?_ ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · intro S'; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  · simp [hA.opsKern]
  · intro c
    by_cases hck : c = k
    · subst hck; simp only [upd_same, ite_true]; exact Or.inl ⟨rfl, by simp [phaseOf]⟩
    · simp only [upd_ne _ _ _ _ hck]
      have hne : Owner.user ((s.cpu c).id + 1) ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
        have := h.id_ne hck; have := Owner.user.inj e; omega
      simp only [hne, ite_false]; exact hA.opsUser c
  · intro S' hS'
    have hne : Owner.user S' ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
      have := hS' k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    simp only [hne, ite_false]
    exact hA.opsOther S' (ne_ids_upd hS' rfl)

/-! ### The switch -/

/-- The machine's state under a step by `k` that changes only its own
switch words in ways the abstraction does not see: the loaded space
word rewritten with its value, the joined word rewritten to one the
abstraction reads the same. -/
theorem Abs.switch_stutter {s s' : Sys n} {st : St KPage Nat (Fin n)} (hA : Abs s st) (k : Fin n)
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : ∀ S, s'.g "opn" S = s.g "opn" S)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hcr3 : ∀ c, s'.g "cr3" c = s.g "cr3" c) (hjoined : ∀ c : Fin n, joinedSp s' c = joinedSp s c)
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c) (hid : (s'.cpu k).id = (s.cpu k).id)
    (hph : phaseOf (s'.cpu k) = phaseOf (s.cpu k)) (hpa : pathsOf (s'.cpu k) = pathsOf (s.cpu k)) :
    Abs s' st := by
  have hid' : ∀ c, (s'.cpu c).id = (s.cpu c).id := fun c => by
    by_cases hck : c = k
    · subst hck; exact hid
    · rw [hcpu c hck]
  refine hA.stutter hpte hopn hopf hcr3 hjoined hid' (fun c => ?_) (fun c => ?_)
  · by_cases hck : c = k
    · subst hck; exact hph
    · rw [hcpu c hck]
  · by_cases hck : c = k
    · subst hck; exact hpa
    · rw [hcpu c hck]

/-- Another CPU's index is not this CPU's. -/
theorem val_ne_of_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : c.val ≠ (s.cpu k).id := fun e =>
  hck (Fin.ext (by rw [e, h.ids k]))

/-- pc 78, the switch's first store: tlb.lean's `join` when the
target differs from the loaded space, a stutter when it is the same.
The `if`s on CPUs below are the machine's, decided classically, so
the fields are proved in place rather than through stated lemmas. -/
theorem join_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 78) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hj0 := hk.joined0 (by omega)
  have hjn : st.joined k = none := by rw [hA.joined]; simp [joinedSp, ← hidk, hj0]
  by_cases hT : (s.cpu k).l "T" = s.g "cr3" (s.cpu k).id
  · -- the same space: nothing the machine sees
    refine ⟨st, VM.Reach.refl, ?_⟩
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    refine hA.switch_stutter k (fun v => by simp [Store.set_def]) (fun S => by simp [Store.set_def])
      (fun j => by simp [Store.set_def]) (fun c => by simp [Store.set_def]) (fun c => ?_)
      (fun c hck => by simp [upd_ne _ _ _ _ hck]) (by simp) (by simp [phaseOf, hp]) (by simp [pathsOf, clearedOf, hp])
    by_cases hck : c = k
    · rw [hck]; simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, ← hidk, ite_true, hT, hj0]
      simp
    · have hc := val_ne_of_ne h hck
      simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, hc]
  · refine ⟨_, VM.Reach.step VM.Reach.refl (VM.Step.join k ((s.cpu k).l "T") hjn), ?_⟩
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    refine ⟨hA.split, hA.root, hA.kroot, ?_, fun c => by rw [hA.cr3]; simp [Store.set_def], ?_, ?_, ?_, hA.opsKern, ?_, ?_⟩
    · rw [hA.mem]; refine (memOf_same ?_).symm; intro v; simp [Store.set_def]
    · intro c
      by_cases hck : c = k
      · rw [hck]
        simp only [eq_self_iff_true, ↓reduceIte, joinedSp, Store.set_def, String.reduceEq, false_and, true_and,
                   ite_false, ← hidk]
        have h1 : ¬ ((s.cpu k).l "T" + 1 = 0 ∨ (s.cpu k).l "T" + 1 = s.g "cr3" (s.cpu k).id + 1) := by omega
        simp only [h1, ite_false, Nat.add_sub_cancel]
      · have hc := val_ne_of_ne h hck
        simp only [hck, ↓reduceIte, joinedSp, Store.set_def, String.reduceEq, false_and, true_and, hc, ite_false]
        rw [hA.joined]; rfl
    · intro S c
      dsimp only
      rw [hA.cpuset]
      by_cases hck : c = k
      · rw [hck, hjn]
        simp only [eq_self_iff_true, ↓reduceIte, and_true, Option.some.injEq, reduceCtorEq, or_false]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · first | exact Or.inr h | exact Or.inr h.symm
        · rintro (h | h)
          · exact Or.inl h
          · first | exact Or.inr h | exact Or.inr h.symm
      · simp only [hck, ↓reduceIte, and_false, or_false]
    · rw [hA.status]; refine (statusOf_same ?_ ?_ ?_).symm
      · intro v; simp [Store.set_def]
      · intro S; simp [Store.set_def]
      · intro j; simp [Store.set_def]
    sp_ops hp

/-- pc 79, the switch's second store: tlb.lean's `load` when the
target differs from the loaded space, a stutter when it is the same. -/
theorem load_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 79) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hjT := hk.joinedT (by omega)
  by_cases hT : (s.cpu k).l "T" = s.g "cr3" (s.cpu k).id
  · -- the same space: the loaded word keeps its value
    refine ⟨st, VM.Reach.refl, ?_⟩
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    refine hA.switch_stutter k (fun v => by simp [Store.set_def]) (fun S => by simp [Store.set_def])
      (fun j => by simp [Store.set_def]) (fun c => ?_) (fun c => ?_)
      (fun c hck => by simp [upd_ne _ _ _ _ hck]) (by simp) (by simp [phaseOf, hp]) (by simp [pathsOf, clearedOf, hp])
    · simp only [Store.set_def, true_and]
      by_cases hc : c = (s.cpu k).id
      · simp [hc, hT]
      · simp [hc]
    · by_cases hck : c = k
      · rw [hck]; simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, ← hidk, ite_true, hT]
      · have hc := val_ne_of_ne h hck
        simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, hc]
  · have hjs : st.joined k = some ((s.cpu k).l "T") := by
      rw [hA.joined]; simp only [joinedSp, ← hidk, hjT]
      have h1 : ¬ ((s.cpu k).l "T" + 1 = 0 ∨ (s.cpu k).l "T" + 1 = s.g "cr3" (s.cpu k).id + 1) := by omega
      simp [h1, hT]
    refine ⟨_, VM.Reach.step VM.Reach.refl (VM.Step.load k ((s.cpu k).l "T") hjs), ?_⟩
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
    refine ⟨hA.split, hA.root, hA.kroot, ?_, ?_, ?_, ?_, ?_, hA.opsKern, ?_, ?_⟩
    · rw [hA.mem]; refine (memOf_same ?_).symm; intro v; simp [Store.set_def]
    · intro c
      by_cases hck : c = k
      · rw [hck]; simp only [eq_self_iff_true, ↓reduceIte, Store.set_def, true_and, ← hidk]
      · have hc := val_ne_of_ne h hck
        simp only [hck, ↓reduceIte, Store.set_def, true_and, hc, ite_false]; exact hA.cr3 c
    · intro c
      by_cases hck : c = k
      · rw [hck]
        simp only [eq_self_iff_true, ↓reduceIte, joinedSp, Store.set_def, String.reduceEq, false_and, true_and,
                   ite_false, ← hidk, hjT]
        simp
      · have hc := val_ne_of_ne h hck
        simp only [hck, ↓reduceIte, joinedSp, Store.set_def, String.reduceEq, false_and, true_and, hc, ite_false]
        rw [hA.joined]; rfl
    · intro S c
      dsimp only
      rw [hA.cpuset]
      by_cases hck : c = k
      · rw [hck, hjs]
        simp only [eq_self_iff_true, ↓reduceIte, true_and, Option.some.injEq, reduceCtorEq, or_false, ne_eq]
        constructor
        · rintro ⟨h | h, hn⟩
          · by_cases hST : S = (s.cpu k).l "T"
            · first | exact hST | exact hST.symm
            · exact absurd ⟨h.symm, hST⟩ hn
          · first | exact h | exact h.symm
        · intro hTS
          refine ⟨Or.inr ?_, fun ⟨_, hne⟩ => hne ?_⟩
          · first | exact hTS | exact hTS.symm
          · first | exact hTS | exact hTS.symm
      · simp only [hck, ↓reduceIte, false_and, not_false_eq_true, and_true]
    · rw [hA.status]; refine (statusOf_same ?_ ?_ ?_).symm
      · intro v; simp [Store.set_def]
      · intro S; simp [Store.set_def]
      · intro j; simp [Store.set_def]
    sp_ops hp

/-- pc 80, the switch's third store: the joined word is cleared, which
the abstraction already read as none, since it named the loaded space. -/
theorem unjoin_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 80) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hjT := hk.joinedT (by omega)
  have hcT := hk.cr3T hp
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf]
  refine hA.switch_stutter k (fun v => by simp [Store.set_def]) (fun S => by simp [Store.set_def])
    (fun j => by simp [Store.set_def]) (fun c => by simp [Store.set_def]) (fun c => ?_)
    (fun c hck => by simp [upd_ne _ _ _ _ hck]) (by simp) (by simp [phaseOf, hp]) (by simp [pathsOf, clearedOf, hp])
  by_cases hck : c = k
  · rw [hck]; simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, ← hidk, ite_true, hjT, hcT]
    simp
  · have hc := val_ne_of_ne h hck
    simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, hc]

/-- Every step of the program is a run of the machine. -/
theorem sim (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st) :
    ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  by_cases h28 : (s.cpu k).pc = 28
  · obtain ⟨st', hs, hA'⟩ := map_step k v h hA h28; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h60 : (s.cpu k).pc = 60
  · exact ⟨st, VM.Reach.refl, opset_step k v h hA h60⟩
  by_cases h61 : (s.cpu k).pc = 61
  · exact ⟨st, VM.Reach.refl, opgrow_step k v h hA h61⟩
  by_cases h62 : (s.cpu k).pc = 62
  · obtain ⟨st', hs, hA'⟩ := unmap_step k v h hA h62; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h68 : (s.cpu k).pc = 68
  · exact flush_step k v h hA h68
  by_cases h69 : (s.cpu k).pc = 69
  · obtain ⟨st', hs, hA'⟩ := done_step k v h hA h69; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h78 : (s.cpu k).pc = 78
  · exact join_step k v h hA h78
  by_cases h79 : (s.cpu k).pc = 79
  · exact load_step k v h hA h79
  by_cases h80 : (s.cpu k).pc = 80
  · exact ⟨st, VM.Reach.refl, unjoin_step k v h hA h80⟩
  exact ⟨st, VM.Reach.refl, stutter_step k v h hA ⟨h28, h60, h61, h62, h68, h69, h78, h79, h80⟩⟩

/-! ## The kernel and the hardware together -/

inductive CReach : Sys n → St KPage Nat (Fin n) → Prop
  | start : CReach (init n) (absOf (init n) (fun _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReach s st → VM.Reach st st' → Abs (step progA s k v) st' → CReach (step progA s k v) st'
  | fill {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (hd : st.derivable c p x) :
      CReach s st → CReach s { st with tlb := fun c' p' x' => st.tlb c' p' x' ∨ (c' = c ∧ p' = p ∧ x' = x) }
  | evict {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) :
      CReach s st → CReach s { st with tlb := fun c' p' x' => st.tlb c' p' x' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x) }

/-- `Abs` says nothing about the TLBs. -/
theorem Abs.tlb {s : Sys n} {st : St KPage Nat (Fin n)} (hA : Abs s st) (t : Fin n → Path → KPage → Prop) :
    Abs s { st with tlb := t } :=
  ⟨hA.split, hA.root, hA.kroot, hA.mem, hA.cr3, hA.joined, hA.cpuset, hA.status, hA.opsKern, hA.opsUser, hA.opsOther⟩

theorem phaseOf_init (c : Fin n) : phaseOf ((init n).cpu c) = 0 := by simp [phaseOf, init]

/-- Along every combined trace the program is reachable, the machine's
state is the program's, and the machine's invariant holds. -/
theorem creach_inv {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) :
    Model.Reach progA (init n) s ∧ Abs s st ∧ VM.Inv st := by
  induction h with
  | start => exact ⟨Model.Reach.refl, absOf_abs phaseOf_init _, abs_init_inv⟩
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x hd _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x hd) ih.2.2⟩
  | evict c p x _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x) ih.2.2⟩

/-- The program never asks the machine for a step it forbids. -/
theorem creach_sim {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (v : Nat) :
    ∃ st', CReach (step progA s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creach_inv h
  obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr) hA
  exact ⟨st', CReach.soft k v h hre hA'⟩

/-! ## The chain -/

/-- The frames reached from `f` through `next` in at most `m` links,
stopping at the null frame. -/
def chainOf (g : Store) (f : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => if f = 0 then [] else f :: chainOf g (g "next" f) m

/-- The run's frames from `j` down. -/
def runDown (id : Nat) : Nat → List Nat
  | 0 => []
  | j + 1 => pg id j :: runDown id j

theorem chain_run {g : Store} {id : Nat} (hc : chainBelow (g "next") id 4) :
    ∀ m, m ≤ 4 → chainOf g (prevOf id m) m = runDown id m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [chainOf, prevOf, runDown, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    have hp : pg id j ≠ 0 := pg_pos id j
    simp only [hp, ite_false]
    congr 1
    rw [hc.h j (by omega)]
    exact ih (by omega)

/-! ## The theorems -/

/-- At pc 71, where `space_unmap_run` returns: each frame of the run is
free to the machine, so in no CPU's TLB and in no table (tlb.lean,
free_uncached, free_unreferenced), and the chain from `head` is the
run's frames. -/
theorem clean_of_abs {s : Sys n} {st : St KPage Nat (Fin n)} (h : Inv s) (hA : Abs s st) (hI : VM.Inv st)
    (k : Fin n) (hp : (s.cpu k).pc = 71) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  have hk := h.cpu k
  have hn := hk.unN (by omega)
  have hva := hk.unVa (by omega)
  have hall := hk.unAll hp
  have hi4 := hk.unIEnd (by omega)
  have hhead := hk.unHead (by omega)
  have hchain := hk.unChain (by omega)
  have hop0 := hk.opnZero (by omega)
  refine ⟨fun j hj => ?_, ?_⟩
  · have hpg : (s.cpu k).l "va" + j = pg (s.cpu k).id j := by rw [hva]; rfl
    rw [hpg]
    have hpte : s.g "pte" (pg (s.cpu k).id j) = 0 := hall.h j (Nat.zero_le _) (by omega)
    have hnm := h.not_mapped _ hpte
    have hnr : ¬ inRec s (pg (s.cpu k).id j) := by
      rintro ⟨j', hj', -, -⟩
      rw [spaceOf_pg _ _ (by omega), hop0] at hj'; omega
    have hfree : st.status (.frame (pg (s.cpu k).id j)) = .free := by
      rw [hA.status]
      have h2 : ¬ (pg (s.cpu k).id j ≠ 0 ∧ inRec s (pg (s.cpu k).id j)) := fun ⟨_, hr⟩ => hnr hr
      simp only [statusOf, hnm, h2, ite_false]
    exact ⟨fun c p => VM.free_uncached hI _ hfree c p, fun P i => VM.free_unreferenced hI _ hfree P i⟩
  · rw [hn, hhead, hi4]
    exact chain_run (by rw [← hi4]; exact hchain) 4 (Nat.le_refl _)

theorem unmap_clean {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 71) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  obtain ⟨hr, hA, hI⟩ := creach_inv h
  exact clean_of_abs (inv_reach hr) hA hI k hp

/-! ## The same, read off the concrete program

Concrete 14..51 and 102..139 are `acquire`, 59..90 and 160..191 are
`release`. -/
def phiTable : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] ++ acquireMap.map (· + 14) ++ [22, 23, 24, 25, 26, 27, 28] ++
  releaseMap.map (· + 29) ++ [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] ++ acquireMap.map (· + 43) ++
  [51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] ++ releaseMap.map (· + 70) ++
  [71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81]

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte" || w == "opframe" || w == "opn" ||
                      w == "next" || w == "cr3" || w == "joined"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "va" || x == "f" || x == "e" ||
                      x == "x" || x == "word" || x == "op" || x == "held" || x == "run" ||
                      x == "i" || x == "n" || x == "head" || x == "S" || x == "T"
    φ := fun p => phiTable.getD p 82 }

theorem respects_ok : respects rmap progA = true := by decide
set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by decide

/-- `Abs` reads the entries, the records, the switch words, the pcs,
the loop counters and the ids: what the projection keeps. -/
theorem Abs.congr {s s' : Sys n} {st : St KPage Nat (Fin n)}
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : ∀ S, s'.g "opn" S = s.g "opn" S)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hcr3 : ∀ c, s'.g "cr3" c = s.g "cr3" c) (hjoined : ∀ c, s'.g "joined" c = s.g "joined" c)
    (hpc : ∀ c, (s'.cpu c).pc = (s.cpu c).pc) (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hi : ∀ c, (s'.cpu c).l "i" = (s.cpu c).l "i") :
    Abs s' st ↔ Abs s st := by
  have hmem := memOf_same hpte
  have hst := statusOf_same hpte hopn hopf
  have hcl : ∀ c, clearedOf (s'.cpu c) = clearedOf (s.cpu c) := fun c => by simp [clearedOf, hpc, hi]
  have hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c) := fun c => by simp [phaseOf, hpc, hcl]
  have hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c) := fun c => by simp [pathsOf, hcl, hid]
  have hj : ∀ c : Fin n, joinedSp s' c = joinedSp s c := joinedSp_same hcr3 hjoined
  constructor
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem, fun c => (hA.cr3 c).trans (hcr3 c.val),
           fun c => (hA.joined c).trans (hj c), hA.cpuset, hA.status.trans hst, hA.opsKern,
           fun c => by rw [← hid]; exact (hA.opsUser c).same (hph c).symm (hpa c).symm,
           fun S hS => hA.opsOther S (fun c => by rw [hid]; exact hS c)⟩
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem.symm, fun c => (hA.cr3 c).trans (hcr3 c.val).symm,
           fun c => (hA.joined c).trans (hj c).symm, hA.cpuset, hA.status.trans hst.symm, hA.opsKern,
           fun c => by rw [hid]; exact (hA.opsUser c).same (hph c) (hpa c),
           fun S hS => hA.opsOther S (fun c => by rw [← hid]; exact hS c)⟩

theorem Abs.proj {s : Sys n} {st : St KPage Nat (Fin n)} : Abs (rmap.projS s) st ↔ Abs s st :=
  Abs.congr (fun v => by simp [RMap.projS, RMap.store, rmap]) (fun S => by simp [RMap.projS, RMap.store, rmap])
    (fun j => by simp [RMap.projS, RMap.store, rmap]) (fun c => by simp [RMap.projS, RMap.store, rmap])
    (fun c => by simp [RMap.projS, RMap.store, rmap]) (fun c => rfl) (fun c => rfl)
    (fun c => by simp [RMap.projS, RMap.proj, RMap.locals, rmap])

inductive CReachC : Sys n → St KPage Nat (Fin n) → Prop
  | start : CReachC (init n) (absOf (init n) (fun _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReachC s st → VM.Reach st st' → Abs (rmap.absS (step progC s k v)) st' → CReachC (step progC s k v) st'
  | fill {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (hd : st.derivable c p x) :
      CReachC s st → CReachC s { st with tlb := fun c' p' x' => st.tlb c' p' x' ∨ (c' = c ∧ p' = p ∧ x' = x) }
  | evict {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) :
      CReachC s st → CReachC s { st with tlb := fun c' p' x' => st.tlb c' p' x' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x) }

theorem phi_zero : rmap.φ 0 = 0 := by decide

theorem absS_init : rmap.absS (init n) = init n := by
  have hl : rmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero, hl]

theorem creachC_inv {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) :
    Model.Reach progC (init n) s ∧ Abs (rmap.absS s) st ∧ VM.Inv st := by
  induction h with
  | start =>
    refine ⟨Model.Reach.refl, ?_, abs_init_inv⟩
    rw [absS_init]; exact absOf_abs phaseOf_init _
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x hd _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x hd) ih.2.2⟩
  | evict c p x _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x) ih.2.2⟩

/-- Every step of the concrete program, the one the C has, has its run
of the machine. -/
theorem creachC_sim {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n) (v : Nat) :
    ∃ st', CReachC (step progC s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rcases sim_step rmap sim_ok s k v with h1 | h2
  · exact ⟨st, CReachC.soft k v h VM.Reach.refl (by rw [h1]; exact hA)⟩
  · rw [he] at hA
    obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr') (Abs.proj.1 hA)
    refine ⟨st', CReachC.soft k v h hre ?_⟩
    rw [h2, he, ← projS_step rmap respects_ok]
    exact Abs.proj.2 hA'

/-- A kept word reads the same in the concrete state and its abstraction. -/
theorem refines_word {s s' : Sys n} (he : rmap.absS s = rmap.projS s') {w : String} (hw : rmap.keepW w = true) (i : Nat) :
    s.g w i = s'.g w i := by
  have := congrArg (fun t => t.g w i) he
  simpa [RMap.absS, RMap.projS, RMap.store, hw] using this

theorem chainOf_congr {g g' : Store} (hn : ∀ f, g' "next" f = g "next" f) (f : Nat) :
    ∀ m, chainOf g' f m = chainOf g f m := by
  intro m
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [chainOf, hn]; split <;> simp [ih]

/-- The theorem the C has: when `space_unmap_run` is about to return
`head` (concrete pc 193, after the release), each of the `n` frames of
the run from `va` is in no CPU's TLB and in no table, and the chain
from `head` through `vnext` is those frames, last first. -/
theorem unmap_clean_c {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : (s.cpu k).pc = 193) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 71 := by rw [← refines_pc rmap he k, hp]; decide
  have hva : (s'.cpu k).l "va" = (s.cpu k).l "va" := (refines_local rmap he k (by decide)).symm
  have hn : (s'.cpu k).l "n" = (s.cpu k).l "n" := (refines_local rmap he k (by decide)).symm
  have hhead : (s'.cpu k).l "head" = (s.cpu k).l "head" := (refines_local rmap he k (by decide)).symm
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  have hnext : ∀ f, s.g "next" f = s'.g "next" f := fun f => refines_word he (by decide) f
  rw [← hva, ← hn, ← hhead, ← hid, chainOf_congr hnext]
  exact clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- info: 'VM.Space.unmap_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean

/-- info: 'VM.Space.unmap_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_c

/-- info: 'VM.Space.creachC_sim' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms creachC_sim

end VM.Space
