-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec
import concurrency.adaptive_call
import vm.tlb

/-!
# vm/kva.lean

Map and unmap on the kernel virtual area (PLAN.md, item 9), as
vm/kva.c: `kva_map(va, f)` writes the leaf entry of page `va` to name
frame `f`; `kva_unmap_run(va, n)` clears the entries of the `n` pages
from `va`, one batch, runs the shootdown protocol of vm/tlb.lean once
for the batch, and returns the frames as a chain, each of which is by
then in no TLB and no table (`unmap_clean` below). Both run under the
adaptive lock `kva_lock`, through its specification
(concurrency/adaptive_spec.lean), as memory_management/page_alloc/
frame.lean uses it.

The words. `pte[e]` is the leaf entry `e` names (`pte_t *` in the C,
`e[0]`): 0, or the frame it maps. The in-flight record of the kernel
half's one operation is `opn` (`kva_op.n`) and `opframe[i]` for
`i < opn` (`kva_op.frame[i]`): the frames the batch has detached so
far. This is tlb.lean's `detached` status made concrete, as PLAN.md
asks: a frame is reachable when some entry names it, detached when the
record names it and no entry does, free otherwise (`statusOf`).
`next[f]` is the frame's chain link (`f->vnext`), through which the
batch is returned. `kcpus` is `kernel_cpus` (vm/space.h), read once by
the batch as its snapshot of the set.

The trusted primitives this module calls, each named by the call's
text and modelled by the statement inside the call (arch/x86_64/
INVARIANTS.md, "vm/kva_prims.h"): `e = mmu_kpte(va)` returns the leaf
entry of `va`, making the tables above it, and the model names the
entry by its page (`e = va`; the batch's `va + (i << PAGE_SHIFT)` is
`va + i`); `word = kva_word(f)` and `f = kva_frame(x)` are the
encoding of a present entry and its inverse, and the model identifies
the word with the frame; `tlb_unmap_fence()` is the HAL's fence
(`.fence` to the proofs); `xcall2(XCALL_TLB_FLUSH, va, n, members)`
flushes the `n` pages from `va` on every CPU of the snapshot and
returns when each has acknowledged (concurrency/INVARIANTS.md,
"Cross-call"), a `prim` to the program and the `ack` steps of every
CPU to the TLB machine; `kva_bad_run` panics on a batch longer than
the record.

Two proofs. First, in the style of frame.lean, over the program with
the lock's specification inlined: a page is mapped by the CPU that
holds its frame and by no other, the bad paths are dead, and at most
one batch is in flight (`Inv`, `inv_step`). Second, the link to the
TLB machine, which is what the module is for: `Abs` reads a program
state and any TLB contents as a state of vm/tlb.lean (the kernel root,
the kernel virtual area's table, the frames as pages), and every
instruction of the program is a stutter or a run of the machine's
steps (`sim`): the entry store is `map`, each clear of the batch is
`unmap` (the first opens the operation, the rest grow it), the set's
load is `snapshot`, the cross-call is every CPU's `ack`, the record's
clear is `done`. tlb.lean's invariant therefore holds of every state
the kernel and the hardware together can reach (`CReach`,
`creach_inv`; `CReachC`, `creachC_inv` for the program with the real
lock, which is the one the C has), the program is never asked for a
step the machine forbids (`creachC_sim`), and `unmap_clean_c` reads
off `free_uncached` and `free_unreferenced`: every frame of the chain
`kva_unmap_run` returns is in no CPU's TLB and in no table.

The test program: each CPU owns a run of `K` pages of the area and
their frames, page and frame `cpu * K + 1 + j` for `j < K`, and at
random maps the run page by page or unmaps it as one batch; `held` is
the ghost flag that the run is unmapped. Pages are disjoint between
CPUs because a page of the area has one owner (vm/INVARIANTS.md,
"Kernel virtual area"); what the CPUs share is the lock, the in-flight
record and the chain links, each link written by its frame's owner.

Assumptions. The frame is unmapped at most at the one page the owner
mapped it at. Memory ordering: the entries, the record and the links
are plain stores under the lock (the DRF theorem is owed, PLAN.md
"Memory model"); the one ordering the protocol itself needs, the
clears before the set's load, is the fence, which the proofs see and
model/TSO.lean would supply. The TLB machine is sequentially
consistent. The C compiler. No wrap.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Kva
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical

variable {n : Nat} {s : Sys n}

/-- No frame: the null pointer. -/
def fNONE : Expr := .sym "FRAME_NONE" 0
/-- The area's lock, lock 1 of the model. -/
def lockSym : Expr := .sym "&kva_lock" 1
/-- The record's capacity: the longest batch. -/
def runMax : Expr := .sym "KVA_RUN_MAX" 16

def pteOf (e : Expr) : Ref := Ref.at "pte" e
def opAt (i : Expr) : Ref := Ref.at "opframe" i
def opnRef : Ref := Ref.scalar "opn"
def nextOf (f : Expr) : Ref := Ref.at "next" f
def kcpusRef : Ref := Ref.scalar "kcpus"

def acquireCall (acq : Stmt) : Stmt := .call "adaptive_acquire(l)" acq
def releaseCall (rel : Stmt) : Stmt := .call "adaptive_release(l)" rel

/-- `kva_map(va, f)`: the entry of an unmapped page comes to name `f`.
No flush: a CPU holds no pair for an entry that was empty
(vm/INVARIANTS.md; tlb.lean `map`). -/
def map (acq rel : Stmt) : Stmt :=
  .seq (.assign "l" lockSym)
  (.seq (acquireCall acq)
  (.seq (.call "e = mmu_kpte(va)" (.assign "e" (.var "va")))
  (.seq (.load "x" (pteOf (.var "e")))
  (.seq (.ite (.ne (.var "x") (.lit 0))
          (.prim "kva_bad_map")
          (.seq (.call "word = kva_word(f)" (.assign "word" (.var "f")))
                (.store (pteOf (.var "e")) (.var "word"))))
        (releaseCall rel)))))

/-- One page of the batch: record the frame, grow the record, clear
the entry, link the frame on the chain. -/
def unmapOne : Stmt :=
  .seq (.call "f = kva_frame(x)" (.assign "f" (.var "x")))
  (.seq (.store (opAt (.var "i")) (.var "f"))
  (.seq (.store opnRef (.add (.var "i") (.lit 1)))
  (.seq (.store (pteOf (.var "e")) (.lit 0))
  (.seq (.store (nextOf (.var "f")) (.var "head"))
        (.assign "head" (.var "f"))))))

/-- The batch's loop body: the entry of page `va + i`, which must be
mapped. -/
def unmapBody : Stmt :=
  .seq (.call "e = mmu_kpte(va + (i << PAGE_SHIFT))" (.assign "e" (.add (.var "va") (.var "i"))))
  (.seq (.load "x" (pteOf (.var "e")))
  (.seq (.ite (.eq (.var "x") (.lit 0)) (.prim "kva_bad_unmap") unmapOne)
        (.assign "i" (.add (.var "i") (.lit 1)))))

/-- `head = kva_unmap_run(va, n)`: the protocol over a batch. Clear the
`n` entries one by one, each recorded as detached first, then fence,
read the kernel set, flush the run on every member by one cross-call,
and mark the record empty; return the chain of frames. -/
def unmapRun (acq rel : Stmt) : Stmt :=
  .seq (.ite (.lt runMax (.var "n")) (.prim "kva_bad_run") .skip)
  (.seq (.assign "l" lockSym)
  (.seq (acquireCall acq)
  (.seq (.assign "head" fNONE)
  (.seq (.assign "i" (.lit 0))
  (.seq (.«while» (.lt (.var "i") (.var "n")) unmapBody)
  (.seq (.call "tlb_unmap_fence()" .fence)
  (.seq (.load "members" kcpusRef)
  (.seq (.prim "kva_flush_run")
  (.seq (.store opnRef (.lit 0))
        (releaseCall rel))))))))))

/-- Pages per CPU in the test program. -/
def K : Nat := 4

/-- What every CPU in the proof runs, forever: its run starts at page
`cpu * K + 1` and its frames are its pages; it maps the run page by
page, or unmaps it as a batch. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.seq (.ghost (.assign "held" (.lit 1)))
  (.seq (.assign "run" (.add (.mul .cpu (.lit K)) (.lit 1)))
  (.«while» .tt
    (.seq (.choose "op" (.lit 2))
    (.ite (.eq (.var "op") (.lit 0))
      (.ite (.ne (.var "held") (.lit 0))
        (.seq (.assign "i" (.lit 0))
        (.seq (.«while» (.lt (.var "i") (.lit K))
                (.seq (.assign "va" (.add (.var "run") (.var "i")))
                (.seq (.assign "f" (.var "va"))
                (.seq (.call "kva_map(va, f)" (map acq rel))
                      (.assign "i" (.add (.var "i") (.lit 1)))))))
              (.ghost (.assign "held" (.lit 0)))))
        .skip)
      (.ite (.eq (.var "held") (.lit 0))
        (.seq (.assign "va" (.var "run"))
        (.seq (.assign "n" (.lit K))
        (.seq (.call "head = kva_unmap_run(va, n)" (unmapRun acq rel))
              (.ghost (.assign "held" (.lit 1))))))
        .skip))))))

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
      .br .tt 73,   -- 4
      .choose "op" (.lit 2),   -- 5
      .br (.eq (.var "op") (.lit 0)) 34,   -- 6
      .br (.ne (.var "held") (.lit 0)) 33,   -- 7
      .assign "i" (.lit 0),   -- 8
      .br (.lt (.var "i") (.lit 4)) 31,   -- 9
      .assign "va" (.add (.var "run") (.var "i")),   -- 10
      .assign "f" (.var "va"),   -- 11
      .assign "l" (.sym "&kva_lock" 1),   -- 12
      .assign "me" .cpu,   -- 13
      .load "self" (Ref.at "current" (.var "me")),   -- 14
      .br .tt 21,   -- 15
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 16
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 20,   -- 17
      .jmp 21,   -- 18
      .jmp 20,   -- 19
      .jmp 15,   -- 20
      .assign "e" (.var "va"),   -- 21
      .load "x" (Ref.at "pte" (.var "e")),   -- 22
      .br (.ne (.var "x") (.lit 0)) 26,   -- 23
      .prim "kva_bad_map",   -- 24
      .jmp 28,   -- 25
      .assign "word" (.var "f"),   -- 26
      .store (Ref.at "pte" (.var "e")) (.var "word"),   -- 27
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 28
      .assign "i" (.add (.var "i") (.lit 1)),   -- 29
      .jmp 9,   -- 30
      .assign "held" (.lit 0),   -- 31
      .jmp 33,   -- 32
      .jmp 72,   -- 33
      .br (.eq (.var "held") (.lit 0)) 72,   -- 34
      .assign "va" (.var "run"),   -- 35
      .assign "n" (.lit 4),   -- 36
      .br (.lt (.sym "KVA_RUN_MAX" 16) (.var "n")) 40,   -- 37
      .prim "kva_bad_run",   -- 38
      .jmp 40,   -- 39
      .assign "l" (.sym "&kva_lock" 1),   -- 40
      .assign "me" .cpu,   -- 41
      .load "self" (Ref.at "current" (.var "me")),   -- 42
      .br .tt 49,   -- 43
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 44
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 48,   -- 45
      .jmp 49,   -- 46
      .jmp 48,   -- 47
      .jmp 43,   -- 48
      .assign "head" (.sym "FRAME_NONE" 0),   -- 49
      .assign "i" (.lit 0),   -- 50
      .br (.lt (.var "i") (.var "n")) 65,   -- 51
      .assign "e" (.add (.var "va") (.var "i")),   -- 52
      .load "x" (Ref.at "pte" (.var "e")),   -- 53
      .br (.eq (.var "x") (.lit 0)) 57,   -- 54
      .prim "kva_bad_unmap",   -- 55
      .jmp 63,   -- 56
      .assign "f" (.var "x"),   -- 57
      .store (Ref.at "opframe" (.var "i")) (.var "f"),   -- 58
      .store (Ref.scalar "opn") (.add (.var "i") (.lit 1)),   -- 59
      .store (Ref.at "pte" (.var "e")) (.lit 0),   -- 60
      .store (Ref.at "next" (.var "f")) (.var "head"),   -- 61
      .assign "head" (.var "f"),   -- 62
      .assign "i" (.add (.var "i") (.lit 1)),   -- 63
      .jmp 51,   -- 64
      .fence,   -- 65
      .load "members" (Ref.scalar "kcpus"),   -- 66
      .prim "kva_flush_run",   -- 67
      .store (Ref.scalar "opn") (.lit 0),   -- 68
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 69
      .assign "held" (.lit 1),   -- 70
      .jmp 72,   -- 71
      .jmp 4   -- 72
    ] := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread owns the area's lock: from a successful CAS to
the release, in the map path and in the batch path. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 17 ∧ c.l "old" = 0) ∨ c.pc = 18 ∨ (21 ≤ c.pc ∧ c.pc ≤ 28) ∨
  (c.pc = 45 ∧ c.l "old" = 0) ∨ c.pc = 46 ∨ (49 ≤ c.pc ∧ c.pc ≤ 69)

/-- A batch may be in flight on this CPU: the record may be nonempty.
From the loop's head to the record's clear. tlb.lean: `ops .kern` may
be `some`. -/
def inOp (c : Cpu) : Prop := 51 ≤ c.pc ∧ c.pc ≤ 68

/-! ## Pages of a CPU

CPU `id` owns pages `pg id j` for `j < K`, and its frames are its
pages. The invariant speaks of them through these predicates on the
`pte`, `opframe` and `next` words, so that a step that writes other
words leaves each clause's statement textually the same. -/

def pg (id j : Nat) : Nat := id * 4 + 1 + j

/-- Pages below `m` of the run are mapped at themselves. (The page
predicates are structures, not definitions, so that `intro` and `simp`
leave a clause's statement textually the same across a step that
writes other words.) -/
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
/-- The record's slots below `m` name the run's frames in order. -/
structure recBelow (opframe : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, j < m → opframe j = pg id j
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
  ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _ |> fun h => fun h' => h (Nat.lt_of_lt_of_le h' hm))⟩
theorem mappedFrom_four {p : Nat → Nat} {id m : Nat} (hm : 4 ≤ m) : mappedFrom p id m :=
  ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' hm))⟩
/-- The whole run mapped, said from below and from above. -/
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

theorem recBelow_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, p' j = p j) {m : Nat} :
    recBelow p' id m ↔ recBelow p id m := by
  constructor
  · intro hh; exact ⟨fun j hj => by rw [← h j]; exact hh.h j hj⟩
  · intro hh; exact ⟨fun j hj => by rw [h j]; exact hh.h j hj⟩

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
  pcMax : c.pc ≤ 73
  dead : c.pc ≠ 19 ∧ c.pc ≠ 24 ∧ c.pc ≠ 25 ∧ c.pc ≠ 38 ∧ c.pc ≠ 39 ∧ c.pc ≠ 47 ∧ c.pc ≠ 55 ∧ c.pc ≠ 56
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me : ((14 ≤ c.pc ∧ c.pc ≤ 30) ∨ (42 ≤ c.pc ∧ c.pc ≤ 71)) → c.l "me" = c.id
  self : ((15 ≤ c.pc ∧ c.pc ≤ 30) ∨ (43 ≤ c.pc ∧ c.pc ≤ 71)) → c.l "self" = c.id + 1
  lOne : ((13 ≤ c.pc ∧ c.pc ≤ 30) ∨ (41 ≤ c.pc ∧ c.pc ≤ 71)) → c.l "l" = 1
  holds : holdsL c → g "owner" 1 = c.id + 1
  run : 4 ≤ c.pc → c.l "run" = c.id * 4 + 1
  heldInit : c.pc ≤ 2 → c.l "held" = 0
  held3 : c.pc = 3 → c.l "held" = 1
  heldVal : c.l "held" = 0 ∨ c.l "held" = 1
  pteUnborn : c.pc ≤ 3 → clearedFrom (g "pte") c.id 0
  /-- The run is mapped or unmapped as `held` says, outside the two
  bodies and the ghost updates after them. -/
  ownM : 4 ≤ c.pc → ¬ (9 ≤ c.pc ∧ c.pc ≤ 31) → ¬ (51 ≤ c.pc ∧ c.pc ≤ 70) → c.l "held" = 0 →
    mappedFrom (g "pte") c.id 0
  ownC : 4 ≤ c.pc → ¬ (9 ≤ c.pc ∧ c.pc ≤ 31) → ¬ (51 ≤ c.pc ∧ c.pc ≤ 70) → c.l "held" ≠ 0 →
    clearedFrom (g "pte") c.id 0
  -- the map loop
  mapHeld : (8 ≤ c.pc ∧ c.pc ≤ 31) → c.l "held" = 1
  mapI : (10 ≤ c.pc ∧ c.pc ≤ 29) → c.l "i" < 4
  mapI4 : (c.pc = 9 ∨ c.pc = 30 ∨ c.pc = 31) → c.l "i" ≤ 4
  mapI31 : c.pc = 31 → c.l "i" = 4
  mapLo : ((9 ≤ c.pc ∧ c.pc ≤ 27) ∨ (30 ≤ c.pc ∧ c.pc ≤ 31)) → mappedBelow (g "pte") c.id (c.l "i")
  mapHi : ((9 ≤ c.pc ∧ c.pc ≤ 27) ∨ (30 ≤ c.pc ∧ c.pc ≤ 31)) → clearedFrom (g "pte") c.id (c.l "i")
  mapLo' : (28 ≤ c.pc ∧ c.pc ≤ 29) → mappedBelow (g "pte") c.id (c.l "i" + 1)
  mapHi' : (28 ≤ c.pc ∧ c.pc ≤ 29) → clearedFrom (g "pte") c.id (c.l "i" + 1)
  mapVa : (11 ≤ c.pc ∧ c.pc ≤ 29) → c.l "va" = pg c.id (c.l "i")
  mapF : (12 ≤ c.pc ∧ c.pc ≤ 28) → c.l "f" = pg c.id (c.l "i")
  mapE : (22 ≤ c.pc ∧ c.pc ≤ 28) → c.l "e" = pg c.id (c.l "i")
  mapX : (23 ≤ c.pc ∧ c.pc ≤ 26) → c.l "x" = 0
  mapW : c.pc = 27 → c.l "word" = pg c.id (c.l "i")
  -- the batch
  unHeld0 : (35 ≤ c.pc ∧ c.pc ≤ 70) → c.l "held" = 0
  unVa : (36 ≤ c.pc ∧ c.pc ≤ 70) → c.l "va" = c.id * 4 + 1
  unN : (37 ≤ c.pc ∧ c.pc ≤ 70) → c.l "n" = 4
  unI : (52 ≤ c.pc ∧ c.pc ≤ 63) → c.l "i" < 4
  unI4 : (c.pc = 51 ∨ c.pc = 64) → c.l "i" ≤ 4
  unIEnd : (65 ≤ c.pc ∧ c.pc ≤ 70) → c.l "i" = 4
  /-- Pages below the cleared count are empty, those from it on are
  still mapped: the count is `i`, or `i + 1` just after a clear. -/
  unLo : ((51 ≤ c.pc ∧ c.pc ≤ 60) ∨ (64 ≤ c.pc ∧ c.pc ≤ 69)) → clearedBelow (g "pte") c.id (c.l "i")
  unHi : ((51 ≤ c.pc ∧ c.pc ≤ 60) ∨ (64 ≤ c.pc ∧ c.pc ≤ 69)) → mappedFrom (g "pte") c.id (c.l "i")
  unLo' : (61 ≤ c.pc ∧ c.pc ≤ 63) → clearedBelow (g "pte") c.id (c.l "i" + 1)
  unHi' : (61 ≤ c.pc ∧ c.pc ≤ 63) → mappedFrom (g "pte") c.id (c.l "i" + 1)
  unAll : c.pc = 70 → clearedFrom (g "pte") c.id 0
  /-- The record's slots: the frames recorded so far, which is the
  cleared count, or one more between the slot's store and the clear. -/
  unRec : ((51 ≤ c.pc ∧ c.pc ≤ 58) ∨ (64 ≤ c.pc ∧ c.pc ≤ 69)) → recBelow (g "opframe") c.id (c.l "i")
  unRec' : (59 ≤ c.pc ∧ c.pc ≤ 63) → recBelow (g "opframe") c.id (c.l "i" + 1)
  unOpn : ((51 ≤ c.pc ∧ c.pc ≤ 59) ∨ (64 ≤ c.pc ∧ c.pc ≤ 68)) → g "opn" 0 = c.l "i"
  unOpn' : (60 ≤ c.pc ∧ c.pc ≤ 63) → g "opn" 0 = c.l "i" + 1
  unOpn0 : (c.pc = 49 ∨ c.pc = 50 ∨ c.pc = 69) → g "opn" 0 = 0
  /-- The chain: the links of the frames linked so far, and the head. -/
  unChain : ((51 ≤ c.pc ∧ c.pc ≤ 61) ∨ (64 ≤ c.pc ∧ c.pc ≤ 70)) → chainBelow (g "next") c.id (c.l "i")
  unChain' : (62 ≤ c.pc ∧ c.pc ≤ 63) → chainBelow (g "next") c.id (c.l "i" + 1)
  unHead0 : c.pc = 50 → c.l "head" = 0
  unHead : ((51 ≤ c.pc ∧ c.pc ≤ 62) ∨ (64 ≤ c.pc ∧ c.pc ≤ 70)) → c.l "head" = prevOf c.id (c.l "i")
  unHead' : c.pc = 63 → c.l "head" = pg c.id (c.l "i")
  unE : (53 ≤ c.pc ∧ c.pc ≤ 60) → c.l "e" = pg c.id (c.l "i")
  unX : (54 ≤ c.pc ∧ c.pc ≤ 57) → c.l "x" = pg c.id (c.l "i")
  unF : (58 ≤ c.pc ∧ c.pc ≤ 62) → c.l "f" = pg c.id (c.l "i")

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  /-- An entry that names a frame is a page of some CPU's run. -/
  pteCpu : ∀ v, s.g "pte" v ≠ 0 → ∃ c : Fin n, ∃ j, j < 4 ∧ v = pg c.val j
  /-- No batch in flight: the record is empty. -/
  opNone : (∀ c, ¬ inOp (s.cpu c)) → s.g "opn" 0 = 0

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor <;> simp [init, holdsL, inOp] <;> exact ⟨fun _ _ _ => rfl⟩
  pteCpu := fun v hv => absurd rfl hv
  opNone := fun _ => rfl

theorem Inv.id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

theorem Inv.thread_eq (h : Inv s) {c c' : Fin n} (e : (s.cpu c).id + 1 = (s.cpu c').id + 1) : c = c' := by
  rw [h.ids, h.ids] at e; exact Fin.ext (by omega)

/-- Two holders of the lock are one CPU. -/
theorem Inv.mutex (h : Inv s) (c c' : Fin n) (hc : holdsL (s.cpu c)) (hc' : holdsL (s.cpu c')) : c = c' := by
  have h1 := (h.cpu c).holds hc
  have h2 := (h.cpu c').holds hc'
  exact h.thread_eq (h1.symm.trans h2)

theorem Inv.not_holding (h : Inv s) {k c : Fin n} (hck : c ≠ k) (hk : holdsL (s.cpu k)) : ¬ holdsL (s.cpu c) :=
  fun hc => hck (h.mutex c k hc hk)

/-- A batch in flight is inside the lock's section. -/
theorem inOp_holds {c : Cpu} (h : inOp c) : holdsL c := by unfold inOp holdsL at *; omega

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

/-- Another CPU's pages are not this CPU's. -/
theorem pg_ne_of_id {id id' j j' : Nat} (hne : id ≠ id') (hj : j < 4) (hj' : j' < 4) : pg id j ≠ pg id' j' :=
  fun e => hne (pg_inj hj hj' e).1

/-- CpuOK survives a change of globals that leaves this CPU's `current`
word, the lock word while it holds, its own pages' entries and links,
and the record while its batch may be in flight alone. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsL c → g' "owner" 1 = g "owner" 1)
    (hpte : ∀ j, j < 4 → g' "pte" (pg c.id j) = g "pte" (pg c.id j))
    (hnext : ∀ j, j < 4 → g' "next" (pg c.id j) = g "next" (pg c.id j))
    (hopf : (49 ≤ c.pc ∧ c.pc ≤ 69) → ∀ j, g' "opframe" j = g "opframe" j)
    (hopn : (49 ≤ c.pc ∧ c.pc ≤ 69) → g' "opn" 0 = g "opn" 0) : CpuOK g' c where
  pcMax := h.pcMax
  dead := h.dead
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lOne := h.lOne
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  run := h.run
  heldInit := h.heldInit
  held3 := h.held3
  heldVal := h.heldVal
  pteUnborn := fun hp => (clearedFrom_congr hpte).2 (h.pteUnborn hp)
  ownM := fun h1 h2 h3 h0 => (mappedFrom_congr hpte).2 (h.ownM h1 h2 h3 h0)
  ownC := fun h1 h2 h3 h0 => (clearedFrom_congr hpte).2 (h.ownC h1 h2 h3 h0)
  mapHeld := h.mapHeld
  mapI := h.mapI
  mapI4 := h.mapI4
  mapI31 := h.mapI31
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
  unRec := fun hp => (recBelow_congr (hopf (by omega))).2 (h.unRec hp)
  unRec' := fun hp => (recBelow_congr (hopf (by omega))).2 (h.unRec' hp)
  unOpn := fun hp => by rw [hopn (by omega)]; exact h.unOpn hp
  unOpn' := fun hp => by rw [hopn (by omega)]; exact h.unOpn' hp
  unOpn0 := fun hp => by rw [hopn (by omega)]; exact h.unOpn0 hp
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
  w = "current" ∨ w = "owner" ∨ w = "pte" ∨ w = "opframe" ∨ w = "opn" ∨ w = "next"

/-- A step that changes none of the relevant words but this CPU's
`current` and, for no other holder, the lock word. -/
theorem Inv.local (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, relevant w → ¬ (w = "current" ∧ i = (s.cpu k).id) → w ≠ "owner" → g' w i = s.g w i)
    (hown : ∀ c, c ≠ k → holdsL (s.cpu c) → g' "owner" 1 = s.g "owner" 1)
    (hok : CpuOK g' c')
    (hop : inOp (s.cpu k) → inOp c') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨ids_upd' h k c' hid, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
  · by_cases hck : c = k
    · subst hck; simpa [upd_same] using hok
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      exact (h.cpu c).frame (hg _ _ (by simp [relevant]) (fun e => hne e.2) (by simp)) (hown c hck)
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
  · exact h.pteCpu v (by rw [← hg "pte" v (by simp [relevant]) (by simp) (by simp)]; exact hv)
  · show g' "opn" 0 = 0
    rw [hg "opn" 0 (by simp [relevant]) (by simp) (by simp)]
    refine h.opNone fun c => ?_
    by_cases hck : c = k
    · subst hck; have := hno c; simp only [upd_same] at this; exact fun hc => this (hop hc)
    · have := hno c; simp only [upd_ne _ _ _ _ hck] at this; exact this

/-! ## Closers -/

set_option hygiene false in
/-- `k`'s CpuOK at a plain pc: the ranges by arithmetic, the page
predicates from its old clauses, the rest from the instruction. -/
macro "kv_ok " hp:ident : tactic =>
  `(tactic| (have ⟨kpcMax, kdead, kcur, kme, kself, klOne, kholds, krun, kheldInit, kheld3, kheldVal, kpteUnborn, kownM, kownC,
                   kmapHeld, kmapI, kmapI4, kmapI31, kmapLo, kmapHi, kmapLo', kmapHi', kmapVa, kmapF, kmapE, kmapX, kmapW,
                   kunHeld0, kunVa, kunN, kunI, kunI4, kunIEnd, kunLo, kunHi, kunLo', kunHi', kunAll, kunRec, kunRec',
                   kunOpn, kunOpn', kunOpn0, kunChain, kunChain', kunHead0, kunHead, kunHead', kunE, kunX, kunF⟩ := hk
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
word; `k`'s CpuOK by `kv_ok`. -/
macro "kv_close " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?hg ?hown ?hok ?hop
             case hg => intro w i hw _ _; first | rfl | (rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
             case hown => intro c _ _; first | rfl | simp [Store.set_def]
             case hop => simp [inOp, $hp:ident, upd_apply] <;> omega
             case hok => kv_ok $hp))

set_option hygiene false in
macro "kv_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
             kv_close $hp))

set_option hygiene false in
macro "kv_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl]
             kv_close $hp))

/-! ## The special steps -/

/-- pc 0: this CPU's `current` word. -/
theorem Inv.cur0 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  refine Inv.local k _ _ h rfl ?_ (fun _ _ _ => by simp [Store.set_def]) ?_ (by simp [inOp, hp])
  · intro w i hw hne _
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Store.set_def, true_and]
      by_cases e : i = (s.cpu k).id
      · exact absurd ⟨rfl, e⟩ hne
      · simp [e]
    all_goals simp [Store.set_def]
  · kv_ok hp

/-- The CAS on the lock word, at pc 16 and pc 44: if the lock was free
this CPU is the holder, and nobody else was holding it. -/
theorem Inv.cas (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 16 ∨ (s.cpu k).pc = 44) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl1 := hk.lOne (by omega)
  have hself := hk.self (by omega)
  have hnone : ∀ c, c ≠ k → holdsL (s.cpu c) → s.g "owner" 1 ≠ 0 := fun c _ hc => by
    have := (h.cpu c).holds hc; omega
  rcases hp with hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
    simp only [hl1]
    by_cases e : s.g "owner" 1 = 0
    · simp only [e, ite_true]
      refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
        (fun c hck hc => absurd e (hnone c hck hc)) ?_ (by simp [inOp, hp])
      kv_ok hp
    · simp only [e, ite_false]
      refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [inOp, hp])
      kv_ok hp

/-- The release, at pc 28 and pc 69: nobody else holds the lock. After
the batch's release the whole run is empty. -/
theorem Inv.release (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 69) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl1 := hk.lOne (by omega)
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  rcases hp with hp | hp
  · step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
    simp only [hl1]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
      (fun c hck hc => absurd hc (h.not_holding hck hhold)) ?_ (by simp [inOp, hp])
    kv_ok hp
  · have hall : clearedFrom (s.g "pte") (s.cpu k).id 0 :=
      clearedFrom_of_below (by have := hk.unIEnd (by omega); omega) (hk.unLo (by omega))
    step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
    simp only [hl1]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
      (fun c hck hc => absurd hc (h.not_holding hck hhold)) ?_ (by simp [inOp, hp])
    kv_ok hp

/-- While `k` holds the lock outside a batch, the record is empty. -/
theorem Inv.op_zero_holding (h : Inv s) (k : Fin n) (hk : holdsL (s.cpu k)) (hnk : ¬ inOp (s.cpu k)) :
    s.g "opn" 0 = 0 := by
  refine h.opNone fun c hc => ?_
  have := h.mutex c k (inOp_holds hc) hk
  subst this; exact hnk hc

/-- pc 46: into the batch's section; the record is empty, since this
CPU holds the lock and no batch is in flight. -/
theorem Inv.enter (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 46) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hop0 : s.g "opn" 0 = 0 := h.op_zero_holding k hhold (by unfold inOp; omega)
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  kv_close hp

/-- pc 31: the map loop is done, the whole run is mapped; `held` says so. -/
theorem Inv.mapDone (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 31) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hall : mappedFrom (s.g "pte") (s.cpu k).id 0 :=
    mappedFrom_of_below (by have := hk.mapI31 hp; omega) (hk.mapLo (by omega))
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  kv_close hp

/-- pc 14 and pc 42: `self` is this CPU's thread, read through `me`. -/
theorem Inv.loadSelf (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 14 ∨ (s.cpu k).pc = 42) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hme := hk.me (by omega)
  rcases hp with hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
    simp only [hme]
    kv_close hp

/-- pc 22: the entry of page `i` of the run is read through `e`; it is
empty, as the pages from `i` on are. -/
theorem Inv.loadXMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 22) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.mapE (by omega)
  have hi := hk.mapI (by omega)
  have hx : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = 0 := (hk.mapHi (by omega)).h _ (Nat.le_refl _) hi
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he, hx]
  kv_close hp

/-- pc 53: the entry of page `i` of the run is read through `e`; it
names the page, as the pages from `i` on do. -/
theorem Inv.loadXUn (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 53) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.unE (by omega)
  have hi := hk.unI (by omega)
  have hx : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unHi (by omega)).h _ (Nat.le_refl _) hi
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he, hx]
  kv_close hp

/-- The lock word and `current` after `k` writes its own page's entry:
no other CPU's pages change. -/
theorem other_pte {g : Store} {id a w : Nat} (c : Fin n) (hid : (s.cpu c).id ≠ id) (ha : a = pg id ((s.cpu k).l "i"))
    (hi : (s.cpu k).l "i" < 4) :
    ∀ j, j < 4 → (g.set "pte" a w) "pte" (pg (s.cpu c).id j) = g "pte" (pg (s.cpu c).id j) := by
  intro j hj
  simp only [Store.set_def, true_and]
  have : pg (s.cpu c).id j ≠ a := by rw [ha]; exact pg_ne_of_id hid hj hi
  simp [this]

/-- pc 27: the entry of page `i` of the run comes to name its frame. -/
theorem Inv.storeMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 27) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.mapE (by omega)
  have hw := hk.mapW hp
  have hi := hk.mapI (by omega)
  have hlo := hk.mapLo (by omega)
  have hhi := hk.mapHi (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he, hw]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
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
      kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (other_pte c hne rfl hi) (fun _ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def])
  · simp only [Store.set_def] at hv
    by_cases e : v = pg (s.cpu k).id ((s.cpu k).l "i")
    · exact ⟨k, (s.cpu k).l "i", hi, by rw [e, hidk]⟩
    · simp [e] at hv; exact h.pteCpu v hv
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    refine h.opNone fun c => ?_
    by_cases hck : c = k
    · subst hck; simp [inOp, hp]
    · have := hno c; simp only [upd_ne _ _ _ _ hck] at this; exact this

/-- pc 60: the clear of page `i` of the run. -/
theorem Inv.storeClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 60) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.unE (by omega)
  have hi := hk.unI (by omega)
  have hlo := hk.unLo (by omega)
  have hhi := hk.unHi (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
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
      kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (other_pte c hne rfl hi) (fun _ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def])
  · simp only [Store.set_def] at hv
    by_cases e : v = pg (s.cpu k).id ((s.cpu k).l "i")
    · simp [e] at hv
    · simp [e] at hv; exact h.pteCpu v hv
  · exfalso; have := hno k; simp [inOp, hp] at this

/-- pc 58: slot `i` of the record comes to name frame `i` of the run.
No other batch is in flight: this CPU holds the lock. -/
theorem Inv.opSet (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 58) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hf := hk.unF (by omega)
  have hi := hk.unI (by omega)
  have hrec := hk.unRec (by omega)
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  simp only [hf]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hrec' : recBelow ((s.g.set "opframe" ((s.cpu c).l "i") (pg (s.cpu c).id ((s.cpu c).l "i"))) "opframe")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj => ?_⟩
        simp only [Store.set_def, true_and]
        by_cases hj' : j = (s.cpu c).l "i"
        · subst hj'; simp
        · simp only [hj', ite_false]; exact hrec.h j (by omega)
      kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
        (fun hc => absurd (by unfold holdsL; omega) (h.not_holding hck hhold)) (fun _ => by simp [Store.set_def])
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · exfalso; have := hno k; simp [inOp, hp] at this

/-- pc 59: the record grows by the slot; the frame is still mapped. -/
theorem Inv.opGrow (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 59) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
        (fun _ _ => by simp [Store.set_def]) (fun hc => absurd (by unfold holdsL; omega) (h.not_holding hck hhold))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · exfalso; have := hno k; simp [inOp, hp] at this

/-- pc 61: frame `i` of the run is linked behind the chain's head. -/
theorem Inv.link (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 61) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hf := hk.unF (by omega)
  have hi := hk.unI (by omega)
  have hhead := hk.unHead (by omega)
  have hchain := hk.unChain (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  simp only [hf, hhead]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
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
      kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      refine (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ _ => by simp [Store.set_def]) ?_ (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      intro j hj
      simp only [Store.set_def, true_and]
      have : pg (s.cpu c).id j ≠ pg (s.cpu k).id ((s.cpu k).l "i") := pg_ne_of_id hne hj hi
      simp [this]
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · exfalso; have := hno k; simp [inOp, hp] at this

/-- pc 68: the record is empty again; this was the one batch in flight. -/
theorem Inv.opClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 68) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun _ => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
        (fun _ _ => by simp [Store.set_def]) (fun hc => absurd (by unfold holdsL; omega) (h.not_holding hck hhold))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · simp [Store.set_def]

/-! ## The step theorem -/

set_option maxHeartbeats 2000000 in
theorem inv_step_a (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : (s.cpu k).pc < 20) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 0 .. 20 with hp
  · omega
  · exact Inv.cur0 k v h hp   -- pc 0
  · kv_local hp   -- pc 1
  · kv_local hp   -- pc 2
  · kv_local hp   -- pc 3
  · kv_local hp   -- pc 4
  · kv_local hp   -- pc 5
  · by_cases hc : (s.cpu k).l "op" = 0   -- pc 6
    · kv_branch hp hc
    · kv_branch hp hc
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 7
    · kv_branch hp hc
    · kv_branch hp hc
  · kv_local hp   -- pc 8
  · by_cases hc : (s.cpu k).l "i" < 4   -- pc 9
    · kv_branch hp hc
    · kv_branch hp hc
  · kv_local hp   -- pc 10
  · kv_local hp   -- pc 11
  · kv_local hp   -- pc 12
  · kv_local hp   -- pc 13
  · exact Inv.loadSelf k v h (Or.inl hp)   -- pc 14
  · kv_local hp   -- pc 15
  · exact Inv.cas k v h (Or.inl hp)   -- pc 16
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 17
    · kv_branch hp hc
    · kv_branch hp hc
  · kv_local hp   -- pc 18
  · exact absurd hp hk.dead.1   -- pc 19
  · omega

set_option maxHeartbeats 2000000 in
theorem inv_step_b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 20 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 40) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 20 .. 40 with hp
  · omega
  · kv_local hp   -- pc 20
  · kv_local hp   -- pc 21
  · exact Inv.loadXMap k v h hp   -- pc 22
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 23
    · kv_branch hp hc
    · kv_branch hp hc
  · exact absurd hp hk.dead.2.1   -- pc 24
  · exact absurd hp hk.dead.2.2.1   -- pc 25
  · kv_local hp   -- pc 26
  · exact Inv.storeMap k v h hp   -- pc 27
  · exact Inv.release k v h (Or.inl hp)   -- pc 28
  · kv_local hp   -- pc 29
  · kv_local hp   -- pc 30
  · exact Inv.mapDone k v h hp   -- pc 31
  · kv_local hp   -- pc 32
  · kv_local hp   -- pc 33
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 34
    · kv_branch hp hc
    · kv_branch hp hc
  · kv_local hp   -- pc 35
  · kv_local hp   -- pc 36
  · by_cases hc : 16 < (s.cpu k).l "n"   -- pc 37
    · kv_branch hp hc
    · kv_branch hp hc
  · exact absurd hp hk.dead.2.2.2.1   -- pc 38
  · exact absurd hp hk.dead.2.2.2.2.1   -- pc 39
  · omega

set_option maxHeartbeats 2000000 in
theorem inv_step_c (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 40 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 58) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 40 .. 58 with hp
  · omega
  · kv_local hp   -- pc 40
  · kv_local hp   -- pc 41
  · exact Inv.loadSelf k v h (Or.inr hp)   -- pc 42
  · kv_local hp   -- pc 43
  · exact Inv.cas k v h (Or.inr hp)   -- pc 44
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 45
    · kv_branch hp hc
    · kv_branch hp hc
  · exact Inv.enter k v h hp   -- pc 46
  · exact absurd hp hk.dead.2.2.2.2.2.1   -- pc 47
  · kv_local hp   -- pc 48
  · kv_local hp   -- pc 49
  · kv_local hp   -- pc 50
  · by_cases hc : (s.cpu k).l "i" < (s.cpu k).l "n"   -- pc 51
    · kv_branch hp hc
    · kv_branch hp hc
  · kv_local hp   -- pc 52
  · exact Inv.loadXUn k v h hp   -- pc 53
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 54
    · kv_branch hp hc
    · kv_branch hp hc
  · exact absurd hp hk.dead.2.2.2.2.2.2.1   -- pc 55
  · exact absurd hp hk.dead.2.2.2.2.2.2.2   -- pc 56
  · kv_local hp   -- pc 57
  · omega

set_option maxHeartbeats 2000000 in
theorem inv_step_d (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 58 ≤ (s.cpu k).pc) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  by_cases h73 : 73 ≤ (s.cpu k).pc
  · step_halted progA progA_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 58 .. 73 with hp
  · omega
  · exact Inv.opSet k v h hp   -- pc 58
  · exact Inv.opGrow k v h hp   -- pc 59
  · exact Inv.storeClear k v h hp   -- pc 60
  · exact Inv.link k v h hp   -- pc 61
  · kv_local hp   -- pc 62
  · kv_local hp   -- pc 63
  · kv_local hp   -- pc 64
  · kv_local hp   -- pc 65
  · kv_local hp   -- pc 66
  · kv_local hp   -- pc 67
  · exact Inv.opClear k v h hp   -- pc 68
  · exact Inv.release k v h (Or.inr hp)   -- pc 69
  · kv_local hp   -- pc 70
  · kv_local hp   -- pc 71
  · kv_local hp   -- pc 72
  · omega

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases h1 : (s.cpu k).pc < 20
  · exact inv_step_a s k v h h1
  by_cases h2 : (s.cpu k).pc < 40
  · exact inv_step_b s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 58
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
  by_cases h3 : (s.cpu c).pc ≤ 3
  · exact Or.inl ((hc.pteUnborn h3).h j (Nat.zero_le _) hj)
  by_cases hm : 9 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 31
  · by_cases hm' : 28 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 29
    · by_cases hj' : j < (s.cpu c).l "i" + 1
      · exact Or.inr ((hc.mapLo' hm').h j hj')
      · exact Or.inl ((hc.mapHi' hm').h j (by omega) hj)
    · by_cases hj' : j < (s.cpu c).l "i"
      · exact Or.inr ((hc.mapLo (by omega)).h j hj')
      · exact Or.inl ((hc.mapHi (by omega)).h j (by omega) hj)
  by_cases hu : 51 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70
  · by_cases h70 : (s.cpu c).pc = 70
    · exact Or.inl ((hc.unAll h70).h j (Nat.zero_le _) hj)
    by_cases hu' : 61 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 63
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

/-- The record of a CPU in a batch: its slots below the count name its
run's frames in order, and the count is at most the run. -/
theorem Inv.rec_of_inOp (h : Inv s) (c : Fin n) (hc : inOp (s.cpu c)) :
    s.g "opn" 0 ≤ 4 ∧ ∀ j, j < s.g "opn" 0 → s.g "opframe" j = pg (s.cpu c).id j := by
  have hk := h.cpu c
  unfold inOp at hc
  have hi4 := hk.unI4
  have hi := hk.unI
  have hiE := hk.unIEnd
  by_cases h1 : 51 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 58
  · have ho := hk.unOpn (Or.inl (by omega)); have hr := hk.unRec (Or.inl h1)
    exact ⟨by rw [ho]; omega, fun j hj => hr.h j (by omega)⟩
  by_cases h2 : (s.cpu c).pc = 59
  · have ho := hk.unOpn (Or.inl (by omega)); have hr := hk.unRec' (by omega)
    exact ⟨by rw [ho]; omega, fun j hj => hr.h j (by omega)⟩
  by_cases h3 : 60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 63
  · have ho := hk.unOpn' h3; have hr := hk.unRec' (by omega)
    exact ⟨by rw [ho]; omega, fun j hj => hr.h j (by omega)⟩
  · have ho := hk.unOpn (Or.inr (by omega)); have hr := hk.unRec (Or.inr (by omega))
    exact ⟨by rw [ho]; omega, fun j hj => hr.h j (by omega)⟩

/-- The record names the frames of the CPU in a batch, or is empty. -/
theorem Inv.op_cases (h : Inv s) :
    s.g "opn" 0 = 0 ∨ ∃ c : Fin n, inOp (s.cpu c) ∧ s.g "opn" 0 ≤ 4 ∧
      ∀ j, j < s.g "opn" 0 → s.g "opframe" j = pg (s.cpu c).id j := by
  by_cases hno : ∀ c, ¬ inOp (s.cpu c)
  · exact Or.inl (h.opNone hno)
  · right
    have : ∃ c, inOp (s.cpu c) := Classical.byContradiction fun hne => hno fun c hc => hne ⟨c, hc⟩
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc, h.rec_of_inOp c hc⟩

/-- At most one CPU is in a batch. -/
theorem Inv.op_unique (h : Inv s) {c c' : Fin n} (hc : inOp (s.cpu c)) (hc' : inOp (s.cpu c')) : c = c' :=
  h.mutex c c' (inOp_holds hc) (inOp_holds hc')

/-! ## The link to the TLB machine

A program state, read as a state of vm/tlb.lean. The pages are the
kernel root, the kernel virtual area's table (standing for the whole
of the area's paging structures, which the HAL makes and never frees),
the user root that the machine insists on and that nothing here uses,
and the frames. The split is 1 and the area is top-level index 1, so
page `va` of the area is the path `[1, va]`: a kernel path. -/

inductive KPage where
  | kroot
  | ktab
  | uroot
  | frame (f : Nat)

/-! No `DecidableEq` for `KPage`: tlb.lean decides equality of pages
classically, and the `if`s this file states must carry the same
instance to be the machine's. -/

/-- The tables: the root names the area's table at index 1; the table's
entry `v` names the frame `pte[v]` when there is one. -/
def memOf (s : Sys n) : KPage → Nat → Option KPage
  | .kroot, i => if i = 1 then some .ktab else none
  | .ktab, i => if s.g "pte" i = 0 then none else some (.frame (s.g "pte" i))
  | _, _ => none

/-- `pte[v] = f` for some entry: `f` is reachable. -/
def mappedIn (s : Sys n) (f : Nat) : Prop := f ≠ 0 ∧ ∃ v, s.g "pte" v = f

/-- The record names `f`. -/
def inRec (s : Sys n) (f : Nat) : Prop := ∃ j, j < s.g "opn" 0 ∧ s.g "opframe" j = f

/-- The status: reachable when some entry names the frame, detached
when the in-flight record does and no entry, free otherwise. -/
noncomputable def statusOf (s : Sys n) : KPage → Status Unit
  | .frame f => if mappedIn s f then .reachable
                else if f ≠ 0 ∧ inRec s f then .detached .kern else .free
  | _ => .reachable

/-- The entries a batch has cleared so far, from the pc and the loop
counter of its CPU: `i` in the loop before the clear and after the
loop, `i + 1` just after it, none outside. -/
def clearedOf (c : Cpu) : Nat :=
  if (51 ≤ c.pc ∧ c.pc ≤ 60) ∨ c.pc = 64 ∨ (65 ≤ c.pc ∧ c.pc ≤ 68) then c.l "i"
  else if 61 ≤ c.pc ∧ c.pc ≤ 63 then c.l "i" + 1 else 0

/-- The phase of the batch, from the pc of its CPU: 1 (written) from
the first clear to the snapshot, 2 at the cross-call (the set is
read), 3 after it (every CPU has acknowledged), 0 when no entry is
cleared yet or the batch is done. -/
def phaseOf (c : Cpu) : Nat :=
  if 51 ≤ c.pc ∧ c.pc ≤ 66 then (if clearedOf c = 0 then 0 else 1)
  else if c.pc = 67 then 2 else if c.pc = 68 then 3 else 0

/-- The paths of the batch: the cleared pages of the run, in order. -/
def pathsOf (c : Cpu) : List Path := (List.range (clearedOf c)).map (fun j => [1, pg c.id j])

/-- The batch is in flight on this CPU. -/
def inWin (c : Cpu) : Prop := phaseOf c ≠ 0

theorem inWin_inOp {c : Cpu} (h : inWin c) : inOp c := by
  unfold inWin phaseOf at h; unfold inOp
  by_cases h1 : 51 ≤ c.pc ∧ c.pc ≤ 66
  · omega
  · simp only [h1, ite_false] at h; split at h <;> (try split at h) <;> omega

/-- The kernel owner's operation agrees with the program. -/
def OpsOK (s : Sys n) (o : Option (Op (Fin n))) : Prop :=
  (o = none ∧ ∀ c, phaseOf (s.cpu c) = 0) ∨
  (∃ c, phaseOf (s.cpu c) = 1 ∧ o = some { paths := pathsOf (s.cpu c), phase := .written }) ∨
  (∃ c r, phaseOf (s.cpu c) = 2 ∧ (∀ c', r c') ∧ o = some { paths := pathsOf (s.cpu c), phase := .flushing r }) ∨
  (∃ c r, phaseOf (s.cpu c) = 3 ∧ (∀ c', ¬ r c') ∧ o = some { paths := pathsOf (s.cpu c), phase := .flushing r })

/-- `st` is the program state `s` with some TLB contents. -/
structure Abs (s : Sys n) (st : St KPage Unit (Fin n)) : Prop where
  split : st.split = 1
  root : ∀ S, st.root S = .uroot
  kroot : st.kroot = .kroot
  mem : st.mem = memOf s
  cr3 : ∀ c, st.cr3 c = ()
  joined : ∀ c, st.joined c = none
  cpuset : ∀ S c, st.cpuset S c
  status : st.status = statusOf s
  opsUser : ∀ S, st.ops (.user S) = none
  opsKern : OpsOK s (st.ops .kern)
  /-- The one space exists throughout. -/
  live : ∀ S, st.live S

/-- The TLB machine's state for `s` with TLB contents `t`, no
operation in flight. -/
noncomputable def absOf (s : Sys n) (t : Fin n → Path → KPage → Perm → Prop) : St KPage Unit (Fin n) :=
  { split := 1, root := fun _ => .uroot, kroot := .kroot, mem := memOf s, cr3 := fun _ => (),
    joined := fun _ => none, cache := t, perm := fun _ _ => Perm.ro, cpuset := fun _ _ => True, status := statusOf s,
    ops := fun _ => none, live := fun _ => True }

theorem absOf_abs (hno : ∀ c, phaseOf (s.cpu c) = 0) (t : Fin n → Path → KPage → Perm → Prop) : Abs s (absOf s t) where
  split := rfl
  root := fun _ => rfl
  kroot := rfl
  mem := rfl
  cr3 := fun _ => rfl
  joined := fun _ => rfl
  cpuset := fun _ _ => trivial
  status := rfl
  opsUser := fun _ => rfl
  opsKern := Or.inl ⟨rfl, hno⟩
  live := fun _ => trivial

theorem inRec_init (f : Nat) : ¬ inRec (init n) f := fun ⟨_, h, _⟩ => by simp [init] at h

/-- The machine's invariant holds of the initial program state with an
empty TLB: the one table entry is the root's, every frame is free. -/
theorem abs_init_inv : VM.Inv (absOf (init n) (fun _ _ _ _ => False)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 20
  · intro c p x w h; exact h.elim
  · intro c p x h; exact absurd h (fun ⟨_, hw⟩ => hw)
  · intro c; trivial
  · intro c S' h; cases h
  · intro S c _; trivial
  · intro S _; rfl
  · rfl
  · intro P i x hP hx
    cases P with
    | kroot => simp only [absOf, memOf] at hx; split at hx <;> cases hx; rfl
    | ktab => simp [absOf, memOf, init] at hx
    | uroot => simp [absOf, memOf] at hx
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
    | kroot => simp only [absOf, memOf] at hP; split at hP <;> cases hP; simp [absOf, statusOf] at hx
    | _ => simp [absOf, memOf, init] at hP
  · intro x hx i
    cases x with
    | kroot => simp [absOf, statusOf] at hx
    | ktab => simp [absOf, statusOf] at hx
    | uroot => simp [absOf, statusOf] at hx
    | frame f => rfl
  · intro P i P' i' x hP hP'
    cases P <;> cases P' <;> simp [absOf, memOf, init] at hP hP' <;> simp [hP, hP']
  · intro S _ P i hP; cases P <;> simp [absOf, memOf, init] at hP
  · intro P i hP; cases P <;> simp [absOf, memOf, init] at hP
  · intro S S' _ _ _; rfl
  · intro S _; simp [absOf]
  · intro op h; simp [absOf] at h
  · intro S op h; simp [absOf] at h
  · intro S op h; simp [absOf] at h
  · intro c p x w h; exact h.elim

/-! ### Stutters -/

theorem mappedIn_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (f : Nat) :
    mappedIn s' f ↔ mappedIn s f := by simp [mappedIn, hg]

theorem inRec_same {s s' : Sys n} (hopn : s'.g "opn" 0 = s.g "opn" 0) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (f : Nat) : inRec s' f ↔ inRec s f := by simp [inRec, hopn, hopf]

theorem memOf_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) : memOf s' = memOf s := by
  funext pg i; cases pg <;> simp [memOf, hg]

theorem statusOf_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hopn : s'.g "opn" 0 = s.g "opn" 0) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j) :
    statusOf s' = statusOf s := by
  funext pg; cases pg with
  | frame f =>
    by_cases hmm : mappedIn s f
    · simp only [statusOf, hmm, (mappedIn_same hg f).2 hmm, ite_true]
    · simp only [statusOf, hmm, mt (mappedIn_same hg f).1 hmm, ite_false, inRec_same hopn hopf f]
  | kroot => rfl
  | uroot => rfl
  | ktab => rfl

/-- `OpsOK` depends on the phases, the cleared counts and the ids alone. -/
theorem OpsOK.same {s s' : Sys n} {o : Option (Op (Fin n))} (h : OpsOK s o)
    (hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c)) (hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c)) :
    OpsOK s' o := by
  rcases h with ⟨h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, r, h1, h2, h3⟩ | ⟨c, r, h1, h2, h3⟩
  · exact Or.inl ⟨h1, fun c => (hph c).trans (h2 c)⟩
  · exact Or.inr (Or.inl ⟨c, (hph c).trans h1, by rw [h2, hpa]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, r, (hph c).trans h1, h2, by rw [h3, hpa]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, r, (hph c).trans h1, h2, by rw [h3, hpa]⟩))

/-- The machine's state is unchanged by a program step that leaves the
entries, the record, and every CPU's phase and paths alone. -/
theorem Abs.stutter {s s' : Sys n} {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : s'.g "opn" 0 = s.g "opn" 0)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c)) (hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c)) :
    Abs s' st :=
  ⟨hA.split, hA.root, hA.kroot, hA.mem.trans (memOf_same hpte).symm, hA.cr3, hA.joined, hA.cpuset,
   hA.status.trans (statusOf_same hpte hopn hopf).symm, hA.opsUser, hA.opsKern.same hph hpa, hA.live⟩

theorem pathsOf_same {c c' : Cpu} (hid : c'.id = c.id) (hcl : clearedOf c' = clearedOf c) :
    pathsOf c' = pathsOf c := by simp [pathsOf, hid, hcl]

theorem phaseOf_same {c c' : Cpu} (hcl : clearedOf c' = clearedOf c)
    (h : (51 ≤ c'.pc ∧ c'.pc ≤ 66 ∧ 51 ≤ c.pc ∧ c.pc ≤ 66) ∨
         (¬ (51 ≤ c'.pc ∧ c'.pc ≤ 68) ∧ ¬ (51 ≤ c.pc ∧ c.pc ≤ 68)) ∨
         (c.pc = 50 ∧ c'.pc = 51 ∧ clearedOf c' = 0)) :
    phaseOf c' = phaseOf c := by
  unfold phaseOf
  rw [hcl]
  rcases h with ⟨a, b, d, e⟩ | ⟨a, b⟩ | ⟨a, b, d⟩
  · simp only [a, b, d, e, and_self, ite_true]
  · (repeat' split) <;> omega
  · rw [hcl] at d; rw [a, b]; simp [d]

/-- An `if` in function position, applied. -/
theorem kv_ite_app {α β : Type} {P : Prop} [Decidable P] (f g : α → β) (a : α) :
    (if P then f else g) a = if P then f a else g a := by split <;> rfl

set_option hygiene false in
/-- The cleared count and the phase after a plain step: by the pc. -/
macro "kv_cl " hpc:ident : tactic =>
  `(tactic| ((try simp only [clearedOf, upd_apply, String.reduceEq, ite_true, ite_false, $hpc:ident, Nat.reduceLeDiff,
                             Nat.reduceEqDiff, true_and, and_true, false_and, and_false, true_or, or_true, false_or,
                             or_false, ↓reduceIte, Nat.reduceAdd, not_true_eq_false, not_false_eq_true, ne_eq]) <;> omega))

set_option hygiene false in
/-- Close a stutter goal after `step_simp`: the post-state's entries,
record, phases and paths are the old ones. -/
macro "kv_stutter " hpc:ident : tactic =>
  `(tactic| (refine hA.stutter ?_ ?_ ?_ (fun c => ?_) (fun c => ?_)
             · intro v; first | (simp only [kv_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · first | (simp only [kv_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro j; first | (simp only [kv_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · by_cases hck : c = k
               · subst hck; simp only [upd_same]
                 (try split) <;> (apply phaseOf_same <;> kv_cl $hpc)
               · simp [upd_ne _ _ _ _ hck]
             · by_cases hck : c = k
               · subst hck; simp only [upd_same]
                 (try split) <;> (refine pathsOf_same rfl ?_; kv_cl $hpc)
               · simp [upd_ne _ _ _ _ hck]))

/-- A step by `k` from a pc that is none of the protocol's (the entry
write at 27, the record's writes at 58 and 59, the clear at 60, the
snapshot at 66, the cross-call at 67, the done at 68) is a stutter of
the machine. -/
theorem stutter_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc ≠ 27 ∧ (s.cpu k).pc ≠ 58 ∧ (s.cpu k).pc ≠ 59 ∧ (s.cpu k).pc ≠ 60 ∧
          (s.cpu k).pc ≠ 66 ∧ (s.cpu k).pc ≠ 67 ∧ (s.cpu k).pc ≠ 68) :
    Abs (step progA s k v) st := by
  have hk := h.cpu k
  by_cases h73 : 73 ≤ (s.cpu k).pc
  · have hnone : progA[(s.cpu k).pc]? = none := by
      rw [progA_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact hA
  -- the two CAS pcs: the lock word's write is to an irrelevant word either way
  by_cases hcas : (s.cpu k).pc = 16 ∨ (s.cpu k).pc = 44
  · rcases hcas with hpc | hpc
    all_goals
      step_simp hpc progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
      by_cases e : s.g "owner" ((s.cpu k).l "l") = 0
      · simp only [e, eq_self_iff_true, ite_true]
        kv_stutter hpc
      · simp only [e, ite_false]
        kv_stutter hpc
  pc_cases (s.cpu k).pc : 73 with hpc
  all_goals first
    | omega
    | (have hdead := hk.dead; omega)
    | (step_simp hpc progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
       kv_stutter hpc)

/-! ### The protocol's steps -/

/-- While `k` holds the lock, nobody else is in a batch. -/
theorem Inv.win_zero_other (h : Inv s) (k : Fin n) (hk : holdsL (s.cpu k)) (c : Fin n) (hck : c ≠ k) :
    phaseOf (s.cpu c) = 0 := by
  have : ¬ inOp (s.cpu c) := fun hc => hck (h.mutex c k (inOp_holds hc) hk)
  exact Classical.byContradiction fun hne => this (inWin_inOp hne)

/-- Not mapped when its own entry is empty. -/
theorem Inv.not_mapped (h : Inv s) (f : Nat) (hf : s.g "pte" f = 0) : ¬ mappedIn s f := by
  rintro ⟨hf0, v, hv⟩
  have := h.pte_unique v f hv hf0
  subst this; rw [hf] at hv; exact hf0 hv.symm

/-- The walk to the area's table, and the owner of a path below it. -/
theorem parent_ktab {st : St KPage Unit (Fin n)} (hA : Abs s st) (j : Nat) :
    st.parent () [1] j = some .ktab := by
  simp [St.parent, hd, St.base, hA.split, hA.kroot, hA.mem, walkFrom, memOf]

theorem ownerOf_kern {st : St KPage Unit (Fin n)} (hA : Abs s st) (j : Nat) :
    st.ownerOf () [1, j] = .kern := by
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

/-- The kernel owner's operation is `k`'s when `k` holds the lock: its
phase's, or none when `k`'s phase is 0. -/
theorem OpsOK.of_holder (h : Inv s) {o : Option (Op (Fin n))} (ho : OpsOK s o) (k : Fin n) (hk : holdsL (s.cpu k)) :
    (phaseOf (s.cpu k) = 0 ∧ o = none) ∨
    (phaseOf (s.cpu k) = 1 ∧ o = some { paths := pathsOf (s.cpu k), phase := .written }) ∨
    (∃ r, phaseOf (s.cpu k) = 2 ∧ (∀ c', r c') ∧ o = some { paths := pathsOf (s.cpu k), phase := .flushing r }) ∨
    (∃ r, phaseOf (s.cpu k) = 3 ∧ (∀ c', ¬ r c') ∧ o = some { paths := pathsOf (s.cpu k), phase := .flushing r }) := by
  rcases ho with ⟨h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, r, h1, h2, h3⟩ | ⟨c, r, h1, h2, h3⟩
  · exact Or.inl ⟨h2 k, h1⟩
  all_goals
    have hc : inOp (s.cpu c) := inWin_inOp (by unfold inWin; omega)
    have := h.mutex c k (inOp_holds hc) hk
    subst this
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, h1, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, h1, h2, h3⟩))

/-! The tables and statuses after each write, stated on any `s'` whose
words are the old ones but for the write, so that the step lemmas
apply them to the post-state the semantics produces. -/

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

/-- After `map`: entry `a` names frame `a`. -/
theorem memOf_map {s s' : Sys n} (a : Nat) (ha : a ≠ 0) (hg : ∀ v, s'.g "pte" v = if v = a then a else s.g "pte" v) :
    memOf s' = fun pg i => if pg = .ktab ∧ i = a then some (.frame a) else memOf s pg i := by
  funext pg i
  cases pg with
  | ktab =>
    simp only [memOf, hg]
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp [hi]
  | kroot => simp [memOf]
  | uroot => simp [memOf]
  | frame f => simp [memOf]

theorem statusOf_map {s s' : Sys n} (a : Nat) (ha : a ≠ 0) (hpte : s.g "pte" a = 0)
    (hg : ∀ v, s'.g "pte" v = if v = a then a else s.g "pte" v)
    (hopn : s'.g "opn" 0 = s.g "opn" 0) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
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
  | uroot => simp [statusOf]
  | ktab => simp [statusOf]

/-- After the clear: entry `a` is empty. -/
theorem memOf_unmap {s s' : Sys n} (a : Nat) (hg : ∀ v, s'.g "pte" v = if v = a then 0 else s.g "pte" v) :
    memOf s' = fun pg i => if pg = .ktab ∧ i = a then none else memOf s pg i := by
  funext pg i
  cases pg with
  | ktab =>
    simp only [memOf, hg]
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]
  | kroot => simp [memOf]
  | uroot => simp [memOf]
  | frame f => simp [memOf]

/-- After the clear of page `a`, which the record names: `a` is detached,
nothing else changes. -/
theorem statusOf_unmap {s s' : Sys n} (h : Inv s) (a : Nat) (ha : a ≠ 0) (hpte : s.g "pte" a = a)
    (hg : ∀ v, s'.g "pte" v = if v = a then 0 else s.g "pte" v)
    (hopn : s'.g "opn" 0 = s.g "opn" 0) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hrec : inRec s a) (y : KPage) :
    statusOf s' y = if y = .frame a then .detached .kern else statusOf s y := by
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
  | uroot => simp [statusOf]
  | ktab => simp [statusOf]

/-- A write to a slot at or beyond the count changes no status. -/
theorem statusOf_slot {s s' : Sys n} (i w : Nat) (hi : s.g "opn" 0 ≤ i)
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : s'.g "opn" 0 = s.g "opn" 0)
    (hopf : ∀ j, s'.g "opframe" j = if j = i then w else s.g "opframe" j) : statusOf s' = statusOf s := by
  have hr : ∀ f, inRec s' f ↔ inRec s f := by
    intro f; unfold inRec; rw [hopn]
    constructor
    · rintro ⟨j, hj, hjf⟩; rw [hopf] at hjf
      have : j ≠ i := by omega
      simp only [this, ite_false] at hjf; exact ⟨j, hj, hjf⟩
    · rintro ⟨j, hj, hjf⟩; refine ⟨j, hj, ?_⟩; rw [hopf]
      have : j ≠ i := by omega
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
  | uroot => rfl
  | ktab => rfl

/-- The count grows by a slot whose frame is still mapped: no status
changes. -/
theorem statusOf_grow {s s' : Sys n} (i a : Nat) (hcnt : s.g "opn" 0 = i) (hslot : s.g "opframe" i = a)
    (ha : a ≠ 0) (hpte : s.g "pte" a = a)
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : s'.g "opn" 0 = i + 1)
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
        unfold inRec; rw [hopn, hcnt]
        constructor
        · rintro ⟨j, hj, hjf⟩; rw [hopf] at hjf
          have : j ≠ i := fun e => hfa (by rw [← hjf, e, hslot])
          exact ⟨j, by omega, hjf⟩
        · rintro ⟨j, hj, hjf⟩; exact ⟨j, by omega, by rw [hopf]; exact hjf⟩
      simp only [hmm, mt hm.1 hmm, ite_false, hr]
  | kroot => rfl
  | uroot => rfl
  | ktab => rfl

/-- After `done`: the detached frames are free; the machine also clears
the detached pages' entries, of which a frame has none. -/
theorem statusOf_done {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : s'.g "opn" 0 = 0) :
    statusOf s' = fun y => if statusOf s y = .detached .kern then .free else statusOf s y := by
  funext y
  cases y with
  | frame f =>
    have hm := mappedIn_same hg f
    have h2 : ¬ (f ≠ 0 ∧ inRec s' f) := fun ⟨_, j, hj, _⟩ => by rw [hopn] at hj; omega
    simp only [statusOf, h2, ite_false]
    by_cases hmm : mappedIn s f
    · simp [hmm, hm.2 hmm]
    · simp only [hmm, mt hm.1 hmm, ite_false]
      by_cases hd : f ≠ 0 ∧ inRec s f
      · simp [hd]
      · simp [hd]
  | kroot => simp [statusOf]
  | uroot => simp [statusOf]
  | ktab => simp [statusOf]

theorem memOf_done {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) :
    (fun pg i => if statusOf s pg = .detached .kern then none else memOf s pg i) = memOf s' := by
  funext pg i
  rw [memOf_same hg]
  cases pg with
  | frame f => simp [memOf]
  | kroot => simp [statusOf]
  | uroot => simp [statusOf]
  | ktab => simp [statusOf]

/-- The phases after a step by `k` to a pc with phase 0, `k` holding
the lock. -/
theorem phases_zero {s : Sys n} (h : Inv s) (k : Fin n) (hk : holdsL (s.cpu k)) (c' : Cpu)
    (hc' : phaseOf c' = 0) : ∀ c, phaseOf (upd s.cpu k c' c) = 0 := by
  intro c
  by_cases hck : c = k
  · subst hck; simpa [upd_same] using hc'
  · simp only [upd_ne _ _ _ _ hck]; exact h.win_zero_other k hk c hck

theorem ids_same (s : Sys n) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = (s.cpu c).id := by
  intro c
  by_cases hck : c = k
  · subst hck; simp [upd_same, hid]
  · simp [upd_ne _ _ _ _ hck]

/-- pc 27, the entry write: tlb.lean's `map`. -/
theorem map_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 27) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.mapE (by omega)
  have hw := hk.mapW hp
  have hi := hk.mapI (by omega)
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = 0 := (hk.mapHi (by omega)).h _ (Nat.le_refl _) hi
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hop0 : s.g "opn" 0 = 0 := h.op_zero_holding k hhold (by unfold inOp; omega)
  have hnm := h.not_mapped _ hpte
  have hfree : st.status (.frame (pg (s.cpu k).id ((s.cpu k).l "i"))) = .free := by
    have h2 : ¬ (pg (s.cpu k).id ((s.cpu k).l "i") ≠ 0 ∧ inRec s (pg (s.cpu k).id ((s.cpu k).l "i"))) :=
      fun ⟨_, j, hj, _⟩ => by rw [hop0] at hj; omega
    rw [hA.status]; simp only [statusOf, hnm, h2, ite_false]
  refine ⟨_, VM.Step.map () [1] (pg (s.cpu k).id ((s.cpu k).l "i")) .ktab (.frame (pg (s.cpu k).id ((s.cpu k).l "i"))) Perm.rw
            (parent_ktab hA _) ?_ hfree (fun h => by cases h) (hA.live ()), ?_⟩
  · rw [hA.mem]; simp [memOf, hpte]
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he, hw]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsUser, ?_, hA.live⟩
  · rw [hA.mem]
    refine (memOf_map (pg (s.cpu k).id ((s.cpu k).l "i")) (pg_pos _ _) ?_).symm
    intro v; simp [Store.set_def]
  · funext y
    rw [hA.status]
    refine (statusOf_map (pg (s.cpu k).id ((s.cpu k).l "i")) (pg_pos _ _) hpte ?_ ?_ ?_ y).symm
    · intro v; simp [Store.set_def]
    · simp [Store.set_def]
    · intro j; simp [Store.set_def]
  · refine hA.opsKern.same (fun c => ?_) (fun c => ?_)
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; apply phaseOf_same <;> simp [clearedOf, hp]
      · simp [upd_ne _ _ _ _ hck]
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; refine pathsOf_same rfl ?_; simp [clearedOf, hp]
      · simp [upd_ne _ _ _ _ hck]

/-- pc 58, the slot's store: a stutter; the slot is beyond the count. -/
theorem opset_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 58) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have hf := hk.unF (by omega)
  have hopn := hk.unOpn (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  simp only [hf]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsUser, ?_, hA.live⟩
  · rw [hA.mem]; refine (memOf_same ?_).symm; intro v; simp [Store.set_def]
  · rw [hA.status]
    refine (statusOf_slot ((s.cpu k).l "i") (pg (s.cpu k).id ((s.cpu k).l "i")) (Nat.le_of_eq hopn) ?_ ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · simp [Store.set_def]
    · intro j; simp [Store.set_def]
  · refine hA.opsKern.same (fun c => ?_) (fun c => ?_)
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; apply phaseOf_same <;> simp [clearedOf, hp]
      · simp [upd_ne _ _ _ _ hck]
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; refine pathsOf_same rfl ?_; simp [clearedOf, hp]
      · simp [upd_ne _ _ _ _ hck]

/-- pc 59, the count's store: a stutter; the slot's frame is still mapped. -/
theorem opgrow_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 59) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have hi := hk.unI (by omega)
  have hopn := hk.unOpn (by omega)
  have hslot : s.g "opframe" ((s.cpu k).l "i") = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unRec' (by omega)).h _ (by omega)
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unHi (by omega)).h _ (Nat.le_refl _) hi
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsUser, ?_, hA.live⟩
  · rw [hA.mem]; refine (memOf_same ?_).symm; intro v; simp [Store.set_def]
  · rw [hA.status]
    refine (statusOf_grow ((s.cpu k).l "i") _ hopn hslot (pg_pos _ _) hpte ?_ ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · simp [Store.set_def]
    · intro j; simp [Store.set_def]
  · refine hA.opsKern.same (fun c => ?_) (fun c => ?_)
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; apply phaseOf_same <;> simp [clearedOf, hp]
      · simp [upd_ne _ _ _ _ hck]
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; refine pathsOf_same rfl ?_; simp [clearedOf, hp]
      · simp [upd_ne _ _ _ _ hck]

/-- The paths after one more clear. -/
theorem pathsOf_succ (id i : Nat) :
    (List.range (i + 1)).map (fun j => [1, pg id j]) = (List.range i).map (fun j => [1, pg id j]) ++ [[1, pg id i]] := by
  rw [List.range_succ, List.map_append]; rfl

/-- pc 60, the clear: tlb.lean's `unmap`, opening the batch at its
first clear and growing it after. -/
theorem unmap_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 60) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.unE (by omega)
  have hi := hk.unI (by omega)
  have hopn := hk.unOpn' (by omega)
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unHi (by omega)).h _ (Nat.le_refl _) hi
  have hslot : s.g "opframe" ((s.cpu k).l "i") = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unRec' (by omega)).h _ (by omega)
  have hrec : inRec s (pg (s.cpu k).id ((s.cpu k).l "i")) := ⟨_, by rw [hopn]; omega, hslot⟩
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hcl : clearedOf (s.cpu k) = (s.cpu k).l "i" := by simp [clearedOf, hp]
  have hmf : ∀ f i, st.mem (.frame f) i = none := fun f i => by rw [hA.mem]; rfl
  -- the owner's operation before: none at the first clear, written after
  have hprev : (st.ops (st.ownerOf () ([1] ++ [pg (s.cpu k).id ((s.cpu k).l "i")])) = none ∧ pathsOf (s.cpu k) = []) ∨
      st.ops (st.ownerOf () ([1] ++ [pg (s.cpu k).id ((s.cpu k).l "i")])) =
        some { paths := pathsOf (s.cpu k), phase := .written } := by
    simp only [List.cons_append, List.nil_append, ownerOf_kern hA]
    rcases hA.opsKern.of_holder h k hhold with ⟨hph, ho⟩ | ⟨hph, ho⟩ | ⟨r, hph, -, -⟩ | ⟨r, hph, -, -⟩
    · left; refine ⟨ho, ?_⟩
      have : clearedOf (s.cpu k) = 0 := by
        unfold phaseOf at hph; simp only [hp, Nat.reduceLeDiff, and_self, ite_true] at hph
        split at hph <;> omega
      simp [pathsOf, this]
    · exact Or.inr ho
    all_goals (exfalso; unfold phaseOf at hph; simp only [hp, Nat.reduceLeDiff, and_self, ite_true] at hph
               split at hph <;> omega)
  refine ⟨_, VM.Step.unmap () [1] (pg (s.cpu k).id ((s.cpu k).l "i")) .ktab (.frame (pg (s.cpu k).id ((s.cpu k).l "i")))
            (pathsOf (s.cpu k)) (parent_ktab hA _) ?_ hprev (fun h => by cases h) (hA.live ()), ?_⟩
  · rw [hA.mem]; simp [memOf, hpte, pg_pos]
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, hA.live⟩
  · rw [hA.mem]
    refine (memOf_unmap (pg (s.cpu k).id ((s.cpu k).l "i")) ?_).symm
    intro v; simp [Store.set_def]
  · funext y
    simp only [hA.status, List.cons_append, List.nil_append, ownerOf_kern hA, inSub_frame st.mem hmf]
    refine (statusOf_unmap h (pg (s.cpu k).id ((s.cpu k).l "i")) (pg_pos _ _) hpte ?_ ?_ ?_ hrec y).symm
    · intro v; simp [Store.set_def]
    · simp [Store.set_def]
    · intro j; simp [Store.set_def]
  · intro S; simp [ownerOf_kern hA, hA.opsUser]
  · refine Or.inr (Or.inl ⟨k, ?_, ?_⟩)
    · simp [phaseOf, clearedOf, upd_same]
    · simp only [ownerOf_kern hA, upd_same, List.cons_append, List.nil_append, ite_true]
      congr 2
      simp only [pathsOf, clearedOf, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_true, true_and, true_or,
                 or_true, false_or, or_false, ite_true, ite_false, hp, Nat.reduceAdd]
      rw [pathsOf_succ]

/-- pc 66, the set's load: tlb.lean's `snapshot`. -/
theorem snapshot_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 66) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hi4 := hk.unIEnd (by omega)
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hph : phaseOf (s.cpu k) = 1 := by simp [phaseOf, clearedOf, hp, hi4]
  rcases hA.opsKern.of_holder h k hhold with ⟨hw, -⟩ | ⟨-, ho⟩ | ⟨r, hw, -, -⟩ | ⟨r, hw, -, -⟩
  all_goals try (exfalso; omega)
  refine ⟨_, VM.Step.snapshot .kern _ ho rfl, ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, hA.live⟩
  · rw [hA.mem]; refine (memOf_same ?_).symm; intro v; rfl
  · rw [hA.status]; refine (statusOf_same ?_ ?_ ?_).symm
    · intro v; rfl
    · rfl
    · intro j; rfl
  · intro S; simp [hA.opsUser]
  · refine Or.inr (Or.inr (Or.inl ⟨k, st.members .kern, ?_, fun c' => trivial, ?_⟩))
    · simp [phaseOf, upd_same]
    · simp only [upd_same]
      congr 2
      simp [pathsOf, clearedOf, hp]

/-- Reach composes. -/
theorem reach_trans {a b c : St KPage Unit (Fin n)} (h1 : VM.Reach a b) (h2 : VM.Reach b c) : VM.Reach a c := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact VM.Reach.step ih hs

/-- Every CPU of a list acknowledges in turn: the operation's pending
set loses the list, and nothing but the TLBs and the operation
changes. -/
theorem acks (st : St KPage Unit (Fin n)) (paths : List Path) (r : Fin n → Prop)
    (hop : st.ops .kern = some { paths := paths, phase := .flushing r }) :
    ∀ (L : List (Fin n)), L.Nodup → (∀ c ∈ L, r c) →
    ∃ st', VM.Reach st st' ∧ st'.split = st.split ∧ st'.root = st.root ∧ st'.kroot = st.kroot ∧
      st'.mem = st.mem ∧ st'.cr3 = st.cr3 ∧ st'.joined = st.joined ∧ st'.cpuset = st.cpuset ∧
      st'.status = st.status ∧ (∀ S, st'.ops (.user S) = st.ops (.user S)) ∧
      st'.ops .kern = some { paths := paths, phase := .flushing (fun c => r c ∧ c ∉ L) } ∧
      st'.live = st.live := by
  intro L
  induction L generalizing st r with
  | nil =>
    intro _ _
    refine ⟨st, VM.Reach.refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_, rfl⟩
    rw [hop]
    have : (fun c => r c ∧ c ∉ ([] : List (Fin n))) = r :=
      funext fun c => propext ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
    rw [this]
  | cons c L' ih =>
    intro hnd hr
    have hc : r c := hr c (List.mem_cons.2 (Or.inl rfl))
    have hnd' : L'.Nodup := (List.nodup_cons.1 hnd).2
    have hcL : c ∉ L' := (List.nodup_cons.1 hnd).1
    let st1 : St KPage Unit (Fin n) :=
      { st with cache := fun c' p x w => st.cache c' p x w ∧ ¬ (c' = c ∧ Op.touches { paths := paths, phase := .flushing r } p),
                ops := fun o' => if o' = .kern
                  then some { paths := paths, phase := .flushing (fun c' => r c' ∧ c' ≠ c) }
                  else st.ops o' }
    have hs1 : VM.Step st st1 := VM.Step.ack .kern { paths := paths, phase := .flushing r } r c hop rfl hc
    have hop1 : st1.ops .kern = some { paths := paths, phase := .flushing (fun c' => r c' ∧ c' ≠ c) } := by
      simp [st1]
    obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      ih st1 (fun c' => r c' ∧ c' ≠ c) hop1 hnd'
        (fun c' hc' => ⟨hr c' (List.mem_cons.2 (Or.inr hc')), fun e => hcL (e ▸ hc')⟩)
    refine ⟨st', reach_trans (VM.Reach.step VM.Reach.refl hs1) hre,
            h1, h2, h3, h4, h5, h6, h7, h8, fun S => (h9 S).trans (by simp [st1]), ?_, h11⟩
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

/-- pc 67, the cross-call: every CPU's `ack`. On return every member
of the snapshot, which is every CPU, has flushed. -/
theorem flush_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 67) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hph : phaseOf (s.cpu k) = 2 := by simp [phaseOf, hp]
  rcases hA.opsKern.of_holder h k hhold with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨r, -, hr, ho⟩ | ⟨r, hw, -, -⟩
  all_goals try (exfalso; omega)
  obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    acks st (pathsOf (s.cpu k)) r ho (List.finRange n) (List.nodup_finRange n) (fun c _ => hr c)
  refine ⟨st', hre, ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨h1.trans hA.split, fun S => (congrFun h2 S).trans (hA.root S), h3.trans hA.kroot, ?_,
          fun c => (congrFun h5 c).trans (hA.cr3 c), fun c => (congrFun h6 c).trans (hA.joined c),
          fun S c => by rw [h7]; exact hA.cpuset S c, ?_, fun S => (h9 S).trans (hA.opsUser S), ?_, ?_⟩
  · rw [h4, hA.mem]; refine (memOf_same ?_).symm; intro v; rfl
  · rw [h8, hA.status]; refine (statusOf_same ?_ ?_ ?_).symm
    · intro v; rfl
    · rfl
    · intro j; rfl
  · refine Or.inr (Or.inr (Or.inr ⟨k, fun c => r c ∧ c ∉ List.finRange n, ?_, ?_, ?_⟩))
    · simp [phaseOf, upd_same]
    · intro c' hc'; exact hc'.2 (List.mem_finRange c')
    · rw [h10]; simp only [upd_same]; congr 2; simp [pathsOf, clearedOf, hp]
  · intro S; rw [h11]; exact hA.live S

/-- pc 68, the record's clear: tlb.lean's `done`. -/
theorem done_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 68) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hph : phaseOf (s.cpu k) = 3 := by simp [phaseOf, hp]
  rcases hA.opsKern.of_holder h k hhold with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨r, hw, -, -⟩ | ⟨r, -, hr, ho⟩
  all_goals try (exfalso; omega)
  refine ⟨_, VM.Step.done .kern _ r ho rfl hr, ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnRef, nextOf, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, hA.live⟩
  · rw [hA.status, hA.mem]; refine memOf_done ?_; intro v; simp [Store.set_def]
  · rw [hA.status]
    refine (statusOf_done ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · simp [Store.set_def]
  · intro S; simp [hA.opsUser]
  · refine Or.inl ⟨by simp, phases_zero h k hhold _ (by simp [phaseOf])⟩

/-- Every step of the program is a run of the machine. -/
theorem sim (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st) :
    ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  by_cases h27 : (s.cpu k).pc = 27
  · obtain ⟨st', hs, hA'⟩ := map_step k v h hA h27; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h58 : (s.cpu k).pc = 58
  · exact ⟨st, VM.Reach.refl, opset_step k v h hA h58⟩
  by_cases h59 : (s.cpu k).pc = 59
  · exact ⟨st, VM.Reach.refl, opgrow_step k v h hA h59⟩
  by_cases h60 : (s.cpu k).pc = 60
  · obtain ⟨st', hs, hA'⟩ := unmap_step k v h hA h60; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h66 : (s.cpu k).pc = 66
  · obtain ⟨st', hs, hA'⟩ := snapshot_step k v h hA h66; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h67 : (s.cpu k).pc = 67
  · exact flush_step k v h hA h67
  by_cases h68 : (s.cpu k).pc = 68
  · obtain ⟨st', hs, hA'⟩ := done_step k v h hA h68; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  exact ⟨st, VM.Reach.refl, stutter_step k v h hA ⟨h27, h58, h59, h60, h66, h67, h68⟩⟩

/-! ## The kernel and the hardware together

A combined trace: the program's steps, each with the machine's run that
`sim` provides, interleaved with the hardware's fills and evictions on
the TLBs, which touch nothing the program sees. -/

inductive CReach : Sys n → St KPage Unit (Fin n) → Prop
  | start : CReach (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Unit (Fin n)} (k : Fin n) (v : Nat) :
      CReach s st → VM.Reach st st' → Abs (step progA s k v) st' → CReach (step progA s k v) st'
  | fill {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReach s st → CReach s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) :
      CReach s st → CReach s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

/-- `Abs` says nothing about the TLBs. -/
theorem Abs.tlb {s : Sys n} {st : St KPage Unit (Fin n)} (hA : Abs s st) (t : Fin n → Path → KPage → Perm → Prop) :
    Abs s { st with cache := t } :=
  ⟨hA.split, hA.root, hA.kroot, hA.mem, hA.cr3, hA.joined, hA.cpuset, hA.status, hA.opsUser, hA.opsKern, hA.live⟩

theorem phaseOf_init (c : Fin n) : phaseOf ((init n).cpu c) = 0 := by simp [phaseOf, init]

/-- Along every combined trace the program is reachable, the machine's
state is the program's, and the machine's invariant holds. -/
theorem creach_inv {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReach s st) :
    Model.Reach progA (init n) s ∧ Abs s st ∧ VM.Inv st := by
  induction h with
  | start => exact ⟨Model.Reach.refl, absOf_abs phaseOf_init _, abs_init_inv⟩
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- The program never asks the machine for a step it forbids: from any
combined state, every program step has its run. -/
theorem creach_sim {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReach s st) (k : Fin n) (v : Nat) :
    ∃ st', CReach (step progA s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creach_inv h
  obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr) hA
  exact ⟨st', CReach.soft k v h hre hA'⟩

/-! ## The chain

`kva_unmap_run` returns `head`, the last frame of the run, and the
frames before it through `next`: the chain of length `n` from `head`
is the run's frames, last first. -/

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

/-- At pc 70, where `kva_unmap_run` returns: each frame of the run is
free to the machine, so in no CPU's TLB and in no table (tlb.lean,
free_uncached, free_unreferenced), and the chain from `head` is the
run's frames. -/
theorem clean_of_abs {s : Sys n} {st : St KPage Unit (Fin n)} (h : Inv s) (hA : Abs s st) (hI : VM.Inv st)
    (k : Fin n) (hp : (s.cpu k).pc = 70) :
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
  refine ⟨fun j hj => ?_, ?_⟩
  · have hpg : (s.cpu k).l "va" + j = pg (s.cpu k).id j := by rw [hva]; rfl
    rw [hpg]
    have hpte : s.g "pte" (pg (s.cpu k).id j) = 0 := hall.h j (Nat.zero_le _) (by omega)
    have hnm := h.not_mapped _ hpte
    have hnr : ¬ inRec s (pg (s.cpu k).id j) := by
      rintro ⟨j', hj', hslot⟩
      rcases h.op_cases with h0 | ⟨c, hc, hle, hrec⟩
      · rw [h0] at hj'; omega
      · rw [hrec j' hj'] at hslot
        have := (pg_inj (by omega) (by omega) hslot).1
        have hck : c = k := Fin.ext (by rw [← h.ids c, ← h.ids k]; exact this)
        subst hck; unfold inOp at hc; omega
    have hfree : st.status (.frame (pg (s.cpu k).id j)) = .free := by
      rw [hA.status]
      have h2 : ¬ (pg (s.cpu k).id j ≠ 0 ∧ inRec s (pg (s.cpu k).id j)) := fun ⟨_, hr⟩ => hnr hr
      simp only [statusOf, hnm, h2, ite_false]
    exact ⟨fun c p => VM.free_uncached hI _ hfree c p, fun P i => VM.free_unreferenced hI _ hfree P i⟩
  · rw [hn, hhead, hi4]
    exact chain_run (by rw [← hi4]; exact hchain) 4 (Nat.le_refl _)

theorem unmap_clean {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 70) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  obtain ⟨hr, hA, hI⟩ := creach_inv h
  exact clean_of_abs (inv_reach hr) hA hI k hp

/-! ## The same, read off the concrete program

The pc map is constructed from the test's statement (model/Call.lean,
`Contract.phiT`, the constructed map read from its one-pass table):
the client's own instructions go to themselves, moved by the bodies'
sizes, and the lock's bodies by their maps
(concurrency/adaptive_call.lean). Concrete 13..50 and 102..139 are
`acquire`, 58..89 and 160..191 are `release`. -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte" || w == "opframe" || w == "opn" ||
                      w == "next" || w == "kcpus"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "va" || x == "f" || x == "e" ||
                      x == "x" || x == "word" || x == "members" || x == "op" || x == "held" || x == "run" ||
                      x == "i" || x == "n" || x == "head"
    φ := lockContract.phiT (test absAcquire absRelease) }

theorem respects_ok : respects rmap progA = true := by decide
/-- The test's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test absAcquire absRelease)) progA = true := by
  decide
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test absAcquire absRelease) = test acquire release := by
  decide
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 195 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h

/-- `Abs` reads the entries, the record, the pcs, the loop counters and
the ids: what the projection keeps. -/
theorem Abs.congr {s s' : Sys n} {st : St KPage Unit (Fin n)}
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : s'.g "opn" 0 = s.g "opn" 0)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hpc : ∀ c, (s'.cpu c).pc = (s.cpu c).pc) (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hi : ∀ c, (s'.cpu c).l "i" = (s.cpu c).l "i") :
    Abs s' st ↔ Abs s st := by
  have hmem := memOf_same hpte
  have hst := statusOf_same hpte hopn hopf
  have hcl : ∀ c, clearedOf (s'.cpu c) = clearedOf (s.cpu c) := fun c => by simp [clearedOf, hpc, hi]
  have hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c) := fun c => by simp [phaseOf, hpc, hcl]
  have hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c) := fun c => by simp [pathsOf, hcl, hid]
  constructor
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem, hA.cr3, hA.joined, hA.cpuset, hA.status.trans hst,
           hA.opsUser, hA.opsKern.same (fun c => (hph c).symm) (fun c => (hpa c).symm), hA.live⟩
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem.symm, hA.cr3, hA.joined, hA.cpuset,
           hA.status.trans hst.symm, hA.opsUser, hA.opsKern.same hph hpa, hA.live⟩

theorem Abs.proj {s : Sys n} {st : St KPage Unit (Fin n)} : Abs (rmap.projS s) st ↔ Abs s st :=
  Abs.congr (fun v => by simp [RMap.projS, RMap.store, rmap]) (by simp [RMap.projS, RMap.store, rmap])
    (fun j => by simp [RMap.projS, RMap.store, rmap]) (fun c => rfl) (fun c => rfl)
    (fun c => by simp [RMap.projS, RMap.proj, RMap.locals, rmap])

/-- The combined trace of the concrete program: its steps, each with a
run of the machine, and the hardware's. -/
inductive CReachC : Sys n → St KPage Unit (Fin n) → Prop
  | start : CReachC (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Unit (Fin n)} (k : Fin n) (v : Nat) :
      CReachC s st → VM.Reach st st' → Abs (rmap.absS (step progC s k v)) st' → CReachC (step progC s k v) st'
  | fill {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

theorem phi_zero : rmap.φ 0 = 0 := by decide

theorem absS_init : rmap.absS (init n) = init n := by
  have hl : rmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero, hl]

theorem creachC_inv {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReachC s st) :
    Model.Reach progC (init n) s ∧ Abs (rmap.absS s) st ∧ VM.Inv st := by
  induction h with
  | start =>
    refine ⟨Model.Reach.refl, ?_, abs_init_inv⟩
    rw [absS_init]; exact absOf_abs phaseOf_init _
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- Every step of the concrete program, the one the C has, has its run
of the machine. -/
theorem creachC_sim {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReachC s st) (k : Fin n) (v : Nat) :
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

/-- The theorem the C has: when `kva_unmap_run` is about to return
`head` (concrete pc 192, after the release), each of the `n` frames of
the run from `va` is in no CPU's TLB and in no table, and the chain
from `head` through `vnext` is those frames, last first. -/
theorem unmap_clean_c {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : (s.cpu k).pc = 192) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 70 := by rw [← refines_pc rmap he k, hp]; decide
  have hva : (s'.cpu k).l "va" = (s.cpu k).l "va" := (refines_local rmap he k (by decide)).symm
  have hn : (s'.cpu k).l "n" = (s.cpu k).l "n" := (refines_local rmap he k (by decide)).symm
  have hhead : (s'.cpu k).l "head" = (s.cpu k).l "head" := (refines_local rmap he k (by decide)).symm
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  have hnext : ∀ f, s.g "next" f = s'.g "next" f := fun f => refines_word he (by decide) f
  rw [← hva, ← hn, ← hhead, ← hid, chainOf_congr hnext]
  exact clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- info: 'VM.Kva.unmap_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean

/-- info: 'VM.Kva.unmap_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_c

/-- info: 'VM.Kva.creachC_sim' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms creachC_sim

end VM.Kva
