-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Call
import concurrency.adaptive
import concurrency.adaptive_spec

/-!
# concurrency/adaptive_call.lean

The adaptive lock as a callee (model/Call.lean; PLAN.md,
"x-calls-by-contract", "x-seal-lock"): THE LEAF. The one module in
which the lock's abstract bodies and its real ones meet.

`lockContract` is the two calls, each with the body a client's proof
sees (concurrency/adaptive_spec.lean's `absAcquire`, `absRelease`),
the body that runs (concurrency/adaptive.lean's `acquire`, `release`)
and the pc map of the second onto the first (`acquireMap`,
`releaseMap`), with the words and locals that are the lock's own
(`privateWords`, `privateLocals`). `lockContract_ok` is the theorem
about the lock alone: each real body, as a program of its own,
refines its abstract body. From it model/Call.lean gives every
client's refinement (`Contract.simOK_inline`) for one pass over the
client's abstract program, with the pc map constructed from the
client's statement.

Who imports this. A client's invariant and theorems are over the
abstract bodies and import concurrency/adaptive_spec.lean, which has
nothing of the real lock. This module is imported only by the
modules that say something of the program with the real bodies: a
client's carry (its `progC`, `sim_ok` and the theorems read off
through them), and what stands on the inlined listing by nature
(x86-TSO, a bound counted in instructions). tools/sealcheck.py keeps
the list. So a change of `acquire` or `release` is checked here,
once, and rebuilds this module and that list; no client's invariant
is proved again.

The counter (adaptive_spec.lean's first client) with the real
bodies: `progC`, its map `rmap` with the pc map constructed from the
counter's statement, `sim_ok` by the contract with no instruction of
`progC` examined, and `mutual_exclusion_client` read off through it.
(Until x-seal-lock these stood in adaptive_spec.lean over a pc table
written by hand and a `decide` of the 79 instructions; that check and
the table are retired, and the `_call` twins this module had beside
them with them.)
-/

set_option warningAsError true

namespace Concurrency.Adaptive.Spec
open Model Concurrency.Adaptive

/-! ## The contract's data and its one check -/

/-- The pc map of the real `acquire` body, relative to its base in the
concrete program and to the abstract body's base in the abstract one
(the abstract body is eight instructions: me, self, the loop head, the
CAS, the test, the return, a dead jump, the loop back). -/
def acquireMap : List Nat :=
  [0, 1, 2, 3, 4, 5, 7, 7, 7, 7, 7, 7, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
/-- The pc map of the real `release` body: the exchange, then stutters
at the abstract body's end. -/
def releaseMap : List Nat := 0 :: List.replicate 31 1

/-- The lock's contract for its callers: the two calls, each with the
body a client's proof sees, the body that runs and the pc map of the
second onto the first; and the words and locals that are the lock's
own. -/
def lockContract : Call.Contract :=
  { privW := privateWords
    privL := privateLocals
    specs := [⟨absAcquire, acquire, acquireMap⟩, ⟨absRelease, release, releaseMap⟩] }

/-- **The real bodies refine the abstract ones**, of the lock alone:
each real body, as a program of its own, stutter-refines its abstract
body by its map. Every client's refinement follows from this one
check (model/Call.lean, `Contract.simOK_inline`); a change of the
bodies is checked here and in no client. -/
theorem lockContract_ok : lockContract.ok = true := by decide

/-- The contract's map keeps what `lockKeep` keeps: a client's pass
over its abstract program (`respects lockKeep`), which names nothing
of the real bodies, is the pass the contract asks. -/
theorem respects_keep (sA : Stmt) (P : List Instr) :
    respects (lockContract.rmap sA) P = respects lockKeep P := by
  unfold respects
  exact congrArg _ (funext fun ins => Call.readsKept_phi lockKeep (lockContract.phi sA) ins)

/-! ## The counter, with the real bodies -/

/-- The concrete program: the previous lock's real bodies inlined, as
the C had them until the lending switch (PEB-1099). -/
def progC : List Instr := compile (client acquire release) 0

/-- The counter's map: its words and locals, the owner word and
`current` kept, and the pc map constructed from its statement
(model/Call.lean, `Contract.phi`): the counter's own instructions go
to themselves, moved by the bodies' sizes, the bodies by their maps.
-/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "cnt"
    keepL := fun x => x == "l" || x == "c" || x == "me" || x == "self" || x == "old"
    φ := lockContract.phi counterA }

theorem respects_ok : respects rmap progA = true := by decide

/-- The counter's instructions read nothing that is the lock's own:
the pass over the abstract program that the contract asks. -/
theorem respects_lock : respects (lockContract.rmap counterA) progA = true := by decide

/-- The counter with the real bodies is the counter with each call of
the lock made the call of its real body. -/
theorem counter_inline : lockContract.inline counterA = client acquire release := by decide

/-- The counter with the real bodies refines the counter over the
specification: by the contract, no instruction of the program with
the real bodies examined. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok counterA rmap rfl (by decide)
    respects_lock respects_ok
  rwa [counter_inline] at h

/-- The client's critical section in the concrete program, said
through the map: the pcs whose image is the label, the load or the
store of the abstract counter's section (abstract 13 to 15), which
stand between the real `acquire` and `release` wherever the bodies'
lengths put them. -/
def critC (c : Cpu) : Prop := 13 ≤ rmap.φ c.pc ∧ rmap.φ c.pc ≤ 15

/-- No two CPUs are in the critical section of one lock, in the program
that inlines the real adaptive lock: proved against the specification
and carried over by refinement. -/
theorem mutual_exclusion_client {n : Nat} {s : Sys n} (h : Reach progC (init n) s) (c c' : Fin n)
    (hc : critC (s.cpu c)) (hc' : critC (s.cpu c')) (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  obtain ⟨s', hr, he⟩ :=
    Reach_refines rmap respects_ok sim_ok (lockContract.phi_zero lockContract_ok _) h
  have hi := inv_reach hr
  have hpc := refines_pc rmap he c
  have hpc' := refines_pc rmap he c'
  have hl1 := refines_local rmap he c (x := "l") (by decide)
  have hl2 := refines_local rmap he c' (x := "l") (by decide)
  refine mutex_abs hi c c' ?_ ?_ (by rw [← hl1, ← hl2]; exact hl)
  · have := hc; unfold critC at this; rw [hpc] at this; exact Or.inr (Or.inr ⟨this.1, by omega⟩)
  · have := hc'; unfold critC at this; rw [hpc'] at this; exact Or.inr (Or.inr ⟨this.1, by omega⟩)

/-- info: 'Concurrency.Adaptive.Spec.mutual_exclusion_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_client

end Concurrency.Adaptive.Spec
