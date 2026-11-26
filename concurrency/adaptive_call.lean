-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Call
import concurrency.adaptive_spec

/-!
# concurrency/adaptive_call.lean

The adaptive lock as a callee (model/Call.lean; PLAN.md,
"x-calls-by-contract"): the lock's contract as data, the one check of
its real bodies, and concurrency/adaptive_spec.lean's counter carried
to the real bodies by it.

`lockContract` is the two calls, each with the body a client's proof
sees (`absAcquire`, `absRelease`), the body that runs (`acquire`,
`release`) and the pc map of the second onto the first
(`acquireMap`, `releaseMap`), with the words and locals that are the
lock's own (`privateWords`, `privateLocals`): all of them
adaptive_spec.lean's, unchanged. `lockContract_ok` is the theorem
about the lock alone: each real body, as a program of its own,
refines its abstract body. From it model/Call.lean gives every
client's refinement (`Contract.simOK_inline`) for one pass over the
client's abstract program, with the pc map constructed from the
client's statement.

The counter, by the new route, beside the old. adaptive_spec.lean has
`sim_ok : simOK rmap progC progA = true := by decide`, a check of the
79 instructions that inline the real bodies against a pc table
written for the counter (`phiTable`), and `mutual_exclusion_client`
read off through it. Here `sim_ok_call` is the same statement of the
same two programs by the lock's contract, with the constructed map in
the table's place (`rmapCall`: adaptive_spec.lean's kept words and
locals, `lockContract.phi`), and no instruction of `progC` examined;
`phi_agrees` says the constructed map is the table at every pc of
`progC` and at its end; and `mutual_exclusion_client_call` is
`mutual_exclusion_client`, word for word, by the new route.
adaptive_spec.lean is not edited: 221 modules import it, and its own
`sim_ok` and table can go, in a quiet tree, by pointing its `rmap` at
`lockContract.phi` (PLAN.md has the line).
-/

set_option warningAsError true

namespace Concurrency.Adaptive.Spec
open Model Concurrency.Adaptive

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

/-! ## The counter, by the contract -/

/-- The counter with the abstract bodies, as one statement. -/
def counterA : Stmt := client absAcquire absRelease

/-- The counter's map with the pc map constructed from its statement:
adaptive_spec.lean's `rmap` with `lockContract.phi` where that has
its table. -/
def rmapCall : RMap := { rmap with φ := lockContract.phi counterA }

/-- The counter's instructions read nothing that is the lock's own:
the pass over the abstract program that the contract asks. -/
theorem respects_lock : respects (lockContract.rmap counterA) progA = true := by decide

/-- The counter with the real bodies is the counter with each call of
the lock made the call of its real body. -/
theorem counter_inline : lockContract.inline counterA = client acquire release := by decide

theorem respects_call : respects rmapCall progA = true := by decide

/-- adaptive_spec.lean's `sim_ok`, by the contract: no instruction of
the program with the real bodies is examined. -/
theorem sim_ok_call : simOK rmapCall progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok counterA rmapCall rfl (by decide)
    respects_lock respects_call
  rwa [counter_inline] at h

/-- The constructed map is adaptive_spec.lean's table, at every pc of
the program with the real bodies and at its end. -/
theorem phi_agrees :
    (List.range (progC.length + 1)).all (fun p => rmapCall.φ p == rmap.φ p) = true := by decide

/-- adaptive_spec.lean's `mutual_exclusion_client`, by the new route. -/
theorem mutual_exclusion_client_call {n : Nat} {s : Sys n} (h : Reach progC (init n) s)
    (c c' : Fin n) (hc : critC (s.cpu c)) (hc' : critC (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  obtain ⟨s', hr, he⟩ :=
    Reach_refines rmapCall respects_call sim_ok_call (lockContract.phi_zero lockContract_ok _) h
  have hi := inv_reach hr
  have hpc := refines_pc rmapCall he c
  have hpc' := refines_pc rmapCall he c'
  have hl1 := refines_local rmapCall he c (x := "l") (by decide)
  have hl2 := refines_local rmapCall he c' (x := "l") (by decide)
  have phi_crit : ∀ {p : Nat}, 43 ≤ p ∧ p ≤ 45 → 13 ≤ rmapCall.φ p ∧ rmapCall.φ p ≤ 16 := by
    intro p hp
    rcases (show p = 43 ∨ p = 44 ∨ p = 45 by omega) with e | e | e <;> subst e <;> decide
  refine mutex_abs hi c c' ?_ ?_ (by rw [← hl1, ← hl2]; exact hl)
  · have := phi_crit hc; rw [hpc] at this; exact Or.inr (Or.inr this)
  · have := phi_crit hc'; rw [hpc'] at this; exact Or.inr (Or.inr this)

/-- info: 'Concurrency.Adaptive.Spec.mutual_exclusion_client_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_client_call

end Concurrency.Adaptive.Spec
