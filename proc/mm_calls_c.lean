-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import concurrency.adaptive_call
import proc.mm_calls

/-!
# proc/mm_calls_c.lean

proc/mm_calls.lean's two theorems of the program with the adaptive
lock's real bodies inlined (`progC`, 708 instructions), carried from
the program over the lock's specification by model/Refine.lean's
`Reach_refines`: `one_lock_never_bad_c` and
`one_lock_never_untouched_c`. The pc map is constructed from
the calls' statement (model/Call.lean): their own instructions go to
themselves, shifted, and the bodies by the lock's maps; `sim_ok` is
by the lock's contract (`Contract.simOK_inline_of`: one pass over the
abstract program, no check of the 708 instructions).
-/

set_option warningAsError true

namespace Proc.MmCalls
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- One mm lock a space, the adaptive lock's real bodies inlined. -/
def progC : List Instr := compile (client acquire release MM) 0

variable {n m : Nat} {s : Sys n}

/-! ## The same of the program with the real lock -/

/-- The map: the pc map is constructed from the program's statement
(model/Call.lean, `Contract.phiT`): the program's own instructions go
to themselves, moved by the bodies' sizes, the bodies by their maps
(concurrency/adaptive_call.lean). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "v" ||
                      x == "x" || x == "y" || x == "z"
    φ := lockContract.phiT (client absAcquire absRelease MM) }

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap prog = true := by decide +kernel
set_option maxRecDepth 100000 in
/-- The calls's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (client absAcquire absRelease MM)) prog = true := by
  decide +kernel
set_option maxRecDepth 100000 in
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem client_inline : lockContract.inline (client absAcquire absRelease MM) = client acquire release MM := by
  decide +kernel
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 708 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC prog = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (client absAcquire absRelease MM) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [client_inline] at h

/-- A CPU of the program with the real lock is at one of the three
panics: concrete pcs 160, 317 and 476 are the labels. -/
def atBadC (c : Cpu) : Prop := c.pc = 160 ∨ c.pc = 317 ∨ c.pc = 476
/-- A CPU of the program with the real lock is where an emitted call
is run on an untouched entry: concrete pcs 320 and 479. -/
def atUntouchedC (c : Cpu) : Prop := c.pc = 320 ∨ c.pc = 479

set_option maxRecDepth 100000 in
theorem phi_bad {p : Nat} (h : p = 160 ∨ p = 317 ∨ p = 476) :
    rmap.φ p = 39 ∨ rmap.φ p = 74 ∨ rmap.φ p = 111 := by
  rcases h with e | e | e <;> subst e <;> decide +kernel

set_option maxRecDepth 100000 in
theorem phi_untouched {p : Nat} (h : p = 320 ∨ p = 479) : rmap.φ p = 77 ∨ rmap.φ p = 114 := by
  rcases h with e | e <;> subst e <;> decide +kernel

/-- With one mm lock a space, the adaptive lock's real bodies
inlined, no call of any CPU reaches a panic: proved against the
lock's specification and carried over by refinement. -/
theorem one_lock_never_bad_c {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) : ¬ atBadC (s.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (lockContract.phiT_zero lockContract_ok (client absAcquire absRelease MM) (by decide)) h
  intro hb
  have hpc := refines_pc rmap he c
  have := phi_bad hb
  rw [hpc] at this
  exact one_lock_never_bad hr c this

/-- And none runs an emitted call on an untouched entry. -/
theorem one_lock_never_untouched_c {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) :
    ¬ atUntouchedC (s.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (lockContract.phiT_zero lockContract_ok (client absAcquire absRelease MM) (by decide)) h
  intro hb
  have hpc := refines_pc rmap he c
  have := phi_untouched hb
  rw [hpc] at this
  exact one_lock_never_untouched hr c this


/-- info: 'Proc.MmCalls.one_lock_never_bad_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_lock_never_bad_c
/-- info: 'Proc.MmCalls.one_lock_never_untouched_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_lock_never_untouched_c

end Proc.MmCalls
