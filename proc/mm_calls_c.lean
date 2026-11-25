-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import proc.mm_calls

/-!
# proc/mm_calls_c.lean

proc/mm_calls.lean's two theorems of the program with the adaptive
lock's real bodies inlined (`progC`, 708 instructions), carried from
the program over the lock's specification by model/Refine.lean's
`Reach_refines`: `one_lock_never_bad_c` and
`one_lock_never_untouched_c`. The pc map sends the calls' own
instructions to themselves, shifted, and the bodies by
concurrency/adaptive_spec.lean's maps; `respects_ok` and `sim_ok`
are the kernel's evaluation of the two checks.
-/

set_option warningAsError true

namespace Proc.MmCalls
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n m : Nat} {s : Sys n}

/-! ## The same of the program with the real lock -/

/-- The pc map: the calls' own instructions shift by the bodies'
sizes, the bodies go by their maps (adaptive_spec.lean). -/
def phiTable : List Nat :=
  let acqAt : List Nat := [7, 16, 29, 49, 64, 86, 101, 124, 145]
  let relAt : List Nat := [25, 42, 61, 80, 98, 117, 138, 142, 157]
  let rec go (fuel p : Nat) : List Nat :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if p ≥ 159 then [159]
      else if acqAt.contains p then acquireMap.map (· + p) ++ go fuel (p + 8)
      else if relAt.contains p then releaseMap.map (· + p) ++ go fuel (p + 1)
      else p :: go fuel (p + 1)
  go (159 + 1) 0

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "v" ||
                      x == "x" || x == "y" || x == "z"
    φ := fun p => phiTable.getD p 159 }

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap prog = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC prog = true := by decide +kernel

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
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  intro hb
  have hpc := refines_pc rmap he c
  have := phi_bad hb
  rw [hpc] at this
  exact one_lock_never_bad hr c this

/-- And none runs an emitted call on an untouched entry. -/
theorem one_lock_never_untouched_c {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) :
    ¬ atUntouchedC (s.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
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
