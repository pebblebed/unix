-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_calls

/-!
# proc/mm_calls_two.lean

Two mm locks on one space, the kernel before m6 (PLAN.md): of
proc/mm_calls.lean's `progTwo`, whose mm lock is a group's, on two
CPUs, two reachable states, each by a run written out and checked
by the kernel's evaluator.
* `two_locks_bad`: CPU 0 at `space_bad_protect`, the panic m3b
  found by reading (`sched`).
* `two_locks_untouched`: CPU 0 where `space_protect` is run on an
  untouched entry (`schedUntouched`): the fault traced on main
  (m6, "THE THIRD FAULT"), and vm/space_trim_sim.py's `directed`.
-/

set_option warningAsError true

namespace Proc.MmCalls
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n m : Nat} {s : Sys n}

/-! ## Two mm locks on one space: the kernel before m6 -/

/-- A run: the CPUs and the environment's values, first step first. -/
def run (p : List Instr) (s : Sys m) : List (Fin m × Nat) → Sys m
  | [] => s
  | (i, v) :: rest => run p (step p s i v) rest

theorem reach_run {p : List Instr} {s0 s : Sys m} (h : Reach p s0 s) (l : List (Fin m × Nat)) :
    Reach p s0 (run p s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (Reach.next a.1 a.2 h)

/-- CPU 0, of one group, maps page 0, touches it and looks it up for
a protect; CPU 1, of the other group and under the other lock, unmaps
it; CPU 0's vm call finds it none. -/
def sched : List (Fin 2 × Nat) :=
  List.replicate 42 ((0 : Fin 2), 0) ++
  [((0 : Fin 2), 4)] ++
  List.replicate 16 ((0 : Fin 2), 0) ++
  [((0 : Fin 2), 2)] ++
  List.replicate 33 ((0 : Fin 2), 0) ++
  List.replicate 3 ((1 : Fin 2), 0) ++
  [((1 : Fin 2), 1)] ++
  List.replicate 40 ((1 : Fin 2), 0) ++
  List.replicate 9 ((0 : Fin 2), 0)
/-- The same, and CPU 1 maps the page again before CPU 0's vm call,
which finds it untouched: the schedule of vm/space_trim_sim.py's
`directed`, and of main's kernel before m6. -/
def schedUntouched : List (Fin 2 × Nat) :=
  List.replicate 42 ((0 : Fin 2), 0) ++
  [((0 : Fin 2), 4)] ++
  List.replicate 16 ((0 : Fin 2), 0) ++
  [((0 : Fin 2), 2)] ++
  List.replicate 33 ((0 : Fin 2), 0) ++
  List.replicate 3 ((1 : Fin 2), 0) ++
  [((1 : Fin 2), 1)] ++
  List.replicate 79 ((1 : Fin 2), 0) ++
  List.replicate 10 ((0 : Fin 2), 0)
set_option maxRecDepth 100000 in
theorem sched_bad : ((run progTwo (init 2) sched).cpu 0).pc = 111 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sched_untouched : ((run progTwo (init 2) schedUntouched).cpu 0).pc = 114 := by decide +kernel

/-- With a lock a group, two groups on one space reach the panic. -/
theorem two_locks_bad : ∃ s : Sys 2, Reach progTwo (init 2) s ∧ atBad (s.cpu 0) :=
  ⟨_, reach_run Reach.refl sched, Or.inr (Or.inr sched_bad)⟩

/-- With a lock a group, `space_protect` is run on an untouched entry. -/
theorem two_locks_untouched : ∃ s : Sys 2, Reach progTwo (init 2) s ∧ atUntouched (s.cpu 0) :=
  ⟨_, reach_run Reach.refl schedUntouched, Or.inr sched_untouched⟩

/-- info: 'Proc.MmCalls.two_locks_bad' depends on axioms: [propext] -/
#guard_msgs in #print axioms two_locks_bad
/-- info: 'Proc.MmCalls.two_locks_untouched' depends on axioms: [propext] -/
#guard_msgs in #print axioms two_locks_untouched

end Proc.MmCalls
