-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# model/Cut.lean

The closer of a step theorem over a per-pc structure (a `CpuOK` of N
clauses, each `range of the pc → fact`), without the square.

The closers written first took the old state's structure apart,
split the new state's into its N goals and gave each goal every old
clause, unreduced: N goals, each with a `simp ... at *` or a
`simp_all` over N hypotheses that still read `2 ≤ 5 ∧ 5 ≤ 5 → ...`.
A pc cost seconds whatever its instruction was (scheduler/loop.lean,
N = 57: four to eight; PLAN.md, X6's diagnosis).

`cut_clauses [pc fact, definitions, ...]` does the reduction once:

* the hypotheses, before the split: one `simp only` with the pc, the
  definitions that hide a range, the numeral simprocs and the
  propositional units. A clause out of force at the pc becomes
  `True` and is dropped; one in force becomes its plain fact;
* `constructor`;
* each clause's goal alone: its range, read at the new pc, is
  decided by the same set, so a clause out of force there is closed
  and the others are left as `fact`, with the range's remainder (a
  test of a local) introduced.

What follows it is the module's own last step, on a dozen plain
facts: `cut_clauses [...] <;> simp_all <;> omega`. `cut_clauses2`
introduces up to two antecedents, for structures with clauses of
the form `range → condition → fact`.

`cut_simp [...] (at ...)?` is the `simp only` alone, for a closer
with a shape of its own.

Where the closer is a macro of a module that is not to be edited
(vm/space.lean's `sp_ok`), or that much else imports, the step
module gives the macro a new rule: a `macro_rules` for the same
syntax is tried before the older one, so every macro built on the
closer, and every case as it is written, takes the new one from
there on (vm/space_step_tac.lean, concurrency/turnstile_step.lean,
vm/cow_step.lean).

The first simp lemma must be there (the pc's equation): the macro
writes the list with the module's lemmas first.
-/

namespace Model

open Lean.Parser.Tactic in
/-- `simp only` with the module's lemmas, the numeral simprocs that
decide a range at a numeral pc, and the propositional units. -/
syntax "cut_simp " "[" simpLemma,* "]" (location)? : tactic

macro_rules
  | `(tactic| cut_simp [$ls,*] $[$loc]?) =>
    `(tactic| simp only [$ls,*, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                         false_and, and_false, true_or, or_true, false_or, or_false,
                         true_implies, false_implies, implies_true, not_true_eq_false,
                         not_false_eq_true, ↓reduceIte, ite_true, ite_false] $[$loc]?)

open Lean.Parser.Tactic in
/-- The old clauses cut once, the split, each clause's goal alone
with its antecedent introduced. -/
macro "cut_clauses " "[" ls:simpLemma,* "]" : tactic =>
  `(tactic| (cut_simp [$ls,*] at *
             constructor <;>
               (first
                | (intro hh
                   try cut_simp [$ls,*] at hh ⊢)
                | (try cut_simp [$ls,*]))))

open Lean.Parser.Tactic in
/-- `cut_clauses` with up to two antecedents introduced. -/
macro "cut_clauses2 " "[" ls:simpLemma,* "]" : tactic =>
  `(tactic| (cut_simp [$ls,*] at *
             constructor <;>
               (first
                | (intro hh
                   first
                   | (intro hh2
                      try cut_simp [$ls,*] at hh hh2 ⊢)
                   | (try cut_simp [$ls,*] at hh ⊢))
                | (try cut_simp [$ls,*]))))

end Model
