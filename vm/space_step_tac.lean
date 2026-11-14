-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space

/-!
# vm/space_step_tac.lean

The closer of the step theorem's windows (vm/space_step_a.lean to
_f): a new rule for vm/space.lean's `sp_ok`, with the old state's
clauses cut to those in force at the pc once, before the goal is
split into its clauses. `sp_ok` as first written simplified all
eighty-three clauses again for each clause's goal (model/Cut.lean
says what that costs, and why a later `macro_rules` is the one
used; HACKING.md, "A closer over a per-pc structure"). The simp set
is `sp_ok`'s own, which already had the numeral simprocs, and what
closes a clause is the same list of alternatives, so `sp_close`,
`sp_local` and the `sp_branch` macros over it, and the windows'
cases, are as they were.

vm/space.lean keeps the first rule for its special steps; that
module is not edited (HACKING.md, "Staying out of each other's
way").
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical
open VM.Prot (permOfProt)

variable {n : Nat} {s : Sys n}

set_option hygiene false in
/-- `sp_ok`, the old clauses cut once before the split. -/
macro_rules
  | `(tactic| sp_ok $hp:ident) =>
  `(tactic| (have ⟨kpcMax, kdead, kcur, kme, kself, klS, kholds, krun, ksp, kheldInit, kheld3, kheldVal, kpteUnborn,
                   kownM, kownC, kcr3Val, kjoined0, kjoinedT, ktVal, ktOwn, kcr3T, ktCr3, kdead0, kdead1, kdeadVal,
                   kdeadCr3, kdesCr3, kopnZero,
                   kmapHeld, kmapI, kmapI4, kmapI32, kmapLo, kmapHi, kmapLo', kmapHi', kmapVa, kmapF, kmapE, kmapX, kmapW,
                   kunHeld0, kunVa, kunN, kunI, kunI4, kunIEnd, kunLo, kunHi, kunLo', kunHi', kunAll, kunRec, kunRec',
                   kunOpn, kunOpn', kunChain, kunChain', kunHead0, kunHead, kunHead', kunE, kunX, kunF,
                   kdead2, kpLive, kpVa, kpE, kpX, kpPr5, kpPr, kprotC, kpPrm0, kpOld0, kpOld1, kpOld2, kpOld3, kpOld4, kpOld5, kpOld6, kpWord1, kpWord2⟩ := hk
             simp only [$hp:ident, holdsL, inOp, upd_apply, Store.set_other, Store.set_def, String.reduceEq, ↓reduceIte,
                          ite_true, ite_false, true_and, and_true, false_and, and_false, false_or, or_false,
                          Nat.add_eq, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ne_eq,
                          true_implies, false_implies, imp_self, forall_const, not_true_eq_false,
                          not_false_eq_true, and_imp, pg, prevOf, Nat.add_one_ne_zero, Nat.succ_ne_zero,
                          Nat.add_sub_cancel] at *
             constructor <;>
               (try simp only [$hp:ident, holdsL, inOp, upd_apply, Store.set_other, Store.set_def, String.reduceEq, ↓reduceIte,
                          ite_true, ite_false, true_and, and_true, false_and, and_false, false_or, or_false,
                          Nat.add_eq, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ne_eq,
                          true_implies, false_implies, imp_self, forall_const, not_true_eq_false,
                          not_false_eq_true, and_imp, pg, prevOf, Nat.add_one_ne_zero, Nat.succ_ne_zero,
                          Nat.add_sub_cancel]) <;> intros <;>
               first | omega | assumption | apply mappedBelow_zero | apply clearedBelow_zero | apply recBelow_zero
                     | apply chainBelow_zero | (apply clearedFrom_four; omega) | (apply mappedFrom_four; omega)
                     | (apply choose_lt; omega)
                     | (apply kownM; omega) | (apply kownC; omega)
                     | (split <;> assumption) | (simp only [VM.Prot.Code] at * <;> omega)))

end VM.Space
