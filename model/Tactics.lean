-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem

/-!
# model/Tactics.lean

The mechanical parts of a step theorem, so a module writes only what
is specific to its protocol.

* `pc_cases e : n with hp` splits the goal into `e = 0`, ..., `e = n-1`
  and `n ≤ e`, each with the fact named `hp`, in that order.
  `pc_cases e : lo .. hi with hp` does the window `lo ≤ e < hi`, with
  `e < lo` first and `hi ≤ e` last, for step theorems proved in pieces.
* `step_simp hp progEq` rewrites `step prog s k v` at the pc named by
  `hp` into the explicit post-state record.
* `step_halted hp progEq` closes the off-the-end case: `n ≤ pc` means
  the CPU is halted and the state is unchanged.
* `forall_upd`, `exists_upd`, `pair_upd`, `local_other`: the four
  ways a per-CPU clause survives one CPU changing, without the
  `by_cases c = k` that every module used to write by hand.
* `range_closer [roles, ...]` closes, in a `constructor`ed per-pc
  structure, every clause whose pc range excludes the new pc: the
  frame half of a step that the closers used to re-prove clause by
  clause (PLAN.md, item 7d). What remains are the clauses the
  instruction can affect, proved by name.
-/

namespace Model

/-- A universally quantified per-CPU clause survives CPU `k` becoming
`c'` iff it holds of `c'`. -/
theorem forall_upd {n : Nat} {cpu : Fin n → Cpu} {k : Fin n} {c' : Cpu}
    {P : Fin n → Cpu → Prop} (h : ∀ c, P c (cpu c)) (hk : P k c') :
    ∀ c, P c (upd cpu k c' c) := by
  intro c; by_cases hck : c = k
  · subst hck; simpa [upd_apply] using hk
  · simpa [upd_apply, hck] using h c

/-- An existential per-CPU clause survives if its witness was not `k`,
or was `k` and `c'` still satisfies it. -/
theorem exists_upd {n : Nat} {cpu : Fin n → Cpu} {k : Fin n} {c' : Cpu}
    {P : Fin n → Cpu → Prop} (h : ∃ c, P c (cpu c))
    (hk : P k (cpu k) → P k c') :
    ∃ c, P c (upd cpu k c' c) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  by_cases hck : c = k
  · subst hck; simpa [upd_apply] using hk hc
  · simpa [upd_apply, hck] using hc

/-- A pairwise clause over distinct CPUs survives if it holds between
`c'` and every other CPU, both ways. -/
theorem pair_upd {n : Nat} {cpu : Fin n → Cpu} {k : Fin n} {c' : Cpu}
    {P : Fin n → Fin n → Cpu → Cpu → Prop}
    (h : ∀ a b, a ≠ b → P a b (cpu a) (cpu b))
    (hk1 : ∀ b, b ≠ k → P k b c' (cpu b))
    (hk2 : ∀ a, a ≠ k → P a k (cpu a) c') :
    ∀ a b, a ≠ b → P a b (upd cpu k c' a) (upd cpu k c' b) := by
  intro a b hab
  by_cases hak : a = k <;> by_cases hbk : b = k
  · exact absurd (hak.trans hbk.symm) hab
  · subst hak; simpa [upd_apply, hbk] using hk1 b hbk
  · subst hbk; simpa [upd_apply, hak] using hk2 a hak
  · simpa [upd_apply, hak, hbk] using h a b hab

/-- "At most one CPU satisfies Q" survives if, when `c'` satisfies Q,
no other CPU does. -/
theorem unique_upd {n : Nat} {cpu : Fin n → Cpu} {k : Fin n} {c' : Cpu} {Q : Cpu → Prop}
    (h : ∀ a b, Q (cpu a) → Q (cpu b) → a = b)
    (hk : Q c' → ∀ b, b ≠ k → ¬ Q (cpu b)) :
    ∀ a b, Q (upd cpu k c' a) → Q (upd cpu k c' b) → a = b := by
  intro a b ha hb
  by_cases hak : a = k <;> by_cases hbk : b = k
  · exact hak.trans hbk.symm
  · subst hak; simp [hbk] at ha hb; exact absurd hb (hk ha b hbk)
  · subst hbk; simp [hak] at ha hb; exact absurd ha (hk hb a hak)
  · simp [hak, hbk] at ha hb; exact h a b ha hb

/-- Any other CPU is untouched. -/
@[simp] theorem local_other {n : Nat} {cpu : Fin n → Cpu} {k c : Fin n} {c' : Cpu}
    (h : c ≠ k) : upd cpu k c' c = cpu c := by simp [h]

/-- `pc_cases e : n with hp` -/
macro "pc_cases " e:term " : " n:num " with " h:ident : tactic => do
  let k := n.getNat
  let mut disj : Lean.TSyntax `term ← `($n:num ≤ $e)
  for i in (List.range k).reverse do
    disj ← `($e = $(Lean.quote i) ∨ $disj)
  `(tactic| (have pc_disj : $disj := by omega
             iterate $n (all_goals try (rcases pc_disj with $h:ident | pc_disj))
             all_goals try (have $h := pc_disj; clear pc_disj)))

/-- `pc_cases e : lo .. hi with hp`: the window `lo ≤ e < hi`, one goal
per pc, after a first goal `e < lo` and before a last goal `hi ≤ e`
(close them with `omega` from the window's bounds). Lets a step theorem
be split into windows, each a theorem of its own, so one window's
proof is what Lean holds in memory at a time. -/
macro "pc_cases " e:term " : " lo:num " .. " hi:num " with " h:ident : tactic => do
  let a := lo.getNat
  let b := hi.getNat
  let mut disj : Lean.TSyntax `term ← `($hi:num ≤ $e)
  for i in (List.range (b - a)).reverse do
    disj ← `($e = $(Lean.quote (a + i)) ∨ $disj)
  disj ← `($e < $lo:num ∨ $disj)
  let cnt := Lean.Syntax.mkNumLit (toString (b - a + 1))
  `(tactic| (have pc_disj : $disj := by omega
             iterate $cnt (all_goals try (rcases pc_disj with $h:ident | pc_disj))
             all_goals try (have $h := pc_disj; clear pc_disj)))

/-- `step_simp hp progEq [with [extra, ...]]`: rewrite `step prog s k v`
at the pc `hp` names into the explicit post-state. `extra` is for the
module's own reference abbreviations (`stateOf` and the like). -/
syntax "step_simp " ident ident (" with " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| step_simp $hp:ident $pe:ident) =>
    `(tactic| simp only [step, $pe:ident, $hp:ident, List.getElem?_cons_succ,
                         List.getElem?_cons_zero, execInstr, Expr.eval, Cond.eval,
                         Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar, Ref.scalar_name,
                         Ref.eval_at, Ref.at_name])
  | `(tactic| step_simp $hp:ident $pe:ident with [$ls,*]) =>
    `(tactic| simp only [step, $pe:ident, $hp:ident, List.getElem?_cons_succ,
                         List.getElem?_cons_zero, execInstr, Expr.eval, Cond.eval,
                         Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar, Ref.scalar_name,
                         Ref.eval_at, Ref.at_name, $ls,*])

/-- `step_halted prog progEq h e`: pc `e` is off the end of `prog`, so
the step is the identity; `h` is the invariant on `s`. -/
macro "step_halted " prog:ident progEq:ident h:ident e:term : tactic =>
  `(tactic| (have hnone : ($prog)[$e]? = none := by
               rw [$progEq:ident]; apply List.getElem?_eq_none; simp; omega
             simp only [step, hnone]; exact $h))

/-- `range_closer [defs, ...]`: after `constructor` on a per-pc
structure, discharge every clause whose hypothesis is a pc range the
new pc is outside of. `defs` are the module's role predicates, unfolded
so that `omega` sees the ranges. A clause that survives is one the pc
is inside; prove it by `case name => ...`. -/
macro "range_closer " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| all_goals (try (intro hh; (try simp only [$ls,*] at hh) <;> omega)))

end Model
