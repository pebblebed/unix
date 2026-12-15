-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.vma

set_option warningAsError true
namespace Proc.PagerDecision
open Model Model.Seq Pager

/-- The validated record and empty slot take precedence over all
    observations made while the locks were down. -/
def decideFill : Stmt :=
  .ite (.eq (.var "current") (.lit 0)) (.assign "r" (.lit 0))
    (.ite (.eq (.var "data") (.lit 0)) (.assign "r" (.lit 2)) (.assign "r" (.lit 1)))

def prog : List Instr := compile decideFill 0

def code : Result → Nat
  | .retry => 0
  | .publish => 1
  | .bus => 2

theorem resolve_tr (w : World) (p : Nat) (t : Ticket) (sz id : Nat) :
    Tr (fun _ _ => none) id decideFill.size
      (fun _ l => (l "current" ≠ 0 ↔ Current w p t) ∧ (l "data" ≠ 0 ↔ filePage p t < sz))
      decideFill (fun _ l => l "r" = code (result w p t sz)) :=
  Tr.wp (fun _ l h => by
    simp [decideFill, wp, Cond.eval, Expr.eval, result, ← h.1, ← h.2]
    by_cases a : l "current" = 0 <;> by_cases b : l "data" = 0 <;> simp [a,b,code])

theorem stale {w : World} {p : Nat} {t : Ticket} (sz : Nat)
    (lost : lookup p w.table ≠ some t.v ∨ w.pte ≠ none) :
    code (result w p t sz) = 0 := by
  have h : ¬ Current w p t := fun c => lost.elim (· c.1) (· c.2.2.2)
  simp [result,h,code]

/-- Treat a failed read as an empty extent for the decision.
    Even an error from the backing store must lose to a replacement.
    On every non-publishing path the model returns both resources. -/
theorem finish {p i sz : Nat} {m : State} {t : Ticket} {ok : Bool}
    (ready : (m.jobs i).phase = .ready t ok sz) :
    let answer := code (result m.w p t (if ok then sz else 0))
    (answer = 1 → Current m.w p t ∧ ok = true ∧ filePage p t < sz ∧
      ∃ z, Step p m i .install z) ∧
    (answer ≠ 1 → ∃ z, Step p m i .discard z ∧ z.w = m.w ∧
      (z.jobs i).puts = (m.jobs i).puts + 1 ∧
      (z.jobs i).freed = (m.jobs i).freed + 1 ∧ (z.jobs i).phase = .done) := by
  have publish : code (result m.w p t (if ok then sz else 0)) = 1 ↔
      ok = true ∧ filePage p t < sz ∧ Current m.w p t := by
    cases ok <;> by_cases v : Current m.w p t <;>
      by_cases d : filePage p t < sz <;> simp [result, v, d, code]
  constructor
  · intro h
    obtain ⟨e,d,v⟩ := publish.mp h
    subst ok
    exact ⟨v,rfl,d,_,.install t sz ready d v⟩
  · intro h
    have act := Step.discard (p := p) t ok sz ready (fun win => h (publish.mpr win))
    exact ⟨_,act,discard_clean act⟩

end Proc.PagerDecision

namespace Decision.pager_cacheable
open Model Model.Seq

def body : Stmt :=
  .ite (.and (.ne (.var "extent") (.lit 0)) (.eq (.var "clipped") (.lit 0)))
    (.assign "r" (.lit 1)) (.assign "r" (.lit 0))

def prog : List Instr := compile body 0

theorem correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id body.size (fun _ x => x = l) body
      (fun _ x => x "r" = if l "extent" ≠ 0 ∧ l "clipped" = 0 then 1 else 0) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [body, wp, Cond.eval, Expr.eval] <;> grind)

end Decision.pager_cacheable
