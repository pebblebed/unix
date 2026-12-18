-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

set_option warningAsError true

namespace Decision.cache_action
open Model Model.Seq

def body : Stmt :=
  .ite (.eq (.var "hit") (.lit 0))
    (.assign "r" (.var "shared")) (.assign "r" (.lit 2))

def prog : List Instr := compile body 0

theorem correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id body.size (fun _ x => x = l) body
      (fun _ x => x "r" = if l "hit" = 0 then l "shared" else 2) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [body, wp, Cond.eval, Expr.eval] <;> grind)

end Decision.cache_action

namespace Decision.cache_detach
open Model Model.Seq

def body : Stmt :=
  .ite (.lt (.var "index") (.var "first"))
    (.assign "r" (.lit 0)) (.assign "r" (.lit 1))

def prog : List Instr := compile body 0

theorem correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id body.size (fun _ x => x = l) body
      (fun _ x => x "r" = if l "index" < l "first" then 0 else 1) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [body, wp, Cond.eval, Expr.eval] <;> grind)

end Decision.cache_detach

namespace Decision.cache_publish
open Model Model.Seq

def body : Stmt :=
  .ite (.and (.eq (.var "saved") (.var "epoch")) (.eq (.var "busy") (.lit 0)))
    (.assign "r" (.lit 1)) (.assign "r" (.lit 0))

def prog : List Instr := compile body 0

theorem correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id body.size (fun _ x => x = l) body
      (fun _ x => x "r" = if l "saved" = l "epoch" ∧ l "busy" = 0 then 1 else 0) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [body, wp, Cond.eval, Expr.eval] <;> grind)

end Decision.cache_publish

namespace Files.Cache

theorem unique_slot (a b : Nat) (hi : a / 512 = b / 512)
    (lo : a % 512 = b % 512) : a = b := by omega

/-- A transfer to the detached list preserves the charge until
    the sweep finishes. A failed fill returns its reservation. -/
inductive Ledger : Nat → Nat → Nat → Nat → Prop where
  | empty (n) : Ledger n n 0 0
  | publish {n r s d} : Ledger n (r+1) s d → Ledger n r (s+1) d
  | detach {n r s d} : Ledger n r (s+1) d → Ledger n r s (d+1)
  | refund {n r s d} : Ledger n r s (d+1) → Ledger n (r+1) s d

theorem balance {n r s d : Nat} (h : Ledger n r s d) :
    r + s + d = n := by induction h <;> omega

/-- info: 'Files.Cache.unique_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unique_slot
/-- info: 'Files.Cache.balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms balance
end Files.Cache
