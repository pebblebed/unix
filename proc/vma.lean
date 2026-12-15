-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq
import proc.pager_model

set_option warningAsError true
namespace Proc.Vma
open Model Model.Seq Pager

/-- A sorted cursor passes a finished run, stops short in a hole,
    and distinguishes the start from an interior splice. -/
def classify : Stmt :=
  .ite (.lt (.var "p") (.var "lo")) (.assign "r" (.lit 0))
    (.ite (.lt (.var "p") (.var "hi"))
      (.ite (.eq (.var "lo") (.var "p")) (.assign "r" (.lit 1)) (.assign "r" (.lit 2)))
      (.assign "r" (.lit 3)))

def prog : List Instr := compile classify 0

def tag (lo hi p : Nat) : Nat :=
  if p < lo then 0 else if p < hi then (if lo = p then 1 else 2) else 3

theorem classify_tr (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id classify.size (fun _ x => x = l) classify
      (fun _ x => x "r" = tag (l "lo") (l "hi") (l "p")) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [classify, tag, wp, Cond.eval, Expr.eval]
    grind)

def seek (p : Nat) : Table → Option Area
  | [] => none
  | v :: vs => match tag v.lo v.hi p with
    | 0 => none
    | 3 => seek p vs
    | _ => some v

theorem lookup_eq {a b : Nat} {t : Table} (h : Fits a b t) (p : Nat) :
    seek p t = lookup p t := by
  induction t generalizing a with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨_,hi,_,hs⟩ := h
    by_cases l : p < v.lo
    · have e : lookup p vs = none := by
        cases he : lookup p vs with
        | none => rfl
        | some w => have := lookup_ok hs he; omega
      simp [seek, tag, l, lookup, Nat.not_le.mpr l, e]
    have le := Nat.le_of_not_lt l
    by_cases r : p < v.hi
    · by_cases eq : v.lo = p <;> simp [seek, tag, lookup, *, Nat.not_lt.mpr le]
    · simp [seek, tag, lookup, l, r, ih hs]

/-- A split needs an extra vnode pin exactly on a strict
    interior hit of the emitted cursor. -/
theorem cut_pin {a b p : Nat} {t : Table} (h : Fits a b t) (n : Nat) :
    (match seek p t with
      | none => 0
      | some v => if tag v.lo v.hi p = 2 ∧ v.vn = some n then 1 else 0) =
    Pager.get n p t := by
  rw [lookup_eq h]
  unfold Pager.get
  cases e : lookup p t with
  | none => rfl
  | some v =>
    obtain ⟨_,l,r,_⟩ := lookup_ok h e
    simp [tag, Nat.not_lt.mpr l, r]
    grind

theorem offset_safe {off a p b : Nat} (lo : a ≤ p) (hi : p < b)
    (size : off + (b - a) ≤ 2^63) : off + (p - a) < 2^63 := by omega

/-- Fork acquires one pin per copied record. An unpublished prefix
    can be drained regardless of which allocation failed. -/
theorem fork_pins (xs ys : Table) (node : Nat) :
    refs node (xs ++ ys) + refs node xs + refs node ys = 2 * refs node (xs ++ ys) := by
  rw [refs_join]
  omega

end Proc.Vma

namespace Decision.vma_access
open Model Model.Seq

def body : Stmt :=
  .ite (.and (.ne (.var "readable") (.lit 0))
        (.or (.eq (.var "need") (.lit 0)) (.ne (.var "writable") (.lit 0))))
    (.assign "r" (.lit 1)) (.assign "r" (.lit 0))

def prog : List Instr := compile body 0

theorem correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id body.size (fun _ x => x = l) body
      (fun _ x => x "r" = if l "readable" ≠ 0 ∧ (l "need" = 0 ∨ l "writable" ≠ 0) then 1 else 0) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [body, wp, Cond.eval, Expr.eval] <;> grind)

end Decision.vma_access
