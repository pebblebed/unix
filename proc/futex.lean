-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq
import proc.rmap_model

set_option warningAsError true

namespace Decision.futex_domain
open Model Model.Seq

def body : Stmt :=
  .ite (.eq (.var "shared") (.lit 0))
    (.assign "r" (.var "space")) (.assign "r" (.var "obj"))

def prog : List Instr := compile body 0

theorem correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id body.size (fun _ x => x = l) body
      (fun _ x => x "r" = if l "shared" = 0 then l "space" else l "obj") :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [body, wp, Cond.eval, Expr.eval] <;> grind)

end Decision.futex_domain

namespace Decision.futex_offset
open Model Model.Seq

def body : Stmt :=
  .ite (.eq (.var "shared") (.lit 0))
    (.assign "r" (.var "addr")) (.assign "r" (.add (.var "off") (.sub (.var "addr") (.var "base"))))

def prog : List Instr := compile body 0

theorem correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id body.size (fun _ x => x = l) body
      (fun _ x => x "r" = if l "shared" = 0 then l "addr" else (l "off" + (l "addr" - l "base"))) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [body, wp, Cond.eval, Expr.eval] <;> grind)

end Decision.futex_offset

namespace Proc.Futex
open Rmap

def resolved (v : Mapping) (p : Bool) (x : Nat) :=
  let shared := !p && v.shared
  (if shared then 2*v.obj+1 else v.spaceId,
   if shared then v.off + (x - v.va) else x)

theorem refines (v : Mapping) (p : Bool) (x : Nat) :
    resolved v p x = key v p x := by
  cases p <;> cases h : v.shared <;> simp [resolved, key, h]

theorem alias (a b : Mapping) (x y : Nat)
    (ha : a.shared = true) (hb : b.shared = true) (obj : a.obj = b.obj)
    (off : a.off + (x - a.va) = b.off + (y - b.va)) :
    resolved a false x = resolved b false y := by
  simpa only [refines] using shared_key a b x y ha hb obj off
end Proc.Futex

/-- info: 'Proc.Futex.alias' depends on axioms: [propext] -/
#guard_msgs in #print axioms Proc.Futex.alias
