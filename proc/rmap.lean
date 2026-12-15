-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq
import proc.rmap_model
import proc.mm

set_option warningAsError true

namespace Decision.rmap_current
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

end Decision.rmap_current

namespace Decision.rmap_pending
open Model Model.Seq

def body : Stmt :=
  .ite (.lt (.var "seen") (.var "epoch"))
    (.assign "r" (.lit 1)) (.assign "r" (.lit 0))

def prog : List Instr := compile body 0

theorem correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id body.size (fun _ x => x = l) body
      (fun _ x => x "r" = if l "seen" < l "epoch" then 1 else 0) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [body, wp, Cond.eval, Expr.eval] <;> grind)

end Decision.rmap_pending

namespace Decision.rmap_start
open Model Model.Seq

def body : Stmt :=
  .ite (.lt (.var "off") (.var "cut"))
    (.assign "r" (.var "cut")) (.assign "r" (.var "off"))

def prog : List Instr := compile body 0

theorem correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id body.size (fun _ x => x = l) body
      (fun _ x => x "r" = if l "off" < l "cut" then l "cut" else l "off") :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [body, wp, Cond.eval, Expr.eval] <;> grind)

end Decision.rmap_start

namespace Proc.Reverse
open Rmap

theorem publication {s : State} (reach : Reach s)
    (busy : s.phase = .sweep) : s.building = [] ∧
    (∀ x ∈ s.links, x.seen = true → x.entry = .absent) :=
  ⟨(fork_gate reach).1 (by simp [busy]), fun x hx h => coverage reach x hx (.inl h)⟩

theorem retire {s : State} (reach : Reach s) (h : s.phase = .sweep)
    (done : ∀ x ∈ s.links, x.seen = true) :
    s.frames = 1 + s.pins ∧ s.copies = 0 := by
  have r := Reach.next reach (Step.finish s h done)
  have k := swept r rfl
  have l := (conservation reach).1
  simp [h] at l
  simp at k
  omega

theorem unwind {s : State} (r : Reach s) (x : Link) (xs : List Link)
    (h : s.building = x :: xs) :
    Balanced {s with
      building := xs, nodes := s.nodes - 1,
      frames := s.frames - count .cached x.entry,
      copies := s.copies - count .copy x.entry} :=
  conservation (.next r (.abort s x xs h))

end Proc.Reverse

/-- info: 'Proc.Reverse.publication' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Proc.Reverse.publication
/-- info: 'Proc.Reverse.retire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proc.Reverse.retire
/-- info: 'Proc.Reverse.unwind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proc.Reverse.unwind

namespace Proc.Reverse
open Model Model.Seq

/-- Link two neighbours, including either end of a list. Insertion
    joins twice, removal once. The object lock protects both halves. -/
def joinLinks : Stmt :=
  .seq (.ite (.ne (.var "before") (.sym "NULL" 0))
          (.store (Ref.at "next" (.var "before")) (.var "after")) .skip)
       (.ite (.ne (.var "after") (.sym "NULL" 0))
          (.store (Ref.at "prev" (.var "after")) (.var "before")) .skip)

def joinProg : List Instr := compile joinLinks 0

theorem splice (g : Store) (a b id : Nat) :
    Tr (fun _ _ => none) id joinLinks.size
      (fun s l => s = g ∧ l "before" = a ∧ l "after" = b)
      joinLinks (fun s _ => ∀ field i, s field i =
        if field = "prev" ∧ i = b ∧ b ≠ 0 then a
        else if field = "next" ∧ i = a ∧ a ≠ 0 then b
        else g field i) :=
  Tr.wp (fun _ _ h => by
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [joinLinks, wp, Cond.eval, Expr.eval, Ref.eval, Ref.at, inB]
    grind)

end Proc.Reverse

namespace Proc.Reverse
open Model

/- The CAS in the emitted weak upgrade, including the failure
   observation used for the next attempt. The guard at PC 1
   skips the CAS on a zero observation. -/
def upgrade : Instr :=
  .cas "sn" (Ref.at "refs" (.var "mm")) (.var "ov") (.add (.var "ov") (.lit 1))

theorem upgrade_code :
    Proc.Mm.walkProg[1]? = some (.br (.ne (.var "ov") (.lit 0)) 10) ∧
    Proc.Mm.walkProg[4]? = some upgrade ∧
    Proc.Mm.walkProg[8]? = some (.assign "ov" (.var "sn")) := by decide

theorem upgrade_observed (g : Store) (c : Cpu) (n : Nat)
    (live : c.l "ov" ≠ 0) :
    let old := g "refs" (c.l "mm")
    let result := execInstr g c n upgrade
    result.2.l "sn" = old ∧
      (if old = c.l "ov" then
         old > 0 ∧ result.1 = g.set "refs" (c.l "mm") (old + 1)
       else result.1 = g) := by
  simp [upgrade, execInstr, Ref.eval, Ref.at, Expr.eval]
  split <;> simp_all <;> omega

theorem walker_refines {m : Rmap.Mm} (life : Rmap.Life m)
    (linked : 0 < m.links) (seen : Nat) (live : seen ≠ 0)
    (won : m.refs = seen) :
    Rmap.Life {m with refs := seen + 1, walkers := m.walkers + 1} := by
  apply Rmap.Life.get life linked
  simp [Rmap.tryGet, won, live]

end Proc.Reverse

namespace Proc.Reverse
open Rmap

/- At one revoked page a split with inherited visit state stutters.
   A merge may reset the retained page's visit when its neighbour
   still owes a visit. Joining two visited runs cannot do so. -/
theorem inherit_visit {s : State} (r : Reach s) (x : Link) (xs : List Link)
    (h : s.links = x :: xs) (other : Bool) :
    Reach {s with links := {x with seen := x.seen && other} :: xs} := by
  cases other
  · simpa using Reach.next r (Step.splitLink s x xs h)
  · simpa [← h] using r

/- A newly registered empty mapping during a sweep can start on
   the visited list. Its abstract history is a register followed
   immediately by a revoke with no translation or TLB debt. -/
theorem register_empty {s : State} (r : Reach s) (busy : s.phase = .sweep)
    (m : Nat) :
    Reach {s with links := ⟨m, .absent, true⟩ :: s.links, nodes := s.nodes + 1} := by
  have added := Reach.next r (Step.register s m)
  simpa [count] using Reach.next added
    (Step.revoke _ ⟨m, .absent, false⟩ s.links busy rfl)

/-- info: 'Proc.Reverse.inherit_visit' does not depend on any axioms -/
#guard_msgs in #print axioms Proc.Reverse.inherit_visit
/-- info: 'Proc.Reverse.register_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms Proc.Reverse.register_empty

end Proc.Reverse
