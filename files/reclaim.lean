-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq
import memory_management.page_alloc.share

set_option warningAsError true

namespace Files.Reclaim
open Model Model.Seq

/-- One ticket per dequeue, including a busy object or a failed recheck. -/
def budget : Nat := 8

def decideStep (c : Cond) : Stmt :=
  .ite c (.assign "r" (.lit 1)) (.assign "r" (.lit 0))

def scan := decideStep (.lt (.var "used") (.lit budget))

def isolate := decideStep (.and (.eq (.var "clean") (.lit 1))
  (.and (.eq (.var "busy") (.lit 0)) (.eq (.var "builders") (.lit 0))))

def recheck := decideStep (.and (.eq (.var "same") (.lit 1))
  (.eq (.var "clean") (.lit 1)))

def drop := decideStep (.and (.eq (.var "valid") (.lit 1))
  (.eq (.var "shared") (.add (.var "dropped") (.lit 1))))

def scanProg : List Instr := compile scan 0
def isolateProg : List Instr := compile isolate 0
def recheckProg : List Instr := compile recheck 0
def dropProg : List Instr := compile drop 0

theorem scan_correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id scan.size (fun _ x => x = l) scan
      (fun _ x => x "r" = if l "used" < budget then 1 else 0) := by
  apply Tr.wp
  intro _ _ h
  subst h
  simp [scan, decideStep, wp, Cond.eval, Expr.eval] <;> grind

theorem isolate_correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id isolate.size (fun _ x => x = l) isolate
      (fun _ x => x "r" = if l "clean" = 1 ∧ l "busy" = 0 ∧ l "builders" = 0 then 1 else 0) := by
  apply Tr.wp
  intro _ _ h
  subst h
  simp [isolate, decideStep, wp, Cond.eval, Expr.eval] <;> grind

theorem recheck_correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id recheck.size (fun _ x => x = l) recheck
      (fun _ x => x "r" = if l "same" = 1 ∧ l "clean" = 1 then 1 else 0) := by
  apply Tr.wp
  intro _ _ h
  subst h
  simp [recheck, decideStep, wp, Cond.eval, Expr.eval] <;> grind

theorem drop_correct (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id drop.size (fun _ x => x = l) drop
      (fun _ x => x "r" = if l "valid" = 1 ∧ l "shared" = l "dropped" + 1 then 1 else 0) := by
  apply Tr.wp
  intro _ _ h
  subst h
  simp [drop, decideStep, wp, Cond.eval, Expr.eval] <;> grind

inductive Scan : Nat → Nat → Prop where
  | start : Scan 0 0
  | visit {used freed} : Scan used freed → used < budget → (success : Bool) →
      Scan (used + 1) (freed + success.toNat)

theorem bounded {used freed} (h : Scan used freed) : freed ≤ used ∧ used ≤ budget := by
  induction h with
  | start => simp
  | visit _ _ success ih => cases success <;> simp <;> omega

open MM.Share in
/-- Read dropped first. Concurrent releases can only increase it before
    the shared load. With both local holds still live, equality excludes
    even a single other pin. Closed admission prevents new cache pins. -/
theorem last_reference {n : Nat} {s : Sys n} (h : Reach prog (init n) s)
    (x d extra : Nat) (hx : x ≠ 0) (live : s.g "live" x = 1)
    (holds : cpuSum s.cpu (H x) + B s.g x = 2 + extra)
    (mono : d ≤ s.g "dropped" x) (ok : s.g "shared" x = d + 1) :
    extra = 0 ∧ s.g "dropped" x = d := by
  have := count_refs h x hx
  omega

open MM.Share in
/-- With the result of the slot recheck and two ordered counter loads,
    the emitted drop branch requires both immutable identity and the
    absence of any other reference, also on the TSO projection. -/
theorem drop_safe {n : Nat} {t : SysT n} (h : ReachT prog (initT n) t)
    (x extra : Nat) (hx : x ≠ 0) (live : t.toSC.g "live" x = 1)
    (holds : cpuSum t.toSC.cpu (H x) + B t.toSC.g x = 2 + extra)
    (l : Loc) (id : Nat) (same clean : Prop) [Decidable same] [Decidable clean]
    (valid : l "valid" = if same ∧ clean then 1 else 0)
    (earlier : l "dropped" ≤ t.toSC.g "dropped" x)
    (now : l "shared" = t.toSC.g "shared" x) :
    Tr (fun _ _ => none) id drop.size (fun _ a => a = l) drop
      (fun _ a => a "r" = 0 ∨ (a "r" = 1 ∧ same ∧ clean ∧ extra = 0)) := by
  apply (drop_correct l id).post
  intro _ a result
  split at result
  · rename_i ok
    have alone := last_reference (ReachT_storeFree prog_storeFree h).1 x
      (l "dropped") extra hx live holds earlier (now.symm.trans ok.2)
    exact Or.inr ⟨result, by grind, by grind, alone.1⟩
  · exact Or.inl result

end Files.Reclaim
