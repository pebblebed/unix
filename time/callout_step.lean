-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_inv

/-!
# time/callout_step.lean

The callouts' step theorem, its tools: the frame lemma for an
instruction that writes no memory (`Inv.local`), two consequences of
the lock (`Inv.no_pop`, `Inv.on_list`), and the closers the
per-instruction cases use. `cl_local hp` and `cl_br hp` prove the step
at a memory-free instruction (a branch splits first); `cl_olocal` and
`cl_obr` do the same and leave what they could not close, with CPU
`k`'s facts in the context under their clause names.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-- A step that writes no memory and changes CPU `k` alone: the
invariant stands if the new CPU has its own facts and no new role but
those it already had. -/
theorem Inv.local {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id)
    (hcpu : CpuOK s.g Q c')
    (hlk : LockCpu (s.g "cl_owner" (lq c')) (s.g "cl_next" (lq c')) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ lq c' = lq (s.cpu k))
    (hpop : ∀ x, popped c' x → popped (s.cpu k) x)
    (hoff : ∀ x, offWin (s.cpu k) x → offWin c' x)
    (hact : ∀ x, acting c' x ↔ acting (s.cpu k) x)
    (hset : ∀ x, setting c' x → c'.pc ≤ 117 → setting (s.cpu k) x ∧ (s.cpu k).pc ≤ 117)
    (hcan : ∀ x, cancelling c' x → cancelDone c' →
      (cancelling (s.cpu k) x ∧ cancelDone (s.cpu k)) ∨
      (s.g "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x))
    (hprev : prevWin (s.cpu k) →
      (prevWin c' ∧ lq c' = lq (s.cpu k)) ∨ PrevOK s.g 0 (Q (lq (s.cpu k))))
    (hscan : scanAt (s.cpu k) → scanAt c')
    (hleave : ∀ x, leaving (s.cpu k) x → leaving c' x) :
    Inv ({ s with cpu := upd s.cpu k c' } : Sys n) Q := by
  have hpop' : ∀ j x, popped (upd s.cpu k c' j) x → popped (s.cpu j) x := by
    intro j x hj
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj; exact hpop x hj
    · simpa [upd_ne _ _ _ _ hjk] using hj
  have hact' : ∀ j x, acting (upd s.cpu k c' j) x ↔ acting (s.cpu j) x := by
    intro j x
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hact x
    · simp [upd_ne _ _ _ _ hjk]
  refine
    { ids := fun c => ?_, lock := ?_, cpu := fun c => ?_, chain := h.chain, nodup := h.nodup,
      mem := h.mem, armedOn := fun x hx => ?_, armed01 := h.armed01,
      prev := fun q => ?_, scanG := fun q hq => ?_, minLe := h.minLe,
      claim := fun x => ?_, claimU := fun a b x ha hb => ?_, cown := h.cown,
      free := fun x hx => ?_, setFresh := fun j x hj hp => ?_, cancDone := fun j x hj hd => ?_ }
  · show (upd s.cpu k c' c).id = c.val
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; rw [hid]; exact h.ids c
    · simp only [upd_ne _ _ _ _ hck]; exact h.ids c
  · exact h.lock.local k c' s.g (fun _ => rfl) (fun _ => rfl) hlk hhold
  · show CpuOK s.g Q (upd s.cpu k c' c)
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hcpu
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c
  · rcases h.armedOn x hx with hq | ⟨j, hj⟩
    · exact Or.inl hq
    · refine Or.inr ⟨j, ?_⟩
      show offWin (upd s.cpu k c' j) x
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same]; exact hoff x hj
      · simpa [upd_ne _ _ _ _ hjk] using hj
  · rcases h.prev q with hq | ⟨j, hj, hjq⟩
    · exact Or.inl hq
    · by_cases hjk : j = k
      · subst hjk
        rcases hprev hj with ⟨h1, h2⟩ | h1
        · exact Or.inr ⟨j, by simp only [upd_same]; exact ⟨h1, h2.trans hjq⟩⟩
        · exact Or.inl (hjq ▸ h1)
      · exact Or.inr ⟨j, by simpa [upd_ne _ _ _ _ hjk] using ⟨hj, hjq⟩⟩
  · have hq' : ∀ j, scanAt (s.cpu j) → (s.cpu j).id ≠ q := by
      intro j hj
      have := hq j
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same] at this; rw [← hid]; exact this (hscan hj)
      · simp only [upd_ne _ _ _ _ hjk] at this; exact this hj
    obtain ⟨A, B, hc, hA⟩ := h.scanG q hq'
    refine ⟨A, B, hc, fun a ha => ?_⟩
    rcases hA a ha with h1 | ⟨j, hj⟩
    · exact Or.inl h1
    · refine Or.inr ⟨j, ?_⟩
      show leaving (upd s.cpu k c' j) a
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same]; exact hleave a hj
      · simpa [upd_ne _ _ _ _ hjk] using hj
  · show s.g "cown" x = 2 ↔ ∃ j, acting (upd s.cpu k c' j) x
    rw [h.claim x]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, (hact' j x).2 hj⟩, fun ⟨j, hj⟩ => ⟨j, (hact' j x).1 hj⟩⟩
  · exact h.claimU a b x ((hact' a x).1 ha) ((hact' b x).1 hb)
  · exact ⟨(h.free x hx).1, fun j hj => (h.free x hx).2 j (hpop' j x hj)⟩
  · have hj' : setting (upd s.cpu k c' j) x := hj
    have hp' : (upd s.cpu k c' j).pc ≤ 117 := hp
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj' hp'
      obtain ⟨h1, h2⟩ := hset x hj' hp'
      exact ⟨(h.setFresh j x h1 h2).1, fun i hi => (h.setFresh j x h1 h2).2 i (hpop' i x hi)⟩
    · simp only [upd_ne _ _ _ _ hjk] at hj' hp'
      exact ⟨(h.setFresh j x hj' hp').1, fun i hi => (h.setFresh j x hj' hp').2 i (hpop' i x hi)⟩
  · have hj' : cancelling (upd s.cpu k c' j) x := hj
    have hd' : cancelDone (upd s.cpu k c' j) := hd
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj' hd'
      rcases hcan x hj' hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(h.cancDone j x h1 h2).1, fun i hi => (h.cancDone j x h1 h2).2 i (hpop' i x hi)⟩
      · exact ⟨h1, fun i hi => h2 i (hpop' i x hi)⟩
    · simp only [upd_ne _ _ _ _ hjk] at hj' hd'
      exact ⟨(h.cancDone j x hj' hd').1, fun i hi => (h.cancDone j x hj' hd').2 i (hpop' i x hi)⟩

/-- A timer thread that has popped a callout still armed is inside
the section of its own list's lock. -/
theorem Inv.pop_crit {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) (hat : popAt (s.cpu j))
    (hpc : (s.cpu j).pc ≤ 61) :
    inCrit (s.cpu j) ∧ lq (s.cpu j) = s.g "ccpu" ((s.cpu j).l "rc") := by
  have hpj := (h.cpu j).pop hat
  have hin : 55 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 61 := by unfold popAt at hat; omega
  have hme := (h.cpu j).me (Or.inl ⟨by omega, by omega⟩)
  exact ⟨Or.inl ⟨by omega, by omega⟩, by rw [lq_me (Or.inl (by omega)), hme, hpj.2.1]⟩

/-- A CPU inside the section of an armed `x`'s lock that has not popped
`x`: nobody has. A popped callout is disarmed from the store on, and
before the store its timer thread is inside the same section. -/
theorem Inv.no_pop {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (x : Nat) (hc : inCrit (s.cpu k))
    (hq : lq (s.cpu k) = s.g "ccpu" x) (harm : s.g "armed" x = 1) (hk : ¬ popped (s.cpu k) x) :
    ∀ j, ¬ popped (s.cpu j) x := by
  intro j hj
  obtain ⟨hrc, hat⟩ := hj
  have hpj := (h.cpu j).pop hat
  have h60 : (s.cpu j).pc ≤ 60 := by
    by_cases h60 : (s.cpu j).pc ≤ 60
    · exact h60
    · have := hpj.2.2.2 (by omega); rw [hrc] at this; omega
  obtain ⟨hcj, hqj⟩ := h.pop_crit j hat (by omega)
  have : k = j := h.lock.mutex k j hc hcj (by rw [hq, hqj, hrc])
  subst this; exact hk ⟨hrc, hat⟩

/-- A CPU inside the section of a disarmed `x`'s lock, with `crun` of
that list's CPU not naming `x`: nobody has popped `x`. From its
exchange on a timer thread's `crun` names what it popped; before the
exchange it is inside the same section. This is what a cancel that
finds its callout disarmed reads (PLAN.md, X12a (i)). -/
theorem Inv.no_run {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (x : Nat) (hc : inCrit (s.cpu k))
    (hq : lq (s.cpu k) = s.g "ccpu" x) (hrun : s.g "crun" (s.g "ccpu" x) ≠ x)
    (hk : ¬ popped (s.cpu k) x) : ∀ j, ¬ popped (s.cpu j) x := by
  intro j hj
  obtain ⟨hrc, hat⟩ := hj
  have hpj := (h.cpu j).pop hat
  by_cases hin : (s.cpu j).pc ≤ 61
  · obtain ⟨hcj, hqj⟩ := h.pop_crit j hat hin
    have : k = j := h.lock.mutex k j hc hcj (by rw [hq, hqj, hrc])
    subst this; exact hk ⟨hrc, hat⟩
  · have := (h.cpu j).run hat (by omega)
    rw [← hrc, hpj.2.1, this] at hrun; exact hrun rfl

/-- The owner's actor inside the section of an armed callout's lock,
outside its own window: the callout is on its list. -/
theorem Inv.on_list {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (x : Nat) (ha : acting (s.cpu k) x)
    (hc : inCrit (s.cpu k)) (hq : lq (s.cpu k) = s.g "ccpu" x) (harm : s.g "armed" x = 1)
    (hoff : ¬ offWin (s.cpu k) x) (hpop : ¬ popped (s.cpu k) x) : x ∈ Q (s.g "ccpu" x) := by
  rcases h.armedOn x harm with h1 | ⟨j, hj⟩
  · exact h1
  · exfalso
    by_cases hjk : j = k
    · subst hjk; exact hoff hj
    · rcases hj with ⟨hpc, hrc⟩ | ⟨hpc, hco⟩ | ⟨hpc, hco⟩
      · exact h.no_pop k x hc hq harm hpop j ⟨hrc, by unfold popAt; omega⟩
      · exact hjk (h.claimU j k x (Or.inr ⟨hco, Or.inr (by omega)⟩) ha)
      · exact hjk (h.claimU j k x (Or.inl ⟨hco, Or.inr (by omega)⟩) ha)

/-- Inside a lock's section and not in a window oneself: the list's
back links are right. -/
theorem Inv.prev_ok {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (hc : inCrit (s.cpu k))
    (hw : ¬ prevWin (s.cpu k)) : PrevOK s.g 0 (Q (lq (s.cpu k))) := by
  rcases h.prev (lq (s.cpu k)) with h1 | ⟨j, hj, hjq⟩
  · exact h1
  · have hcj : inCrit (s.cpu j) := by unfold prevWin at hj; unfold inCrit; omega
    have : k = j := h.lock.mutex k j hc hcj hjq.symm
    subst this; exact absurd hj hw

/-- A CPU with its `me` its own index, inside its section: no other
CPU is scanning its list, and none is about to unlink from it. -/
theorem Inv.scan_ok {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (hc : inCrit (s.cpu k))
    (hs : ¬ scanAt (s.cpu k)) (hl : ∀ x, ¬ leaving (s.cpu k) x) :
    ∃ A B, Cut (Q (lq (s.cpu k))) (s.g "cscan" (lq (s.cpu k))) A B ∧
      ∀ a ∈ A, HintOK s.g (lq (s.cpu k)) a := by
  have hno : ∀ j, scanAt (s.cpu j) → (s.cpu j).id ≠ lq (s.cpu k) := by
    intro j hj he
    have hcj : inCrit (s.cpu j) := by unfold scanAt at hj; unfold inCrit; omega
    have hme := (h.cpu j).me (Or.inl ⟨by unfold scanAt at hj; omega, by unfold scanAt at hj; omega⟩)
    have hlq : lq (s.cpu j) = (s.cpu j).id := (lq_me (Or.inl (by unfold scanAt at hj; omega))).trans hme
    have : k = j := h.lock.mutex k j hc hcj (by rw [hlq, he])
    subst this; exact hs hj
  obtain ⟨A, B, hcut, hA⟩ := h.scanG _ hno
  refine ⟨A, B, hcut, fun a ha => ?_⟩
  rcases hA a ha with h1 | ⟨j, hj⟩
  · exact h1
  · exfalso
    have hcj : inCrit (s.cpu j) := by unfold leaving at hj; unfold inCrit; omega
    by_cases hjk : j = k
    · subst hjk; exact hl a hj
    · -- `a` is on this list, and `j` holds the lock of the list `a` is on
      have ha' : a ∈ Q (lq (s.cpu k)) := by rw [hcut.1]; exact List.mem_append_left _ ha
      have hcpu := (h.mem _ a ha').2
      have hjq : lq (s.cpu j) = s.g "ccpu" a := by
        rcases hj with ⟨hpc, hrc⟩ | ⟨hpc, hco⟩
        · have hme := (h.cpu j).me (Or.inl ⟨by omega, by omega⟩)
          have hon := (h.cpu j).rcOn (by omega)
          rw [lq_me (Or.inl (by omega)), hme, ← hrc, (h.mem _ _ hon).2]
        · rw [lq_cc (by omega) (by omega), (h.cpu j).cCc ⟨by omega, by omega⟩, hco]
      exact hjk (h.lock.mutex j k hcj hc (by rw [hjq, hcpu]))

/-! ## The closers -/

theorem progL_eq' : prog = progL := prog_eq

theorem ite_cond (b : Bool) (x y : Nat) : (if b = true then x else y) = cond b x y := by
  cases b <;> rfl
theorem cond_cases {b : Bool} {x y p : Nat} (h : cond b x y = p) :
    (b = true ∧ p = x) ∨ (b = false ∧ p = y) := by
  cases b <;> simp_all

set_option hygiene false in
macro "cl_roles " hp:ident : tactic =>
  `(tactic| (intro x
             simp only [popped, popAt, offWin, acting, setting, cancelling, cancelDone, holding, lq, prevWin,
               scanAt, leaving,
               $hp:ident, upd_apply, String.reduceEq, ite_true, ite_false, Nat.reduceLeDiff,
               Nat.reduceEqDiff, true_and, and_true, false_and, and_false, or_false, false_or,
               true_or, or_true, false_implies, implies_true, not_false_eq_true, not_true_eq_false,
               iff_self, and_self, or_self, Nat.reduceAdd, reduceCtorEq, false_iff, iff_false,
               not_and, not_or, Nat.succ_ne_self, ne_eq, Nat.reduceBEq]
             try first | omega | (simp_all; done) | (intros; simp_all; done) | (intros; simp_all; omega)))

set_option hygiene false in
macro "cl_role0 " hp:ident : tactic =>
  `(tactic| (simp only [prevWin, scanAt, lq, $hp:ident, upd_apply, String.reduceEq, ite_true, ite_false,
               Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false, or_false,
               false_or, true_or, or_true, false_implies, implies_true, not_false_eq_true,
               not_true_eq_false, and_self, or_self, Nat.reduceAdd, reduceCtorEq, ne_eq]
             try first | omega | (simp_all; done) | (intros; simp_all; done)))

set_option hygiene false in
macro "cl_fields " hp:ident : tactic =>
  `(tactic| (have ⟨me, co, co86, dead, pcMax, due01, scan, cuHead, cuNZ, due0, rd, now, isDue, isDueR, mn40, low41, hintCu,
               rcCu, rcOn, pPv, pNx, pScNe, pHead, pMid, pGap, pNxNZ, dueP, dueN, pop, run, sAll, eMn, clean,
               sA, sNow, sDl, sCc, sMn, sLow, sHint, sCu, sLink, sPrev0, sOff, sCuNZ, sP, sOn, cCc, cA, cArmed,
               cOn, cPv, cNx, cSc, cScEq, cScNe, cPvH, cPvM, cGap, cNxNZ, cOff, cAg, cAg01, cAg1, cA0⟩ := h.cpu k
             have hid := h.ids k
             simp only [$hp:ident, cancelDone, popAt, scanAt, NCO, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
               false_and, and_false, or_false, false_or, true_or, or_true, false_implies, implies_true,
               forall_const, not_false_eq_true, not_true_eq_false, and_self, or_self, reduceCtorEq,
               ne_eq] at me co co86 dead pcMax due01 scan cuHead cuNZ due0 rd now isDue isDueR mn40 low41 hintCu rcCu rcOn pPv pNx pScNe pHead pMid pGap pNxNZ dueP dueN pop run sAll eMn clean sA sNow sDl sCc sMn sLow sHint sCu sLink sPrev0 sOff sCuNZ sP sOn cCc cA cArmed cOn cPv cNx cSc cScEq cScNe cPvH cPvM cGap cNxNZ cOff cAg cAg01 cAg1 cA0))

set_option hygiene false in
macro "cl_clause" : tactic =>
  `(tactic| (first
      | (intro hh; exfalso; simp only [upd_apply] at hh; omega)
      | (simp only [cancelDone, popAt, scanAt, NCO, upd_apply, String.reduceEq, ite_true, ite_false, Nat.reduceLeDiff,
           Nat.reduceEqDiff, true_and, and_true, false_and, and_false, or_false, false_or, true_or,
           or_true, false_implies, implies_true, forall_const, not_false_eq_true,
           not_true_eq_false, and_self, or_self, reduceCtorEq, ne_eq, Nat.reduceAdd]; done)
      | omega
      | (simp_all [upd_apply, cancelDone, popAt, scanAt, NCO]; done)
      | (simp_all [upd_apply, cancelDone, popAt, scanAt, NCO]; omega)
      | (intros; simp_all [upd_apply, cancelDone, popAt, scanAt, NCO]; omega)))

set_option hygiene false in
macro "cl_rest " hp:ident : tactic =>
  `(tactic| (refine Inv.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · cl_fields $hp
               constructor <;> cl_clause
             · have hl := h.lock.2.1 k
               simp only [LockCpu, holding, freshSv, inCrit, lq, $hp:ident, upd_apply] at hl ⊢
               simp at hl ⊢ <;> first | omega | exact hl | simp_all
             · simp [holding, lq, $hp:ident, upd_apply]
             · cl_roles $hp
             · cl_roles $hp
             · cl_roles $hp
             · cl_roles $hp
             · cl_roles $hp
             · cl_role0 $hp
             · cl_role0 $hp
             · cl_roles $hp))

macro "cl_norm" : tactic =>
  `(tactic| simp only [cancelDone, popAt, scanAt, NCO, upd_apply, String.reduceEq, ite_true, ite_false, Nat.reduceLeDiff,
           Nat.reduceEqDiff, true_and, and_true, false_and, and_false, or_false, false_or, true_or,
           or_true, false_implies, implies_true, forall_const, not_false_eq_true,
           not_true_eq_false, and_self, or_self, reduceCtorEq, ne_eq, Nat.reduceAdd])

set_option hygiene false in
macro "cl_orest " hp:ident : tactic =>
  `(tactic| (refine Inv.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             case' refine_1 => (cl_fields $hp; constructor <;> try cl_clause) <;> try cl_norm
             case' refine_2 =>
               (have hl := h.lock.2.1 k
                simp only [LockCpu, holding, freshSv, inCrit, lq, $hp:ident, upd_apply] at hl ⊢
                simp at hl ⊢ <;> try first | omega | exact hl | simp_all)
             case' refine_3 => try simp [holding, lq, $hp:ident, upd_apply]
             case' refine_4 => cl_roles $hp
             case' refine_5 => cl_roles $hp
             case' refine_6 => cl_roles $hp
             case' refine_7 => cl_roles $hp
             case' refine_8 => cl_roles $hp
             case' refine_9 => cl_role0 $hp
             case' refine_10 => cl_role0 $hp
             case' refine_11 => cl_roles $hp))

set_option hygiene false in
macro "cl_olocal " hp:ident : tactic =>
  `(tactic| (step_simp $hp progL_eq'
             simp only [progL, List.getElem?_cons_succ, List.getElem?_cons_zero, execInstr, Expr.eval,
               Cond.eval, Ref.eval, Ref.at, $hp:ident]
             cl_orest $hp))

set_option hygiene false in
macro "cl_obr " hp:ident : tactic =>
  `(tactic| (simp only [step, progL_eq', $hp:ident, progL, List.getElem?_cons_succ,
               List.getElem?_cons_zero, execInstr, ite_cond]
             generalize hb : cond _ _ _ = pc'
             obtain ⟨hc, rfl⟩ | ⟨hc, rfl⟩ := cond_cases hb <;> clear hb <;>
               simp only [Cond.eval, Expr.eval, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not, reduceCtorEq] at hc <;> cl_orest $hp))

set_option hygiene false in
macro "cl_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp progL_eq'
             simp only [progL, List.getElem?_cons_succ, List.getElem?_cons_zero, execInstr, Expr.eval,
               Cond.eval, Ref.eval, Ref.at, $hp:ident]
             cl_rest $hp))

set_option hygiene false in
macro "cl_br " hp:ident : tactic =>
  `(tactic| (simp only [step, progL_eq', $hp:ident, progL, List.getElem?_cons_succ,
               List.getElem?_cons_zero, execInstr, ite_cond]
             generalize hb : cond _ _ _ = pc'
             obtain ⟨hc, rfl⟩ | ⟨hc, rfl⟩ := cond_cases hb <;> clear hb <;>
               simp only [Cond.eval, Expr.eval, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not, reduceCtorEq] at hc <;> cl_rest $hp))

end Time.Callout
