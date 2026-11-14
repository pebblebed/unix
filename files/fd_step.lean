-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fd

/-!
# files/fd_step.lean

The closers of the step theorem over files/fd.lean's invariant, one
macro per kind of instruction, each taking a pc's step to the lemma of
the word it writes (fd.lean, "Steps by the word they write"):
`fd_local` for a pc that writes no shared word, `fd_irr` for a store
nothing reads, `fd_acq`/`fd_rel` for the lock, `fd_fget`/`fd_fput`/
`fd_falloc` for a file's count, `fd_slot` for a slot, `fd_resv` for a slot's reserved mark, `fd_box`/
`fd_take`/`fd_get`/`fd_tput` for a table's shares, `fd_tlive`/
`fd_refs1`/`fd_free` for the allocator. files/fd_regen.py writes the
windows (fd_w1..9.lean) that apply them pc by pc.
-/

set_option warningAsError true
-- The closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Files.Fd
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

theorem ite_le' (p : Prop) {_ : Decidable p} (a b c : Nat) :
    ((if p then a else b) ≤ c) = ((p → a ≤ c) ∧ (¬p → b ≤ c)) := by
  by_cases hp : p <;> simp [hp]
theorem ite_lt' (p : Prop) {_ : Decidable p} (a b c : Nat) :
    ((if p then a else b) < c) = ((p → a < c) ∧ (¬p → b < c)) := by
  by_cases hp : p <;> simp [hp]

theorem count_ite (p : Prop) {_ : Decidable p} (x : Nat) (L M : List Nat) :
    List.count x (if p then L else M) = if p then List.count x L else List.count x M := by
  by_cases hp : p <;> simp [hp]

/-- A branch's condition as a proposition, before `Expr.eval` opens it
(HACKING.md, traps: afterwards the `decide` instance no longer
matches); used as pre-lemmas by the step's simp. -/
theorem cond_lt_true (c : Cpu) (a b : Expr) : (Cond.eval c (.lt a b) = true) = (a.eval c < b.eval c) := by
  simp [Cond.eval]
theorem cond_eq_true (c : Cpu) (a b : Expr) : (Cond.eval c (.eq a b) = true) = (a.eval c = b.eval c) := by
  simp [Cond.eval]
theorem cond_ne_true (c : Cpu) (a b : Expr) : (Cond.eval c (.ne a b) = true) = (a.eval c ≠ b.eval c) := by
  simp [Cond.eval]
theorem cond_and_true (c : Cpu) (a b : Cond) :
    (Cond.eval c (.and a b) = true) = (Cond.eval c a = true ∧ Cond.eval c b = true) := by
  simp [Cond.eval]
theorem cond_or_true (c : Cpu) (a b : Cond) :
    (Cond.eval c (.or a b) = true) = (Cond.eval c a = true ∨ Cond.eval c b = true) := by
  simp [Cond.eval]
theorem cond_tt_true (c : Cpu) : (Cond.eval c .tt = true) = True := by simp [Cond.eval]

/-- A compare-and-swap's test with the expected value evaluated, instance
and all (as `choose_eval`). -/
theorem ite_eval_lit {α : Type} (c : Cpu) (x m : Nat) (A B : α) :
    (if x = Expr.eval c (.lit m) then A else B) = (if x = m then A else B) := rfl
theorem ite_eval_sym {α : Type} (c : Cpu) (x m : Nat) (nm : String) (A B : α) :
    (if x = Expr.eval c (.sym nm m) then A else B) = (if x = m then A else B) := rfl
theorem ite_eval_var {α : Type} (c : Cpu) (x : Nat) (y : String) (A B : α) :
    (if x = Expr.eval c (.var y) then A else B) = (if x = c.l y then A else B) := rfl

/-- `if` with a decided condition, whatever its instance. -/
theorem ite_true' {α : Type} {d : Decidable True} (a b : α) : @ite α True d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse h => exact absurd trivial h
theorem ite_false' {α : Type} {d : Decidable False} (a b : α) : @ite α False d a b = b := by
  cases d with
  | isTrue h => exact absurd h id
  | isFalse _ => rfl

/-- A compare-and-swap's store, lifted out of the state so `split` can
take it. -/
theorem sys_ite {n : Nat} (p : Prop) {_ : Decidable p} (A B : Store) (X : Fin n → Cpu) (Y : Nat → Ctxt) :
    Inv (Sys.mk (if p then A else B) X Y) = if p then Inv (Sys.mk A X Y) else Inv (Sys.mk B X Y) := by
  by_cases hp : p <;> simp [hp]

/-- A `choose`'s value with its bound evaluated, instance and all: the
step's `Expr.eval` would rewrite the condition and not the instance
(HACKING.md, traps), so this runs first. -/
theorem choose_eval (c : Cpu) (v m : Nat) : (if v < Expr.eval c (.lit m) then v else 0) = (if v < m then v else 0) := rfl

/-- The cut of the hypotheses at a numeral pc: the ranges that exclude
the pc reduced to `True`, the rest to their facts, the branch
conditions to propositions. -/
macro "cut_hyp" : tactic =>
  `(tactic| simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
                       and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
                       or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
                       Nat.le_refl, NT, NF, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at *)

/-- The cut of a goal about the new record: the same, with the locals'
updates opened. -/
macro "cut_goal" : tactic =>
  `(tactic| simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
                       and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
                       or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
                       Nat.le_refl, NT, NF, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                       upd_apply, String.reduceEq, ite_true, ite_false, ite_true', ite_false', ite_le', ite_lt', count_ite,
                       Store.set_def, and_imp])

/-- The cut of a goal and its hypotheses together (a stake's premise and
conclusion). -/
macro "cut_all" : tactic =>
  `(tactic| simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
                       and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
                       or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
                       Nat.le_refl, NT, NF, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                       upd_apply, String.reduceEq, ite_true, ite_false, ite_true', ite_false'] at *)

set_option hygiene false in
/-- The count of one CPU's held list at a pc, before against after: the
lists opened at the numeral pc, each element's test split, and the
arithmetic left to omega with the pc's facts. The goal is any equation
of counts and tests of `x`, `x` introduced. -/
macro "held_core " hp:ident : tactic =>
  `(tactic| (
    simp only [heldF, heldT, heldR, putHeld, pfDropped, ptDropped, $hp:ident] <;> (try cut_goal) <;>
      (try simp only [List.count_cons, List.count_nil, List.count_append, List.nil_append, List.append_nil,
                      List.cons_append, List.singleton_append, beq_iff_eq, count_ite, Nat.add_zero,
                      Nat.zero_add]) <;>
      (repeat' split) <;> omega))

set_option hygiene false in
macro "held_eq " hp:ident : tactic => `(tactic| (intro x hx; held_core $hp))

set_option hygiene false in
/-- The same for the reserved slots, whose words are not bounded below. -/
macro "held_r " hp:ident : tactic => `(tactic| (intro x; held_core $hp))

set_option hygiene false in
/-- The hypotheses for a step at a numeral pc: `k`'s clauses, opened
under fixed names and cut (`hp` itself is kept). -/
macro "open_k " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨l_pcMax, l_dead, l_bTab, l_bPt, l_bNt, l_bFdt, l_bSrc, l_me, l_self, l_lSrc, l_lIn, l_lLu, l_lCl, l_lDp, l_lGc, l_lSc, l_lCe, l_srcTab, l_fdtSh, l_fdtIn, l_fdtLu, l_fdtCl, l_fdtDp, l_fdtGc, l_fdtSc, l_fdtCe, l_tabCp, l_tabSh, l_tabIn, l_tabLu, l_tabCl, l_tabDp, l_tabGc, l_tabSc, l_tabCe, l_tabZ, l_fdtPt, l_ptNZ, l_ptZ, l_pfZ, l_ntNZ, l_iCp1, l_iCp2, l_minfdB, l_iIn1, l_iIn2, l_fdLu, l_fdCl, l_fdDp, l_fdGc, l_fdSc, l_iCe1, l_iCe2, l_iTd1, l_iTd2, l_iTd3, l_rIn, l_rIn2, l_fCe0, l_fCeS, l_fPf, l_nfB, l_nfC, l_fLu0, l_bxNZ, l_lR1, l_lR2, l_lCm, l_lUr, l_fdtRs, l_tabRs, l_minfdR1, l_minfdR2, l_iR1a, l_iR1b, l_iR2a, l_iR2b, l_rR1, l_rR2, l_rbNo, l_raB, l_fdRa, l_rbHead, l_rbEnd, l_fRs0, l_opB, l_hfZ, l_hfNZ, l_fHf, l_rvE, l_raE, l_rbE, l_raErr, l_rbErr, l_prErr, l_pr0, l_rbB, l_fdRb, l_fFa, l_fFb, l_faNZ, l_fbNZ, l_mkB, l_kT, l_kA, l_kB, l_kRd, l_kWr, l_jB⟩ := h.loc k
    obtain ⟨g_cur, g_holds, g_cpRefs, g_cpFresh0, g_cpFreshA, g_cpFreshB, g_cpSrc, g_alT, g_inS, g_inZ, g_luF, g_clF, g_dpF, g_dpO, g_ceS, g_tdTop, g_tdZero, g_tdF, g_tdCur, g_inRv, g_inRZ, g_dpRv, g_dpRZ, g_r1S, g_r1Rv, g_r1SZ, g_r1RZ, g_r2S, g_r2Rv, g_r2SZ, g_r2RZ, g_cmSZ, g_cmRZ⟩ := h.glob k
    simp only [$hp:ident, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive, allocWin, tearing,
               Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
               and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
               or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
               Nat.le_refl, NT, NF] at l_pcMax l_dead l_bTab l_bPt l_bNt l_bFdt l_bSrc l_me l_self l_lSrc l_lIn l_lLu l_lCl l_lDp l_lGc l_lSc l_lCe l_srcTab l_fdtSh l_fdtIn l_fdtLu l_fdtCl l_fdtDp l_fdtGc l_fdtSc l_fdtCe l_tabCp l_tabSh l_tabIn l_tabLu l_tabCl l_tabDp l_tabGc l_tabSc l_tabCe l_tabZ l_fdtPt l_ptNZ l_ptZ l_pfZ l_ntNZ l_iCp1 l_iCp2 l_minfdB l_iIn1 l_iIn2 l_fdLu l_fdCl l_fdDp l_fdGc l_fdSc l_iCe1 l_iCe2 l_iTd1 l_iTd2 l_iTd3 l_rIn l_rIn2 l_fCe0 l_fCeS l_fPf l_nfB l_nfC l_fLu0 l_bxNZ l_lR1 l_lR2 l_lCm l_lUr l_fdtRs l_tabRs l_minfdR1 l_minfdR2 l_iR1a l_iR1b l_iR2a l_iR2b l_rR1 l_rR2 l_rbNo l_raB l_fdRa l_rbHead l_rbEnd l_fRs0 l_opB l_hfZ l_hfNZ l_fHf l_rvE l_raE l_rbE l_raErr l_rbErr l_prErr l_pr0 l_rbB l_fdRb l_fFa l_fFb l_faNZ l_fbNZ l_mkB l_kT l_kA l_kB l_kRd l_kWr l_jB g_cur g_holds g_cpRefs g_cpFresh0 g_cpFreshA g_cpFreshB g_cpSrc g_alT g_inS g_inZ g_luF g_clF g_dpF g_dpO g_ceS g_tdTop g_tdZero g_tdF g_tdCur g_inRv g_inRZ g_dpRv g_dpRZ g_r1S g_r1Rv g_r1SZ g_r1RZ g_r2S g_r2Rv g_r2SZ g_r2RZ g_cmSZ g_cmRZ))

set_option hygiene false in
/-- `k`'s own clauses after a step: the locals', the shared words'. -/
macro "loc_close" : tactic =>
  `(tactic| (constructor <;> (try cut_goal) <;> first | omega | simp_all))
set_option hygiene false in
macro "glob_close" : tactic =>
  `(tactic| (constructor <;> (try simp only [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive,
                                              allocWin, tearing]) <;> (try cut_goal) <;>
             first
             | omega
             | assumption
             | (intro j hj1 hj2; exact g_cpFreshA j (by omega) hj2)
             | (intro j hj1 hj2
                have hne : j ≠ (s.cpu k).l "i" := by omega
                have hne2 : (s.cpu k).l "nt" * 128 + j ≠ (s.cpu k).l "nt" * 128 + (s.cpu k).l "i" := by omega
                simp only [hne, hne2, ite_false, ite_false']
                exact g_cpFreshA j (by omega) hj2)
             | (intro j hj
                by_cases hji : j = (s.cpu k).l "i"
                · rw [hji]; exact g_tdCur
                · exact g_tdZero j (by omega))
             | simp_all))

set_option hygiene false in
/-- `k`'s stakes after a step that takes none, `t` introduced. -/
macro "stake_mono0 " hp:ident : tactic =>
  `(tactic| (intro hs
             simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive, allocWin, tearing,
                        $hp:ident] at hs ⊢ <;> (try cut_all) <;>
               first | exact hs | omega | simp_all))

set_option hygiene false in
macro "stake_mono " hp:ident : tactic => `(tactic| (intro t; stake_mono0 $hp))

/-- The step at a numeral pc, opened: the pc's instruction and its
effect, the branch conditions and `choose` bounds as propositions. -/
macro "gopen " hp:ident : tactic =>
  `(tactic| step_simp $hp progA_eq with [progAL, ↓choose_eval, ↓cond_lt_true, ↓cond_eq_true, ↓cond_ne_true,
                                          ↓cond_and_true, ↓cond_or_true, ↓cond_tt_true, ↓ite_eval_lit,
                                          ↓ite_eval_sym, ↓ite_eval_var])

/-- A compare-and-swap's step, opened only as far as the instruction and
its `if` on the store, lifted and split while its instance still
matches its condition; each arm then opens the expressions. -/
macro "gopen_cas " hp:ident : tactic =>
  `(tactic| (simp only [step, progA_eq, progAL, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                        execInstr]
             rw [sys_ite]
             split))

/-- An arm of a compare-and-swap: the expressions opened in the goal and
in the arm's condition. -/
macro "garm " e:ident : tactic =>
  `(tactic| simp only [Expr.eval, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar, Ref.scalar_name,
                       Ref.eval_at, Ref.at_name] at $e:ident ⊢)

set_option hygiene false in
/-- A step that writes no shared word, opened. -/
macro "local_finish " hp:ident : tactic =>
  `(tactic| (
      open_k $hp
      refine Inv.step_local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

set_option hygiene false in
/-- A pc that writes no shared word: `k`'s clauses after it by
arithmetic over its clauses before it. -/
macro "fd_local " hp:ident : tactic =>
  `(tactic| (gopen $hp; (try split); all_goals local_finish $hp))

set_option hygiene false in
/-- A store nobody reads and nothing counts: the thread state, a flag. -/
macro "fd_irr " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c _ hr => by simp [readsAt] at hr) rfl ?_ ?_
        (h.excl_mono k _ ?_) ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

set_option hygiene false in
/-- This CPU's `current`, which only it reads. -/
macro "fd_cur " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c hck hr => ?_) rfl ?_ ?_ (h.excl_mono k _ ?_) ?_ ?_ ?_
      · simp [readsAt] at hr; exact h.id_ne hck hr.2.symm
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

set_option hygiene false in
/-- A release: the owner word only the holder's clauses read. -/
macro "fd_rel " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c hck hr => ?_) rfl ?_ ?_ (h.excl_mono k _ ?_) ?_ ?_ ?_
      · obtain ⟨hh, e⟩ := rd_owner hr
        have hc := (h.glob c).holds hh
        rw [← e, g_holds] at hc
        exact h.id_ne hck (by omega)
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

set_option hygiene false in
/-- An acquire's exchange: on success the lock of the CPU's table. -/
macro "fd_acq " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        open_k $hp
        refine Inv.step_irr h k _ _ _ _ (by decide) (fun c hck hr => ?_) rfl ?_ ?_
          (h.acq_excl k _ e ⟨by omega, ?_⟩ ?_) ?_ ?_ ?_
        · obtain ⟨hh, e2⟩ := rd_owner hr
          have hc := (h.glob c).holds hh
          rw [← e2, e] at hc; omega
        · loc_close
        · glob_close
        · have e5 : (s.cpu k).l "l" = (s.cpu k).l "tab" := by omega
          rw [e5]; exact count_tab (by omega)
        · intro t hs
          simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive, allocWin, tearing,
                     $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
        · held_eq $hp
        · held_eq $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- file_get's increment. -/
macro "fd_fget " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      refine Inv.step_fget h k _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

set_option hygiene false in
/-- file_put's exchange: on success the CPU's reference goes. -/
macro "fd_fput " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        open_k $hp
        refine Inv.step_fput h k _ _ _ e rfl ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · held_eq $hp
        · held_eq $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The test's file made. -/
macro "fd_falloc " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        open_k $hp
        refine Inv.step_falloc h k _ _ e rfl ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · held_eq $hp
        · held_eq $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- A slot store by the table's stake holder; `old` is the slot's value
before, from the holder's clauses, and `rz` that a file is stored only
in a slot not reserved. -/
macro "fd_slot " hp:ident old:term:max rz:term : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      refine Inv.step_slot h k _ _ _ _ (by omega) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive, allocWin, tearing,
                   $hp:ident] <;> (try cut_goal) <;> first | omega | simp_all
      · loc_close
      · glob_close
      · stake_mono $hp
      · intro x hx; have hold := $old; rw [hold]; held_core $hp
      · held_eq $hp
      · held_r $hp
      · exact $rz))

set_option hygiene false in
/-- A store to a mark by the table's lock holder; `old` is the mark
before (with its value `o` in its type), `sz` that a mark set is of
an empty slot, `pre` a fact of the state before that the holder's
clauses after need (the commit's: the slot it reserved is empty). -/
macro "fd_resv " hp:ident old:term:max sz:term:max pre:term : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      have hpre := $pre
      refine Inv.step_resv h k _ _ _ _ _ (by omega) ?_ rfl ?_ ?_ ?_ ?_ ?_ $old (by omega) $sz ?_
      · simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive,
                   allocWin, tearing, $hp:ident] <;> (try cut_goal) <;> first | omega | simp_all
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

set_option hygiene false in
/-- An offer to the box: on success the share is the box's. -/
macro "fd_box " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        open_k $hp
        refine Inv.step_box h k _ _ (by unfold NT; omega) e rfl ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · held_eq $hp
        · held_eq $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The take from the box. -/
macro "fd_take " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      have hbx := h.boxB
      unfold NT at hbx
      refine Inv.step_take h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

set_option hygiene false in
/-- fdtable_get's increment, of the CPU's own table. -/
macro "fd_get " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      refine Inv.step_get h k _ _ (by omega) (by unfold NT; omega) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · have e5 : (s.cpu k).l "fdt" = (s.cpu k).l "tab" := by omega
        rw [e5]; exact count_tab (by omega)
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

set_option hygiene false in
/-- fdtable_put's exchange: on success a share fewer, the last making
the CPU the table's closer. -/
macro "fd_tput " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        open_k $hp
        have hsh : 1 ≤ (heldT (s.cpu k)).count ((s.cpu k).l "fdt") := by
          have e5 : (s.cpu k).l "fdt" = (s.cpu k).l "pt" := by omega
          rw [e5]; exact count_pos_of_mem (by simp [heldT, ptDropped, $hp:ident])
        have hlv := h.live_of_share (by omega) (by unfold NT; omega) k hsh
        refine Inv.step_tput h k _ _ _ e (by omega) (by unfold NT; omega) hsh rfl ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · intro t hs
          simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive, allocWin, tearing,
                     $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
        · held_eq $hp
        · held_eq $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The allocator's claim: on success the table is the CPU's to make. -/
macro "fd_tlive " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        open_k $hp
        have hd := h.dead _ (by omega) (by unfold NT; omega) e
        refine Inv.step_tlive h k _ _ e (by omega) (by unfold NT; omega) rfl ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · intro t hs
          simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive, allocWin, tearing,
                     $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
        · held_eq $hp
        · held_eq $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The allocator's count store. -/
macro "fd_refs1 " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      refine Inv.step_refs1 h k _ _ (by simp [allocWin, $hp:ident]) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · intro t hs
        simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive, allocWin, tearing,
                   $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

set_option hygiene false in
/-- The free of a closed table. -/
macro "fd_free " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      open_k $hp
      refine Inv.step_free h k _ _ (by simp [tearing, $hp:ident]) rfl (fun j hj => g_tdZero j (by omega)) rfl
        ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_eq $hp
      · held_eq $hp
      · held_r $hp))

end Files.Fd
