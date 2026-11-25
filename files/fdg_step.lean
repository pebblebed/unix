-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_data

/-!
# files/fdg_step.lean

The closers of the step theorem over files/fdg.lean's invariant
(PLAN.md, c26), one macro per kind of instruction: those a table of one
fixed size needs (`fd_local`, `fd_irr`, `fd_acq`, `fd_rel`, `fd_fget`,
`fd_fput`, `fd_falloc`, `fd_slot`, `fd_resv`, `fd_box`, `fd_take`,
`fd_get`, `fd_tput`, `fd_tlive`, `fd_refs1`, `fd_free`), each with one
clause more to carry (`sown_mono`: the step takes no storage in hand),
and the storages': `fd_ld` for a section's loads of the storage and the
size, `fd_clx` for a flag (which the growth's copy reads, so no other
CPU's clauses may), `fd_pw` for a word of a storage in hand, `fd_salloc`
and `fd_sfree` for the allocator's claim and the free, `fd_cap` and
`fd_stor` for a table's size and storage. files/fdg_regen.py writes the
windows that apply them pc by pc.
-/

set_option warningAsError true
-- The closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Files.Fdg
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
                       Nat.le_refl, NT, NF, NS, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at *)

/-- The cut of a goal about the new record: the same, with the locals'
updates opened. -/
macro "cut_goal" : tactic =>
  `(tactic| simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
                       and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
                       or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
                       Nat.le_refl, NT, NF, NS, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                       upd_apply, String.reduceEq, ite_true, ite_false, ite_true', ite_false', ite_le', ite_lt', count_ite,
                       Store.set_def, and_imp])

/-- The cut of a goal and its hypotheses together (a stake's premise and
conclusion). -/
macro "cut_all" : tactic =>
  `(tactic| simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
                       and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
                       or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
                       Nat.le_refl, NT, NF, NS, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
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
/-- The count of a few entries of a held list at a pc, before against
after, the lists themselves left folded. -/
macro "held_fin " hp:ident : tactic =>
  `(tactic| (
    (try simp only [putHeld, pfDropped, ptDropped, $hp:ident]) <;> (try cut_goal) <;>
      (try simp only [List.count_cons, List.count_nil, List.count_append, List.nil_append, List.append_nil,
                      List.cons_append, List.singleton_append, beq_iff_eq, count_ite, Nat.add_zero,
                      Nat.zero_add]) <;>
      (repeat' split) <;> omega))

set_option hygiene false in
/-- An equation of counts in a held list before and after, by the
entries the window's check excepts (model/Clause.lean, `held_via`);
without a check, every entry (`held_core`). -/
macro "heldF_core " hp:ident : tactic =>
  `(tactic| first
     | held_via heldF_split heldF_sub hHF hHFs (heldF_open) (held_fin $hp)
     | held_via heldF_split heldF_sub hHF2 hHFs2 (heldF_open) (held_fin $hp)
     | held_core $hp)
set_option hygiene false in
macro "heldT_core " hp:ident : tactic =>
  `(tactic| first
     | held_via heldT_split heldT_sub hHT hHTs (heldT_open) (held_fin $hp)
     | held_via heldT_split heldT_sub hHT2 hHTs2 (heldT_open) (held_fin $hp)
     | held_core $hp)
set_option hygiene false in
macro "heldR_core " hp:ident : tactic =>
  `(tactic| first
     | held_via heldR_split heldR_sub hHR hHRs (heldR_open) (held_fin $hp)
     | held_via heldR_split heldR_sub hHR2 hHRs2 (heldR_open) (held_fin $hp)
     | held_core $hp)

set_option hygiene false in
/-- The files and the tables held: the same count where the window
says the list is unchanged (`hHF0`, given only where the goal is
that equation; it is looked up before the lemma is tried, for a
`refine` first unifies its lemma's statement with the goal, and
against a goal of another shape that unfolds the lists for ten
seconds before the missing name is noticed), else by the entries
excepted. -/
macro "held_f " hp:ident : tactic =>
  `(tactic| first
     | (have hk0 := hHF0; refine heldF_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (have hk0 := hHF02; refine heldF_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (intro x hx; heldF_core $hp))
set_option hygiene false in
macro "held_t " hp:ident : tactic =>
  `(tactic| first
     | (have hk0 := hHT0; refine heldT_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (have hk0 := hHT02; refine heldT_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (intro x hx; heldT_core $hp))

set_option hygiene false in
/-- The same for the reserved slots, whose words are not bounded below. -/
macro "held_r " hp:ident : tactic =>
  `(tactic| first
     | (have hk0 := hHR0; refine heldR_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (have hk0 := hHR02; refine heldR_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (intro x; heldR_core $hp))

/-- The hypotheses for a step at a numeral pc: `k`'s clauses that are
in force there, taken by name in the window (`have l_bTab := (h.loc
k).bTab`, files/fdg_regen.py lists them from the invariant's text) and
cut here: the ranges decided, the roles opened (`hp` itself is
kept). -/
syntax "cut_at " ident (ppSpace colGt ident)+ : tactic
macro_rules
  | `(tactic| cut_at $hp $hs*) =>
    `(tactic| simp only [$hp:ident, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive,
               allocWin, tearing, sownN, sownO, sownS, zLoop, zBody, zP1, zP2, zP3, zFull, cpyWin, pubWin,
               Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
               and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
               or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
               Nat.le_refl, NT, NF, NS] at $hs:ident*)

/-- One clause of `LocOK` of the new record, at a numeral pc. -/
macro "loc_goal" : tactic => `(tactic| ((try cut_goal) <;> first | omega | simp_all))

set_option hygiene false in
/-- One clause of `GlobOK` of the new record. -/
macro "glob_goal" : tactic =>
  `(tactic| ((try simp only [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive,
                              allocWin, tearing, sownN, sownO, sownS, zLoop, zBody, zP1, zP2, zP3, zFull, cpyWin, pubWin]) <;> (try cut_goal) <;>
             first
             | omega
             | assumption
             | (intro j hj1 hj2; exact g_cpFreshA j (by omega) hj2)
             | (intro j hj1 hj2
                have hne : j ≠ (s.cpu k).l "i" := by omega
                have hne2 : (s.cpu k).l "nt" * 1024 + j ≠ (s.cpu k).l "nt" * 1024 + (s.cpu k).l "i" := by omega
                simp only [hne, hne2, ite_false, ite_false']
                exact g_cpFreshA j (by omega) hj2)
             | (intro j hj
                by_cases hji : j = (s.cpu k).l "i"
                · rw [hji]; exact g_tdCur
                · exact g_tdZero j (by omega))
             | (intro j hj
                by_cases hji : j = (s.cpu k).l "i"
                · rw [hji]; exact g_tdCurC
                · exact g_tdZeroC j (by omega))
             | (intro x hx; exact g_zAll x (by omega))
             | (intro _ x hx; exact g_zAll x (by omega))
             | (intro x h1 h2
                have hne : (s.cpu k).l "ns" * 1024 + x ≠ (s.cpu k).l "ns" * 1024 + (s.cpu k).l "j" := by omega
                simp only [hne, ite_false]
                exact g_cHi x h1 h2)
             | (intro x hx
                by_cases hxj : x = (s.cpu k).l "j"
                · rw [hxj]; exact ⟨g_z1, g_z2, g_z3⟩
                · exact g_zAll x (by omega))
             | (intro x hx
                by_cases hxj : x = (s.cpu k).l "j"
                · rw [hxj]; exact ⟨g_c1, g_c2, g_c3⟩
                · exact g_cAll x (by omega))
             | (intros; omega)
             | simp_all))

set_option hygiene false in
/-- `k`'s own clauses after a step: the locals', the shared words'.
The window's checks (`hLC`, `hGC`; `hLC2`, `hGC2` at a branch's
second target) say which clauses the step cannot change, and those
are carried (model/Clause.lean, `carry_loc`); the clauses a check
excepts are closed one by one, and without a check every clause. -/
macro "loc_close" : tactic =>
  `(tactic| first
     | carry_loc hLC (loc_open; loc_goal)
     | carry_loc hLC2 (loc_open; loc_goal)
     | (constructor <;> loc_goal))
set_option hygiene false in
macro "glob_close" : tactic =>
  `(tactic| first
     | carry_glob hGC (glob_open; glob_goal)
     | carry_glob hGC2 (glob_open; glob_goal)
     | (constructor <;> glob_goal))

set_option hygiene false in
/-- `k`'s stakes after a step that takes none, `t` introduced. -/
macro "stake_mono0 " hp:ident : tactic =>
  `(tactic| (intro hs
             simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive, allocWin, tearing, sownN, sownO, sownS, zLoop, zBody, zP1, zP2, zP3, zFull, cpyWin, pubWin,
                        $hp:ident] at hs ⊢ <;> (try cut_all) <;>
               first | exact hs | omega | simp_all))

set_option hygiene false in
/-- The same; by the window's check of the stakes' text (`hSC`) where
the step passes it. -/
macro "stake_mono " hp:ident : tactic =>
  `(tactic| first
     | (refine stake_carry hSC $hp rfl ?_ rfl; frame_l)
     | (refine stake_carry hSC2 $hp rfl ?_ rfl; frame_l)
     | (intro t; stake_mono0 $hp))

set_option hygiene false in
/-- `k` takes no storage in hand by the step, `x` introduced. -/
macro "sown_mono0 " hp:ident : tactic =>
  `(tactic| (intro hs
             simp only [sown, sownN, sownO, sownS, $hp:ident] at hs ⊢ <;> (try cut_all) <;>
               first | exact hs | omega | simp_all))

set_option hygiene false in
/-- The same; by the window's check of the text (`hSO`) where the step
passes it. -/
macro "sown_mono " hp:ident : tactic =>
  `(tactic| first
     | (refine sown_carry hSO $hp rfl ?_ rfl; frame_l)
     | (refine sown_carry hSO2 $hp rfl ?_ rfl; frame_l)
     | (intro x; sown_mono0 $hp))

set_option hygiene false in
/-- The CPU's stake in the table a store is to: `k`'s lock, its copy,
its allocation or its teardown, by the pc. -/
macro "stake_goal " hp:ident : tactic =>
  `(tactic| (simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive,
                        allocWin, tearing, $hp:ident] <;> (try cut_goal) <;> first | omega | simp_all))

set_option hygiene false in
/-- A storage is in `k`'s hand, by the pc. -/
macro "sown_goal " hp:ident : tactic =>
  `(tactic| (simp only [sown, sownN, sownO, sownS, $hp:ident] <;> (try cut_goal) <;> first | omega | simp_all))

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
      refine Inv.step_local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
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
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c _ hr => by simp [readsAt] at hr) rfl ?_ ?_
        (h.excl_mono k _ ?_) ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- This CPU's `current`, which only it reads. -/
macro "fd_cur " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c hck hr => ?_) rfl ?_ ?_ (h.excl_mono k _ ?_) ?_ ?_ ?_ ?_
      · simp [readsAt] at hr; exact h.id_ne hck hr.2.symm
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- A release: the owner word only the holder's clauses read. -/
macro "fd_rel " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c hck hr => ?_) rfl ?_ ?_ (h.excl_mono k _ ?_) ?_ ?_ ?_ ?_
      · obtain ⟨hh, e⟩ := rd_owner hr
        have hc := (h.glob c).holds hh
        rw [← e, g_holds] at hc
        exact h.id_ne hck (by omega)
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- An acquire's exchange: on success the lock of the CPU's table. -/
macro "fd_acq " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_irr h k _ _ _ _ (by decide) (fun c hck hr => ?_) rfl ?_ ?_
          (h.acq_excl k _ e ⟨by omega, ?_⟩ ?_) ?_ ?_ ?_ ?_
        · obtain ⟨hh, e2⟩ := rd_owner hr
          have hc := (h.glob c).holds hh
          rw [← e2, e] at hc; omega
        · loc_close
        · glob_close
        · have e5 : (s.cpu k).l "l" = (s.cpu k).l "tab" := by omega
          rw [e5]; exact count_tab (by omega)
        · intro t hs
          simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive, allocWin, tearing, sownN, sownO, sownS, zLoop, zBody, zP1, zP2, zP3, zFull, cpyWin, pubWin,
                     $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
        · sown_mono $hp
        · held_f $hp
        · held_t $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- file_get's increment. -/
macro "fd_fget " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_fget h k _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- file_put's exchange: on success the CPU's reference goes. -/
macro "fd_fput " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_fput h k _ _ _ e rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · sown_mono $hp
        · held_f $hp
        · held_t $hp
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
        refine Inv.step_falloc h k _ _ e rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · sown_mono $hp
        · held_f $hp
        · held_t $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- A slot store by the table's stake holder; `old` is the slot's value
before, from the holder's clauses, and `rz` that a file is stored only
in a slot not reserved. -/
macro "fd_slot " hp:ident old:term:max rz:term:max cap:term : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_slot h k _ _ _ _ (by omega) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive, allocWin, tearing, sownN, sownO, sownS, zLoop, zBody, zP1, zP2, zP3, zFull, cpyWin, pubWin,
                   $hp:ident] <;> (try cut_goal) <;> first | omega | simp_all
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · intro x hx; have hold := $old; rw [hold]; heldF_core $hp
      · held_t $hp
      · held_r $hp
      · exact $rz
      · exact $cap))

set_option hygiene false in
/-- A store to a mark by the table's lock holder; `old` is the mark
before (with its value `o` in its type), `sz` that a mark set is of
an empty slot, `pre` a fact of the state before that the holder's
clauses after need (the commit's: the slot it reserved is empty). -/
macro "fd_resv " hp:ident old:term:max sz:term:max pre:term:max cap:term : tactic =>
  `(tactic| (
      gopen $hp
      have hpre := $pre
      refine Inv.step_resv h k _ _ _ _ _ (by omega) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ $old (by omega) $sz ?_ $cap
      · simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive,
                   allocWin, tearing, sownN, sownO, sownS, zLoop, zBody, zP1, zP2, zP3, zFull, cpyWin, pubWin, $hp:ident] <;> (try cut_goal) <;> first | omega | simp_all
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- An offer to the box: on success the share is the box's. -/
macro "fd_box " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_box h k _ _ (by unfold NT; omega) e rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · sown_mono $hp
        · held_f $hp
        · held_t $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The take from the box. -/
macro "fd_take " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      have hbx := h.boxB
      unfold NT at hbx
      refine Inv.step_take h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- fdtable_get's increment, of the CPU's own table. -/
macro "fd_get " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_get h k _ _ (by omega) (by unfold NT; omega) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have e5 : (s.cpu k).l "fdt" = (s.cpu k).l "tab" := by omega
        rw [e5]; exact count_tab (by omega)
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- fdtable_put's exchange: on success a share fewer, the last making
the CPU the table's closer. -/
macro "fd_tput " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        have hsh : 1 ≤ (heldT (s.cpu k)).count ((s.cpu k).l "fdt") := by
          have e5 : (s.cpu k).l "fdt" = (s.cpu k).l "pt" := by omega
          rw [e5]; exact count_pos_of_mem (by simp [heldT, ptDropped, $hp:ident])
        have hlv := h.live_of_share (by omega) (by unfold NT; omega) k hsh
        have hti := h.tinit ((s.cpu k).l "fdt") (by omega)
          (by have := h.refs_ge (t := (s.cpu k).l "fdt") (by omega) k; omega)
        simp only [Sz] at hti
        refine Inv.step_tput h k _ _ _ e (by omega) (by unfold NT; omega) hsh rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · intro t hs
          simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive, allocWin, tearing, sownN, sownO, sownS, zLoop, zBody, zP1, zP2, zP3, zFull, cpyWin, pubWin,
                     $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
        · sown_mono $hp
        · held_f $hp
        · held_t $hp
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
        have hd := h.dead _ (by omega) (by unfold NT; omega) e
        have hds := h.deadS _ (by omega) (by unfold NT; omega) e
        refine Inv.step_tlive h k _ _ e (by omega) (by unfold NT; omega) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · intro t hs
          simp only [stake, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive, allocWin, tearing, sownN, sownO, sownS, zLoop, zBody, zP1, zP2, zP3, zFull, cpyWin, pubWin,
                     $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
        · sown_mono $hp
        · held_f $hp
        · held_t $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The allocator's count store. -/
macro "fd_refs1 " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_refs1 h k _ _ (by simp [allocWin, $hp:ident]) rfl ⟨g_alCap, by rw [g_alStor]; exact l_nsNZ⟩ rfl
        ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- The free of a closed table. -/
macro "fd_free " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_free h k _ _ (by simp [tearing, $hp:ident]) rfl g_tdStor0
        (fun j hj => by
          by_cases hji : j < (s.cpu k).l "i"
          · exact g_tdZero j hji
          · exact (h.capZ _ j (by rw [g_capF]; omega) hj).1) rfl
        ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- A section's load of its table's storage or size: the table has
both, since its lock's holder has a share of it. `x` is the local
that names the table. -/
macro "fd_ld " hp:ident x:str : tactic =>
  `(tactic| (
      have hin := h.hold_init k (x := $x)
        (by simp only [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, $hp:ident] <;>
              (try cut_goal) <;> first | omega | simp_all)
        (by omega)
      obtain ⟨hin1, hin2⟩ := hin
      gopen $hp; (try split); all_goals local_finish $hp))

set_option hygiene false in
/-- A flag's store by the table's stake holder: the growth's copy
reads the flags, so no other CPU's clauses may. -/
macro "fd_clx " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c hck => h.clx_unread hck (by omega) ?_) rfl ?_ ?_
        (h.excl_mono k _ ?_) ?_ ?_ ?_ ?_
      · stake_goal $hp
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- A store to a word of a storage in the CPU's hand: the allocator's
zeroing, the growth's copy. -/
macro "fd_pw " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_pw h k _ _ _ _ _ (by decide) (by omega) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · sown_goal $hp
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- The allocator's claim of a storage: on success it is in the CPU's
hand. -/
macro "fd_salloc " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_salloc h k _ _ e rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · intro y hs
          simp only [sown, sownN, sownO, sownS, $hp:ident] at hs ⊢ <;> (try cut_all) <;>
            first | omega | simp_all
        · held_f $hp
        · held_t $hp
        · held_r $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The free of a storage in the CPU's hand. -/
macro "fd_sfree " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_sfree h k _ _ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · sown_goal $hp
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- A store of a table's size by its stake holder: `hz` that the slots
and marks from the new size up are empty, `hv` that a table with a
share gets a size. -/
macro "fd_cap " hp:ident hz:term:max hv:term : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_cap h k _ _ _ ?_ $hz $hv rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · stake_goal $hp
      · loc_close
      · glob_close
      · stake_mono $hp
      · sown_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- A store of a table's storage by its stake holder: `hv` that the
storage stored is in the CPU's hand, or none; `hr0` that a table left
with none has no share. What the table had goes to the CPU's hand. -/
macro "fd_stor " hp:ident hv:term:max hr0:term : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_stor h k _ _ _ ?_ $hv $hr0 ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · stake_goal $hp
      · intro y hs
        simp only [sown, sownN, sownO, sownS, $hp:ident] at hs ⊢ <;> (try cut_all) <;>
          first | omega | simp_all
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_f $hp
      · held_t $hp
      · held_r $hp))

set_option hygiene false in
/-- The copy's allocator stores its new table's size: the table is not
the source, whose lock the CPU holds (`Inv.alloc_ne`). -/
macro "fd_capc " hp:ident hz:term:max hv:term : tactic =>
  `(tactic| (have hne := h.alloc_ne k (by simp [allocWin, $hp:ident]) (by simp [holdsL, hCp, $hp:ident])
             rw [l_lSrc] at hne
             fd_cap $hp $hz $hv))

set_option hygiene false in
/-- The same for its storage. -/
macro "fd_storc " hp:ident hv:term:max hr0:term : tactic =>
  `(tactic| (have hne := h.alloc_ne k (by simp [allocWin, $hp:ident]) (by simp [holdsL, hCp, $hp:ident])
             rw [l_lSrc] at hne
             fd_stor $hp $hv $hr0))

set_option hygiene false in
/-- The growth publishes the new storage: the old one, which goes to
the CPU's hand, is out (`Inv.storL`). -/
macro "fd_storg " hp:ident hv:term:max hr0:term : tactic =>
  `(tactic| (have hosl : s.g "slive" ((s.cpu k).l "os") = 1 := by
               have e := (h.glob k).gOs (by omega)
               have := h.storL ((s.cpu k).l "fdt") (by rw [e.1]; exact e.2)
               rwa [e.1] at this
             fd_stor $hp $hv $hr0))

set_option hygiene false in
/-- The teardown takes the storage out of its table: it is out. -/
macro "fd_stort " hp:ident hv:term:max hr0:term : tactic =>
  `(tactic| (have hsll : s.g "slive" ((s.cpu k).l "sl") = 1 := by
               have := h.storL ((s.cpu k).l "fdt") (by rw [g_slF]; exact l_slNZ)
               rwa [g_slF] at this
             fd_stor $hp $hv $hr0))

end Files.Fdg
