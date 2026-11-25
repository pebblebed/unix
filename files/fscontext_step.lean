-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext_data

/-!
# files/fscontext_step.lean

The closers of files/fscontext.lean's step theorem, one macro per kind
of instruction, as files/fdg_step.lean's (whose shape this module has):
`fs_local` for a pc that writes no shared word, `fs_irr`/`fs_cur` for
a store nothing reads, `fs_acq`/`fs_rel` for the lock, `fs_vget`/
`fs_vput`/`fs_valloc` for a vnode's count, `fs_slot` for a context's
vnode word, `fs_box`/`fs_take`/`fs_get`/`fs_cput` for a context's
shares, `fs_clive`/`fs_refs1`/`fs_free` for the allocator.
files/fscontext_regen.py writes the windows (fscontext_w1..2.lean)
that apply them pc by pc.
-/

set_option warningAsError true
-- The closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Files.Fsc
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
                       Nat.le_refl, NC, NV, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at *)

/-- The cut of a goal about the new record: the same, with the locals'
updates opened. -/
macro "cut_goal" : tactic =>
  `(tactic| simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
                       and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
                       or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
                       Nat.le_refl, NC, NV, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                       upd_apply, String.reduceEq, ite_true, ite_false, ite_true', ite_false', ite_le', ite_lt', count_ite,
                       Store.set_def, and_imp])

/-- The cut of a goal and its hypotheses together (a stake's premise and
conclusion). -/
macro "cut_all" : tactic =>
  `(tactic| simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
                       and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
                       or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
                       Nat.le_refl, NC, NV, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                       upd_apply, String.reduceEq, ite_true, ite_false, ite_true', ite_false'] at *)

set_option hygiene false in
/-- The count of one CPU's held list at a pc, before against after: the
lists opened at the numeral pc, each element's test split, and the
arithmetic left to omega with the pc's facts. The goal is any equation
of counts and tests of `x`, `x` introduced. -/
macro "held_core " hp:ident : tactic =>
  `(tactic| (
    simp only [heldV, heldC, putHeld, pvDropped, ptDropped, $hp:ident] <;> (try cut_goal) <;>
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
    (try simp only [putHeld, pvDropped, ptDropped, $hp:ident]) <;> (try cut_goal) <;>
      (try simp only [List.count_cons, List.count_nil, List.count_append, List.nil_append, List.append_nil,
                      List.cons_append, List.singleton_append, beq_iff_eq, count_ite, Nat.add_zero,
                      Nat.zero_add]) <;>
      (repeat' split) <;> omega))

set_option hygiene false in
/-- An equation of counts in a held list before and after, by the
entries the window's check excepts (model/Clause.lean, `held_via`);
without a check, every entry (`held_core`). -/
macro "heldV_core " hp:ident : tactic =>
  `(tactic| first
     | held_via heldV_split heldV_sub hHV hHVs (heldV_open) (held_fin $hp)
     | held_via heldV_split heldV_sub hHV2 hHVs2 (heldV_open) (held_fin $hp)
     | held_core $hp)
set_option hygiene false in
macro "heldC_core " hp:ident : tactic =>
  `(tactic| first
     | held_via heldC_split heldC_sub hHC hHCs (heldC_open) (held_fin $hp)
     | held_via heldC_split heldC_sub hHC2 hHCs2 (heldC_open) (held_fin $hp)
     | held_core $hp)

set_option hygiene false in
/-- The vnodes and the contexts held: the same count where the window
says the list is unchanged (`hHV0`, given only where the goal is
that equation, and looked up before the lemma is tried: files/
fdg_step.lean, `held_f`), else by the entries excepted. -/
macro "held_v " hp:ident : tactic =>
  `(tactic| first
     | (have hk0 := hHV0; refine heldV_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (have hk0 := hHV02; refine heldV_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (intro x hx; heldV_core $hp))
set_option hygiene false in
macro "held_c " hp:ident : tactic =>
  `(tactic| first
     | (have hk0 := hHC0; refine heldC_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (have hk0 := hHC02; refine heldC_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (intro x hx; heldC_core $hp))

/-- The hypotheses for a step at a numeral pc: `k`'s clauses that are
in force there, taken by name in the window (`have l_bTab := (h.loc
k).bTab`, files/fscontext_regen.py lists them from the invariant's
text) and cut here: the ranges decided, the roles opened (`hp` itself
is kept). -/
syntax "cut_at " ident (ppSpace colGt ident)+ : tactic
macro_rules
  | `(tactic| cut_at $hp $hs*) =>
    `(tactic| simp only [$hp:ident, holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing,
               Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
               and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
               or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
               Nat.le_refl, NC, NV] at $hs:ident*)

/-- One clause of `LocOK` of the new record, at a numeral pc. -/
macro "loc_goal" : tactic => `(tactic| ((try cut_goal) <;> first | omega | simp_all))

set_option hygiene false in
/-- One clause of `GlobOK` of the new record. -/
macro "glob_goal" : tactic =>
  `(tactic| ((try simp only [holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing]) <;> (try cut_goal) <;>
             first
             | omega
             | assumption
             | (intros; have h0 := g_alT.2.2 0 (by omega); simpa using h0)
             | (intros; exact g_alT.2.2 1 (by omega))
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
             simp only [stake, holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing,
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
/-- `k`'s filling, allocating or closing stakes after a step: kept, or
the context is full (its two words set). -/
macro "fill_keep0 " hp:ident : tactic =>
  `(tactic| (intro t hs
             simp only [fillStake, fillLive, allocWin, tearing, full, $hp:ident] at hs ⊢ <;>
               (try cut_all) <;> (try cut_goal) <;> first | omega | simp_all))

set_option hygiene false in
/-- The same; by the window's check of the stakes' text (`hFK`) where
the step passes it. -/
macro "fill_keep " hp:ident : tactic =>
  `(tactic| first
     | (refine fill_carry hFK $hp rfl ?_ rfl _; frame_l)
     | (refine fill_carry hFK2 $hp rfl ?_ rfl _; frame_l)
     | fill_keep0 $hp)

set_option hygiene false in
/-- A store to a vnode word stores a vnode, or is by the context's
filler or closer. -/
macro "slot_nz " hp:ident : tactic =>
  `(tactic| first
      | (left; omega)
      | (right
         simp only [fillStake, fillLive, allocWin, tearing, $hp:ident] <;> (try cut_goal) <;>
           first | omega | simp_all))

set_option hygiene false in
/-- The allocator's claim is a stake in the context claimed. -/
macro "fill_new " hp:ident : tactic =>
  `(tactic| (simp only [fillStake, fillLive, allocWin, tearing, $hp:ident] <;> (try cut_goal) <;>
               first | omega | simp_all))

set_option hygiene false in
/-- The closer's one such stake is the context it frees. -/
macro "fill_gone " hp:ident : tactic =>
  `(tactic| (intro t hs
             simp only [fillStake, fillLive, allocWin, tearing, $hp:ident] at hs <;> (try cut_all) <;>
               first | omega | simp_all))

set_option hygiene false in
/-- A step that writes no shared word, opened. -/
macro "local_finish " hp:ident : tactic =>
  `(tactic| (
      refine Inv.step_local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_v $hp
      · held_c $hp
      · fill_keep $hp))

set_option hygiene false in
/-- A pc that writes no shared word: `k`'s clauses after it by
arithmetic over its clauses before it. -/
macro "fs_local " hp:ident : tactic =>
  `(tactic| (gopen $hp; (try split); all_goals local_finish $hp))

set_option hygiene false in
/-- A load of a vnode word under the context's lock: the word is set
(`Inv.locked_full`), so the vnode read is one. `leq` is the clause
that names the lock's context. -/
macro "fs_ldnz " hp:ident leq:ident : tactic =>
  `(tactic| (
      gopen $hp
      have hnzl := h.locked_full k (by simp [holdsL, hCp, hCw, hRt, hSc, $hp:ident])
      simp only [full, $leq:ident] at hnzl
      refine Inv.step_local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_v $hp
      · held_c $hp
      · fill_keep $hp))

set_option hygiene false in
/-- A store nobody reads and nothing counts: the thread state, a flag. -/
macro "fs_irr " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c _ hr => by simp [readsAt] at hr) rfl ?_ ?_
        (h.excl_mono k _ ?_) ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_v $hp
      · held_c $hp
      · fill_keep $hp))

set_option hygiene false in
/-- This CPU's `current`, which only it reads. -/
macro "fs_cur " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c hck hr => ?_) rfl ?_ ?_ (h.excl_mono k _ ?_) ?_ ?_ ?_
      · simp [readsAt] at hr; exact h.id_ne hck hr.2.symm
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_v $hp
      · held_c $hp
      · fill_keep $hp))

set_option hygiene false in
/-- A release: the owner word only the holder's clauses read. -/
macro "fs_rel " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_irr h k _ _ _ _ (by decide) (fun c hck hr => ?_) rfl ?_ ?_ (h.excl_mono k _ ?_) ?_ ?_ ?_
      · obtain ⟨hh, e⟩ := rd_owner hr
        have hc := (h.glob c).holds hh
        rw [← e, g_holds] at hc
        exact h.id_ne hck (by omega)
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_v $hp
      · held_c $hp
      · fill_keep $hp))

set_option hygiene false in
/-- An acquire's exchange: on success the lock of the CPU's context. -/
macro "fs_acq " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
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
          simp only [stake, holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing,
                     $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
        · held_v $hp
        · held_c $hp
        · fill_keep $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- vnode_get's increment. -/
macro "fs_vget " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_vget h k _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_v $hp
      · held_c $hp
      · fill_keep $hp))

set_option hygiene false in
/-- vnode_put's exchange: on success the CPU's reference goes. -/
macro "fs_vput " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_vput h k _ _ _ e rfl ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · held_v $hp
        · held_c $hp
        · fill_keep $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The test's vnode made. -/
macro "fs_valloc " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_valloc h k _ _ e rfl ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · held_v $hp
        · held_c $hp
        · fill_keep $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- A slot store by the context's stake holder; `old` is the slot's value
before, from the holder's clauses. -/
macro "fs_slot " hp:ident tt:term:max jj:term:max old:term : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_slot h k _ $tt $jj _ _ (by omega) (by omega) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [stake, holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing,
                   $hp:ident] <;> (try cut_goal) <;> first | omega | simp_all
      · loc_close
      · glob_close
      · stake_mono $hp
      · intro x hx; have hold := $old; (try simp only [Nat.add_zero]); simp only [hold]; heldV_core $hp
      · held_c $hp
      · slot_nz $hp
      · fill_keep $hp))

set_option hygiene false in
/-- An offer to the box: on success the share is the box's. -/
macro "fs_box " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_box h k _ _ (by unfold NC; omega) e rfl ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · stake_mono $hp
        · held_v $hp
        · held_c $hp
        · fill_keep $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The take from the box. -/
macro "fs_take " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      have hbx := h.boxB
      unfold NC at hbx
      refine Inv.step_take h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_v $hp
      · held_c $hp
      · fill_keep $hp))

set_option hygiene false in
/-- fscontext_get's increment, of the CPU's own context. -/
macro "fs_get " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_get h k _ _ (by omega) (by unfold NC; omega) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
      · have e5 : (s.cpu k).l "fc" = (s.cpu k).l "tab" := by omega
        rw [e5]; exact count_tab (by omega)
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_v $hp
      · held_c $hp
      · fill_keep $hp))

set_option hygiene false in
/-- fscontext_put's exchange: on success a share fewer, the last making
the CPU the context's closer. -/
macro "fs_cput " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        have hsh : 1 ≤ (heldC (s.cpu k)).count ((s.cpu k).l "fc") := by
          have e5 : (s.cpu k).l "fc" = (s.cpu k).l "pt" := by omega
          rw [e5]; exact count_pos_of_mem (by simp [heldC, ptDropped, $hp:ident])
        have hlv := h.live_of_share (by omega) (by unfold NC; omega) k hsh
        refine Inv.step_cput h k _ _ _ e (by omega) (by unfold NC; omega) hsh rfl ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · intro t hs
          simp only [stake, holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing,
                     $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
        · held_v $hp
        · held_c $hp
        · fill_keep $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The allocator's claim: on success the context is the CPU's to make. -/
macro "fs_clive " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        have hd := h.dead _ (by omega) (by unfold NC; omega) e
        refine Inv.step_clive h k _ _ e (by omega) (by unfold NC; omega) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · intro t hs
          simp only [stake, holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing,
                     $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
        · held_v $hp
        · held_c $hp
        · fill_new $hp
        · fill_keep $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The allocator's count store. -/
macro "fs_refs1 " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_refs1 h k _ _ (by simp [allocWin, $hp:ident]) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · intro t hs
        simp only [stake, holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing,
                   $hp:ident] at hs ⊢ <;> (try cut_all) <;> first | omega | simp_all
      · held_v $hp
      · held_c $hp
      · fill_keep $hp))

set_option hygiene false in
/-- The free of a closed context. -/
macro "fs_free " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_free h k _ _ (by simp [tearing, $hp:ident]) rfl (fun j hj => by
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · simpa using g_tdZ0
          · exact g_tdZ1) rfl
        ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · stake_mono $hp
      · held_v $hp
      · held_c $hp
      · fill_gone $hp))

end Files.Fsc
