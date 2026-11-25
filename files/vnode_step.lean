-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode_data

/-!
# files/vnode_step.lean

The closers of files/vnode.lean's step theorem, one macro per kind of
instruction, in the shape of files/fscontext_step.lean's: `vn_local`
for a pc that writes no shared word; `vn_vget`, `vn_vput` and
`vn_vmake` for a vnode's count; `vn_extadd` and `vn_extsub`,
`vn_fextadd` and `vn_fextsub` for the references the test keeps
elsewhere; `vn_fget`, `vn_fput` and `vn_frefs1` for a file's count;
`vn_fclaim` and `vn_ffree` for the file allocator; `vn_fvset` and
`vn_fvtake` for a file's vnode word; `vn_mclaim`, `vn_mfree`,
`vn_mcov` and `vn_mroot` for a mount; `vn_tt` for a `while (1)`;
`vn_stk0`, `vn_push`, `vn_pop` and `vn_stkout` for the walk's frames.
files/vnode_regen.py writes the windows (vnode_w1..8.lean) that apply
them pc by pc.
-/

set_option warningAsError true
-- The closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Files.Vn
open Model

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
theorem cond_eq_true (c : Cpu) (a b : Expr) : (Cond.eval c (.eq a b) = true) = (a.eval c = b.eval c) := by
  simp [Cond.eval]
theorem cond_ne_true (c : Cpu) (a b : Expr) : (Cond.eval c (.ne a b) = true) = (a.eval c ≠ b.eval c) := by
  simp [Cond.eval]
theorem cond_and_true (c : Cpu) (a b : Cond) :
    (Cond.eval c (.and a b) = true) = (Cond.eval c a = true ∧ Cond.eval c b = true) := by
  simp [Cond.eval]
theorem cond_tt_true (c : Cpu) : (Cond.eval c .tt = true) = True := by simp [Cond.eval]
theorem cond_or_true (c : Cpu) (a b : Cond) :
    (Cond.eval c (.or a b) = true) = (Cond.eval c a = true ∨ Cond.eval c b = true) := by
  simp [Cond.eval]
theorem cond_lt_true (c : Cpu) (a b : Expr) : (Cond.eval c (.lt a b) = true) = (a.eval c < b.eval c) := by
  simp [Cond.eval]

/-- A compare-and-swap's test with the expected value evaluated,
instance and all (as `choose_eval`). -/
theorem ite_eval_lit {α : Type} (c : Cpu) (x m : Nat) (A B : α) :
    (if x = Expr.eval c (.lit m) then A else B) = (if x = m then A else B) := rfl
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
/-- The same of a bound that is a local and a literal (the pop's
`sq`, below the frames' number and one). -/
theorem choose_eval_add (c : Cpu) (v m : Nat) (y : String) :
    (if v < Expr.eval c (.add (.var y) (.lit m)) then v else 0) = (if v < c.l y + m then v else 0) := rfl

/-- The cut of a goal about the new record: the ranges that exclude
the pc reduced to `True`, the rest to their facts, the locals' updates
opened. -/
macro "cut_goal" : tactic =>
  `(tactic| simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
                       and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
                       or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
                       Nat.le_refl, NV, NF, NM, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                       upd_apply, String.reduceEq, ite_true, ite_false, ite_true', ite_false', ite_le', ite_lt', count_ite,
                       Store.set_def, and_imp])

/-- The cut of a goal and its hypotheses together (a stake's premise and
conclusion). -/
macro "cut_all" : tactic =>
  `(tactic| simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
                       and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
                       or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
                       Nat.le_refl, NV, NF, NM, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true,
                       Bool.or_eq_true, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                       upd_apply, String.reduceEq, ite_true, ite_false, ite_true', ite_false'] at *)

set_option hygiene false in
/-- The count of one CPU's held list at a pc, before against after: the
lists opened at the numeral pc, each element's test split, and the
arithmetic left to omega with the pc's facts. The goal is any equation
of counts and tests of `x`, `x` introduced. -/
macro "held_core " hp:ident : tactic =>
  `(tactic| (
    simp only [heldV, heldL, heldW1, heldW2, heldP, heldS, heldF, putHeld, $hp:ident] <;> (try cut_goal) <;>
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
    (try simp only [putHeld, $hp:ident]) <;> (try cut_goal) <;>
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
macro "heldF_core " hp:ident : tactic =>
  `(tactic| first
     | held_via heldF_split heldF_sub hHF hHFs (heldF_open) (held_fin $hp)
     | held_via heldF_split heldF_sub hHF2 hHFs2 (heldF_open) (held_fin $hp)
     | held_core $hp)

set_option hygiene false in
/-- The vnodes and the files held: the same count where the window
says the list is unchanged (`hHV0`, given only where the goal is
that equation, and looked up before the lemma is tried: files/
fdg_step.lean, `held_f`), else by the entries excepted. -/
macro "held_v " hp:ident : tactic =>
  `(tactic| first
     | (have hk0 := hHV0; refine heldV_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (have hk0 := hHV02; refine heldV_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (intro x hx; heldV_core $hp))
set_option hygiene false in
macro "held_f " hp:ident : tactic =>
  `(tactic| first
     | (have hk0 := hHF0; refine heldF_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (have hk0 := hHF02; refine heldF_cnt hk0 $hp rfl ?_ rfl; frame_l)
     | (intro x hx; heldF_core $hp))

/-- The hypotheses for a step at a numeral pc: `k`'s clauses that are
in force there, taken by name in the window (`have l_bNf := (h.loc
k).bNf`, files/vnode_regen.py lists them from the invariant's text)
and cut here: the ranges decided, the roles opened (`hp` itself is
kept). -/
syntax "cut_at " ident (ppSpace colGt ident)+ : tactic
macro_rules
  | `(tactic| cut_at $hp $hs*) =>
    `(tactic| simp only [$hp:ident, allocWin, fillLive, tearA, tearB, mfill, rdRoot, rdCov,
               Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceAdd, true_and, and_true, false_and,
               and_false, true_implies, false_implies, implies_true, and_self, or_false, false_or,
               or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, Nat.lt_irrefl,
               Nat.le_refl, NV, NF, NM] at $hs:ident*)

/-- One clause of `LocOK` of the new record, at a numeral pc. -/
macro "loc_goal" : tactic => `(tactic| ((try cut_goal) <;> first | omega | simp_all))

/-- One clause of `GlobOK` of the new record. -/
macro "glob_goal" : tactic =>
  `(tactic| ((try simp only [allocWin, fillLive, tearA, tearB, mfill, rdRoot, rdCov]) <;> (try cut_goal) <;>
             first
             | omega
             | assumption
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
/-- `k`'s stakes in files after a step that takes none. -/
macro "fstake_mono0 " hp:ident : tactic =>
  `(tactic| (intro t hs
             simp only [fstake, allocWin, fillLive, tearA, tearB, $hp:ident] at hs ⊢ <;> (try cut_all) <;>
               first | exact hs | omega | simp_all))

set_option hygiene false in
/-- `k`'s filling of a mount after a step that claims none. -/
macro "mfill_mono0 " hp:ident : tactic =>
  `(tactic| (intro hm
             simp only [mfill, $hp:ident] at hm ⊢ <;> (try cut_all) <;>
               first | exact hm | omega | simp_all))

set_option hygiene false in
/-- The same two, by the window's checks of their text (`hSC`, `hMC`)
where the step passes them. -/
macro "fstake_mono " hp:ident : tactic =>
  `(tactic| first
     | (refine fstake_carry hSC $hp rfl ?_ rfl; frame_l)
     | (refine fstake_carry hSC2 $hp rfl ?_ rfl; frame_l)
     | fstake_mono0 $hp)
set_option hygiene false in
macro "mfill_mono " hp:ident : tactic =>
  `(tactic| first
     | (refine mfill_carry hMC $hp rfl ?_ rfl; frame_l)
     | (refine mfill_carry hMC2 $hp rfl ?_ rfl; frame_l)
     | mfill_mono0 $hp)

/-- The step at a numeral pc, opened: the pc's instruction and its
effect, the branch conditions and `choose` bounds as propositions. -/
macro "gopen " hp:ident : tactic =>
  `(tactic| step_simp $hp prog_eq with [progL, ↓choose_eval, ↓choose_eval_add, ↓cond_eq_true, ↓cond_ne_true,
                                         ↓cond_and_true, ↓cond_or_true, ↓cond_lt_true, ↓cond_tt_true,
                                         ↓ite_eval_lit, ↓ite_eval_var])

/-- A compare-and-swap's step, opened only as far as the instruction and
its `if` on the store, lifted and split while its instance still
matches its condition; each arm then opens the expressions. -/
macro "gopen_cas " hp:ident : tactic =>
  `(tactic| (simp only [step, prog_eq, progL, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
      refine Inv.step_local h k _ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
/-- A pc that writes no shared word: `k`'s clauses after it by
arithmetic over its clauses before it. -/
macro "vn_local " hp:ident : tactic =>
  `(tactic| (gopen $hp; (try split); all_goals local_finish $hp))

set_option hygiene false in
/-- A loop's `while (1)`: the branch is always taken into the body,
so the arm that leaves is not a case. -/
macro "vn_tt " hp:ident : tactic =>
  `(tactic| (gopen $hp; (try simp only [eq_self, ite_true, ↓reduceIte]); local_finish $hp))

set_option hygiene false in
/-- The walk's frames made: none is open. -/
macro "vn_stk0 " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_local h k _ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · intro x hx
        have e : (stackList 0).count x = 0 := by rw [stackList_zero]; rfl
        heldV_core $hp
      · held_f $hp))

set_option hygiene false in
/-- The walk's return, the last drop having answered NULL: no frame
is open (`stkZ`), and from here there are none. -/
macro "vn_stkout " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_local h k _ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · intro x hx
        have e : (stackList ((s.cpu k).l "stk")).count x = 0 := by rw [l_stkZ, stackList_zero]; rfl
        heldV_core $hp
      · held_f $hp))

set_option hygiene false in
/-- A pop's or a drop's last instruction: the newest frame's link is
the CPU's own (`lnk`), the rest are the frames (`count_pop_eq`,
`count_pop_ne`, from `popEq`, `lnkB` and `popNZ`). -/
macro "vn_pop " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_local h k _ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · intro x hx
        by_cases hlx : (s.cpu k).l "lnk" = x
        · have e := count_pop_eq l_popEq l_lnkB (by omega) hlx
          heldV_core $hp
        · have e := count_pop_ne l_popEq l_lnkB l_popNZ hlx
          heldV_core $hp
      · held_f $hp))

set_option hygiene false in
/-- A push: the reference to the link `w` is the new frame's. -/
macro "vn_push " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_local h k _ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · intro x hx
        by_cases hwx : (s.cpu k).l "w" = x
        · have e := count_push_eq (m := (s.cpu k).l "stk") l_wNZ l_pushB hwx
          heldV_core $hp
        · have e := count_push_ne (m := (s.cpu k).l "stk") l_wNZ l_pushB hwx
          heldV_core $hp
      · held_f $hp))

set_option hygiene false in
/-- vnode_get's increment. -/
macro "vn_vget " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_vget h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
/-- vnode_put's exchange: on success the CPU's reference goes. -/
macro "vn_vput " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_vput h k _ _ _ e ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · fstake_mono $hp
        · mfill_mono $hp
        · held_v $hp
        · held_f $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- A vnode made, by a filesystem. -/
macro "vn_vmake " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_vmake h k _ _ e ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · fstake_mono $hp
        · mfill_mono $hp
        · held_v $hp
        · held_f $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- A reference handed to the rest of the kernel. -/
macro "vn_extadd " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_extadd h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
/-- A reference taken back from the rest of the kernel. -/
macro "vn_extsub " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_extsub h k _ _ _ e (by omega) ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · fstake_mono $hp
        · mfill_mono $hp
        · held_v $hp
        · held_f $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
macro "vn_fextadd " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_fextadd h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
macro "vn_fextsub " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        refine Inv.step_fextsub h k _ _ _ e (by omega) ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · fstake_mono $hp
        · mfill_mono $hp
        · held_v $hp
        · held_f $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- file_get's increment, of the file in the CPU's hand. -/
macro "vn_fget " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_fget h k _ _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have e5 : (s.cpu k).l "f" = (s.cpu k).l "hf" := by omega
        rw [e5]; exact count_hf _
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
/-- file_put's exchange: on success a reference fewer, the last making
the CPU the file's closer. `x` is the local that names the file. -/
macro "vn_fput " hp:ident x:str : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        have hsh : 1 ≤ (heldF (s.cpu k)).count ((s.cpu k).l $x) :=
          count_pos_of_mem (by simp [heldF, putHeld, $hp:ident])
        have hlv := h.live_of_share (by omega) k hsh
        refine Inv.step_fput h k _ _ _ e (by omega) hsh ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · intro t hs
          simp only [fstake, allocWin, fillLive, tearA, tearB, $hp:ident] at hs ⊢ <;> (try cut_all) <;>
            first | omega | simp_all
        · mfill_mono $hp
        · held_v $hp
        · held_f $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The allocator's count store. -/
macro "vn_frefs1 " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_frefs1 h k _ _ (by simp [allocWin, $hp:ident]) rfl ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
/-- The allocator's claim: on success the file is the CPU's to make. -/
macro "vn_fclaim " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        have hd := h.fdead _ (by omega) e
        refine Inv.step_fclaim h k _ _ e ?_ ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · intro t hs
          simp only [fstake, allocWin, fillLive, tearA, tearB, $hp:ident] at hs ⊢ <;> (try cut_all) <;>
            first | omega | simp_all
        · mfill_mono $hp
        · held_v $hp
        · held_f $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The free of a closed file: `st` is the closer's stake, `hz` that
the file has no reference and names no vnode. -/
macro "vn_ffree " hp:ident st:term:max hz:term : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_ffree h k _ _ $st $hz ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
/-- A store to a file's vnode word by the CPU with the stake `st`;
`old` is the word's value before where the clauses give it. -/
macro "vn_fvset " hp:ident st:term:max old:term : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_fv h k _ _ _ $st (by unfold NF; omega) ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · intro x hx; have hold := $old; simp only [hold]; heldV_core $hp
      · held_f $hp))

set_option hygiene false in
/-- The closer's exchange of a file's vnode word for NULL: the word's
reference is now the CPU's. -/
macro "vn_fvtake " hp:ident st:term : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_fv h k _ _ _ $st (by unfold NF; omega) ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
/-- The mount allocator's claim. -/
macro "vn_mclaim " hp:ident : tactic =>
  `(tactic| (
      gopen_cas $hp
      next e =>
        garm e
        have hd := h.mdead _ (by omega) e
        refine Inv.step_mclaim h k _ _ e (fun _ => by simp [upd_apply]) ?_ ?_ ?_ ?_ ?_
        · loc_close
        · glob_close
        · fstake_mono $hp
        · held_v $hp
        · held_f $hp
      next e =>
        garm e
        local_finish $hp))

set_option hygiene false in
/-- The free of a mount the filesystem refused. -/
macro "vn_mfree " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_mfree h k _ _ (Or.inr ⟨by omega, by omega⟩) rfl (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
/-- The store of a mount's covered vnode. -/
macro "vn_mcov " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_mcov h k _ _ _ (Or.inr ⟨by omega, by omega⟩) rfl (by omega) (by unfold NM; omega)
        ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

set_option hygiene false in
/-- The store of a mount's root. -/
macro "vn_mroot " hp:ident : tactic =>
  `(tactic| (
      gopen $hp
      refine Inv.step_mroot h k _ _ _ (Or.inr ⟨by omega, by omega⟩) rfl (by unfold NM; omega) ?_ ?_ ?_ ?_ ?_ ?_
      · loc_close
      · glob_close
      · fstake_mono $hp
      · mfill_mono $hp
      · held_v $hp
      · held_f $hp))

end Files.Vn
