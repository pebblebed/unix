-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.proc_tree_ops

/-!
# proc/proc_tree_frame.lean

The frame of the parentage tree's sections: a section's guarded run
(model/Run.lean, `Wp`) from one memory is its run from the memory
another CPU's step outside the sections leaves, to memories that
differ by that same step.

A section reads the words under the lock (`lockWord`) and writes
three more blind: `used` of a group record it frees, `trun` and
`tgrp` of a thread record it makes runnable. Another CPU writes those
words outside the lock, so each blind write carries a guard, in the
memory it executes in and over the other CPUs' views: the group
record is allocated and in no other hand (`GU`); the thread record is
allocated, not marked, and no other CPU's in any way (`GT`). A step
of another CPU (`Env`) never writes a cell whose guard holds, and
keeps the guard (`Env.gu`, `Env.gt`); so the two runs stay in step
(`G.sim`), and `frame` is `Wp.sim` at that.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model Model.Run

/-! ## The guard -/

def isLit : Expr → Nat → Bool
  | .lit n, m => n == m
  | _, _ => false

/-- An instruction a section's body may hold. -/
def secOK : Instr → Bool
  | .assign _ _ => true
  | .load _ r => lockWord r.name
  | .store r _ => lockWord r.name
  | .xchg _ r e => (r.name == "used" && isLit e 0) || (r.name == "trun" && isLit e 1) || r.name == "tgrp"
  | .br _ _ | .jmp _ | .label _ | .prim _ => true
  | _ => false

/-- Group record `i` may be freed by `me`. -/
def GU {n : Nat} (V : Fin n → View) (me : Fin n) (g : Store) (i : Nat) : Prop :=
  i ≠ 0 ∧ g "used" i = 1 ∧ ∀ k, k ≠ me → (V k).hand ≠ i

/-- Thread record `i` may be made runnable by `me`. -/
def GT {n : Nat} (V : Fin n → View) (me : Fin n) (g : Store) (i : Nat) : Prop :=
  i ≠ 0 ∧ g "trun" i = 0 ∧ g "tused" i = 1 ∧
    ∀ k, k ≠ me → (V k).thand ≠ i ∧ (V k).tdead ≠ i ∧ (V k).run ≠ i

/-- What allows an instruction of `me`'s section. -/
def G {n : Nat} (V : Fin n → View) (me : Fin n) (g : Store) (c : Cpu) (ins : Instr) : Prop :=
  secOK ins = true ∧
  match ins with
  | .xchg _ r _ => (r.name = "used" → GU V me g (r.eval c)) ∧ (r.name ≠ "used" → GT V me g (r.eval c))
  | _ => True

/-! ## Another CPU's step against the guard -/

theorem lockWord_ne {x : String} (hx : lockWord x = true) :
    x ≠ "tused" ∧ x ≠ "used" ∧ x ≠ "trun" ∧ x ≠ "tgrp" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hx; decide)

theorem lock_tree {x : String} (hx : lockWord x = true) : treeWord x = true := by
  simp [treeWord, hx]

theorem set_comm (g : Store) {x y : String} {i j : Nat} (a b : Nat) (h : x ≠ y ∨ i ≠ j) :
    (g.set x i a).set y j b = (g.set y j b).set x i a := by
  funext n k
  simp only [Store.set_def]
  by_cases h1 : n = y ∧ k = j
  · by_cases h2 : n = x ∧ k = i
    · obtain ⟨e1, e2⟩ := h1
      obtain ⟨e3, e4⟩ := h2
      rcases h with h | h
      · exact absurd (e3.symm.trans e1) h
      · exact absurd (e4.symm.trans e2) h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_left_of_eq_true _ _ (eq_true h1)]
  · by_cases h2 : n = x ∧ k = i
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h1)]

variable {n : Nat} {j me : Fin n} {g g' : Store} {V V' : Fin n → View}

/-- A step outside the sections leaves the words under the lock. -/
theorem Env.lock_eq (h : Env j g V g' V') {x : String} (hx : lockWord x = true) (i : Nat) :
    g' x i = g x i := by
  obtain ⟨n1, n2, n3, n4⟩ := lockWord_ne hx
  cases h with
  | other hs => exact hs x i (lock_tree hx)
  | allocT m hm => simp [n1]
  | freeT hm => simp [n1]
  | allocP p hp => simp [n2]
  | freeP hp => simp [n2]
  | take a ha h1 => simp [n3]
  | grp v hv => rfl
  | dead hm => simp [n3]
  | unboot => rfl

theorem Same.set {g g' : Store} (hs : Same g g') (x : String) (i v : Nat) :
    Same (g.set x i v) (g'.set x i v) := by
  intro y k hy
  simp only [Store.set_def]
  by_cases h : y = x ∧ k = i
  · simp [h]
  · simp [h, hs y k hy]

/-- A section's store to a word under the lock, on both sides. -/
theorem Env.set_lock (h : Env j g V g' V') {x : String} (hx : lockWord x = true) (i v : Nat) :
    Env j (g.set x i v) V (g'.set x i v) V' := by
  obtain ⟨n1, n2, n3, n4⟩ := lockWord_ne hx
  cases h with
  | other hs => exact .other (hs.set x i v)
  | allocT m hm =>
    rw [set_comm g 1 v (Or.inl n1.symm)]
    exact .allocT m (by simpa [n1.symm] using hm)
  | freeT hm =>
    rw [set_comm g 0 v (Or.inl n1.symm)]
    exact .freeT hm
  | allocP p hp =>
    rw [set_comm g 1 v (Or.inl n2.symm)]
    exact .allocP p (by simpa [n2.symm] using hp)
  | freeP hp =>
    rw [set_comm g 0 v (Or.inl n2.symm)]
    exact .freeP hp
  | take a ha h1 =>
    rw [set_comm g 2 v (Or.inl n3.symm)]
    exact .take a ha (by simpa [n3.symm] using h1)
  | grp w hw => exact .grp w (by simpa [n4.symm] using hw)
  | dead hm =>
    rw [set_comm g 0 v (Or.inl n3.symm)]
    exact .dead hm
  | unboot => exact .unboot

/-- A step of another CPU against the guard of a group record's free:
the guard holds after it, the cell is as it was, and the free can be
made on both sides. -/
theorem Env.gu (h : Env j g V g' V') (hj : j ≠ me) {i : Nat} (hg : GU V me g i) :
    GU V' me g' i ∧ g' "used" i = g "used" i ∧
      ∀ v, Env j (g.set "used" i v) V (g'.set "used" i v) V' := by
  obtain ⟨i0, iu, ih⟩ := hg
  have keep : ∀ w : View, w.hand = (V j).hand → ∀ k, k ≠ me → (Model.upd V j w k).hand ≠ i :=
    fun w hw k hk => by rw [updV_keep V j w (·.hand) hw k]; exact ih k hk
  cases h with
  | other hs =>
    have e := hs "used" i rfl
    exact ⟨⟨i0, by rw [e]; exact iu, ih⟩, e, fun v => .other (hs.set _ i v)⟩
  | allocT m hm =>
    refine ⟨⟨i0, by simpa using iu, keep _ rfl⟩, by simp, fun v => ?_⟩
    rw [set_comm g 1 v (Or.inl (by decide))]
    exact .allocT m (by simpa using hm)
  | freeT hm =>
    refine ⟨⟨i0, by simpa using iu, keep _ rfl⟩, by simp, fun v => ?_⟩
    rw [set_comm g 0 v (Or.inl (by decide))]
    exact .freeT hm
  | allocP p hp =>
    have hip : i ≠ p := fun e => by rw [e, hp] at iu; cases iu
    refine ⟨⟨i0, by simpa [hip] using iu, fun k hk => ?_⟩, by simp [hip], fun v => ?_⟩
    · by_cases hkj : k = j
      · subst hkj; simp only [upd_same]; exact fun e => hip e.symm
      · rw [upd_ne _ _ _ _ hkj]; exact ih k hk
    · rw [set_comm g 1 v (Or.inr hip.symm)]
      exact .allocP p (by simpa [hip.symm] using hp)
  | freeP hp =>
    have hip : i ≠ (V j).hand := fun e => ih j hj e.symm
    refine ⟨⟨i0, by simpa [hip] using iu, fun k hk => ?_⟩, by simp [hip], fun v => ?_⟩
    · by_cases hkj : k = j
      · subst hkj; simp only [upd_same]; exact fun e => i0 e.symm
      · rw [upd_ne _ _ _ _ hkj]; exact ih k hk
    · rw [set_comm g 0 v (Or.inr hip.symm)]
      exact .freeP hp
  | take a ha h1 =>
    refine ⟨⟨i0, by simpa using iu, keep _ rfl⟩, by simp, fun v => ?_⟩
    rw [set_comm g 2 v (Or.inl (by decide))]
    exact .take a ha (by simpa using h1)
  | grp w hw =>
    exact ⟨⟨i0, iu, keep _ rfl⟩, rfl, fun v => .grp w (by simpa using hw)⟩
  | dead hm =>
    refine ⟨⟨i0, by simpa using iu, keep _ rfl⟩, by simp, fun v => ?_⟩
    rw [set_comm g 0 v (Or.inl (by decide))]
    exact .dead hm
  | unboot => exact ⟨⟨i0, iu, keep _ rfl⟩, rfl, fun v => .unboot⟩

/-- The same against the guard of a thread record's two writes. -/
theorem Env.gt (h : Env j g V g' V') (hj : j ≠ me) {i : Nat} (hg : GT V me g i) :
    GT V' me g' i ∧ g' "trun" i = g "trun" i ∧ g' "tgrp" i = g "tgrp" i ∧
      (∀ v, Env j (g.set "trun" i v) V (g'.set "trun" i v) V') ∧
      (∀ v, Env j (g.set "tgrp" i v) V (g'.set "tgrp" i v) V') := by
  obtain ⟨i0, it, iu, iv⟩ := hg
  obtain ⟨j1, j2, j3⟩ := iv j hj
  have keep : ∀ w : View, w.thand = (V j).thand → w.tdead = (V j).tdead → w.run = (V j).run →
      ∀ k, k ≠ me → (Model.upd V j w k).thand ≠ i ∧ (Model.upd V j w k).tdead ≠ i ∧ (Model.upd V j w k).run ≠ i :=
    fun w h1 h2 h3 k hk => by
      rw [updV_keep V j w (·.thand) h1 k, updV_keep V j w (·.tdead) h2 k,
        updV_keep V j w (·.run) h3 k]
      exact iv k hk
  have chg : ∀ w : View, w.thand ≠ i → w.tdead ≠ i → w.run ≠ i →
      ∀ k, k ≠ me → (Model.upd V j w k).thand ≠ i ∧ (Model.upd V j w k).tdead ≠ i ∧ (Model.upd V j w k).run ≠ i :=
    fun w h1 h2 h3 k hk => by
      by_cases hkj : k = j
      · subst hkj; simp only [upd_same]; exact ⟨h1, h2, h3⟩
      · rw [upd_ne _ _ _ _ hkj]; exact iv k hk
  cases h with
  | other hs =>
    have e1 := hs "trun" i rfl
    have e2 := hs "tused" i rfl
    exact ⟨⟨i0, by rw [e1]; exact it, by rw [e2]; exact iu, iv⟩, e1, hs "tgrp" i rfl,
      fun v => .other (hs.set _ i v), fun v => .other (hs.set _ i v)⟩
  | allocT m hm =>
    have him : i ≠ m := fun e => by rw [e, hm] at iu; cases iu
    refine ⟨⟨i0, by simpa using it, by simpa [him] using iu, chg _ (fun e => him e.symm) j2 j3⟩,
      by simp, by simp, fun v => ?_, fun v => ?_⟩
    · rw [set_comm g 1 v (Or.inl (by decide))]; exact .allocT m (by simpa using hm)
    · rw [set_comm g 1 v (Or.inl (by decide))]; exact .allocT m (by simpa using hm)
  | freeT hm =>
    have him : i ≠ (V j).thand := fun e => j1 e.symm
    refine ⟨⟨i0, by simpa using it, by simpa [him] using iu, chg _ (fun e => i0 e.symm) j2 j3⟩,
      by simp, by simp, fun v => ?_, fun v => ?_⟩
    · rw [set_comm g 0 v (Or.inl (by decide))]; exact .freeT hm
    · rw [set_comm g 0 v (Or.inl (by decide))]; exact .freeT hm
  | allocP p hp =>
    refine ⟨⟨i0, by simpa using it, by simpa using iu, keep _ rfl rfl rfl⟩, by simp, by simp,
      fun v => ?_, fun v => ?_⟩
    · rw [set_comm g 1 v (Or.inl (by decide))]; exact .allocP p (by simpa using hp)
    · rw [set_comm g 1 v (Or.inl (by decide))]; exact .allocP p (by simpa using hp)
  | freeP hp =>
    refine ⟨⟨i0, by simpa using it, by simpa using iu, keep _ rfl rfl rfl⟩, by simp, by simp,
      fun v => ?_, fun v => ?_⟩
    · rw [set_comm g 0 v (Or.inl (by decide))]; exact .freeP hp
    · rw [set_comm g 0 v (Or.inl (by decide))]; exact .freeP hp
  | take a ha h1 =>
    have hia : i ≠ a := fun e => by rw [e, h1] at it; cases it
    refine ⟨⟨i0, by simpa [hia] using it, by simpa using iu, chg _ j1 j2 (fun e => hia e.symm)⟩,
      by simp [hia], by simp, fun v => ?_, fun v => ?_⟩
    · rw [set_comm g 2 v (Or.inr hia.symm)]; exact .take a ha (by simpa [hia.symm] using h1)
    · rw [set_comm g 2 v (Or.inl (by decide))]; exact .take a ha (by simpa using h1)
  | grp w hw =>
    exact ⟨⟨i0, it, iu, keep _ rfl rfl rfl⟩, rfl, rfl, fun v => .grp w (by simpa using hw),
      fun v => .grp w (by simpa [j3] using hw)⟩
  | dead hm =>
    have him : i ≠ (V j).tdead := fun e => j2 e.symm
    refine ⟨⟨i0, by simpa [him] using it, by simpa using iu, chg _ (fun e => him e.symm)
      (fun e => i0 e.symm) j3⟩, by simp [him], by simp, fun v => ?_, fun v => ?_⟩
    · rw [set_comm g 0 v (Or.inr him.symm)]; exact .dead hm
    · rw [set_comm g 0 v (Or.inl (by decide))]; exact .dead hm
  | unboot => exact ⟨⟨i0, it, iu, keep _ rfl rfl rfl⟩, rfl, rfl, fun v => .unboot, fun v => .unboot⟩

/-! ## The frame -/

/-- A guarded instruction keeps two memories a step of another CPU
apart, and does the same to its CPU from either. -/
theorem G.sim (hj : j ≠ me) (g g' : Store) (c : Cpu) (ins : Instr) (he : Env j g V g' V')
    (_ : seqInstr ins = true) (hg : G V me g c ins) :
    G V' me g' c ins ∧ (execInstr g' c 0 ins).2 = (execInstr g c 0 ins).2 ∧
      Env j (execInstr g c 0 ins).1 V (execInstr g' c 0 ins).1 V' := by
  obtain ⟨hs, hx⟩ := hg
  cases ins with
  | assign x e => exact ⟨⟨hs, trivial⟩, rfl, he⟩
  | load x r =>
    have := he.lock_eq (by simpa [secOK] using hs) (r.eval c)
    exact ⟨⟨hs, trivial⟩, by simp [execInstr, this], he⟩
  | store r e => exact ⟨⟨hs, trivial⟩, rfl, he.set_lock (by simpa [secOK] using hs) _ _⟩
  | xchg x r e =>
    simp only at hx
    by_cases hu : r.name = "used"
    · obtain ⟨a, b, d⟩ := he.gu hj (hx.1 hu)
      refine ⟨⟨hs, fun _ => a, fun hn => absurd hu hn⟩, ?_, ?_⟩
      · simp only [execInstr, hu, b]
      · simp only [execInstr, hu]; exact d _
    · obtain ⟨a, b1, b2, d1, d2⟩ := he.gt hj (hx.2 hu)
      have hw : r.name = "trun" ∨ r.name = "tgrp" := by
        simp only [secOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with (⟨h, -⟩ | ⟨h, -⟩) | h
        · exact absurd h hu
        · exact Or.inl h
        · exact Or.inr h
      refine ⟨⟨hs, fun h => absurd h hu, fun _ => a⟩, ?_, ?_⟩
      · rcases hw with hw | hw <;> simp only [execInstr, hw, b1, b2]
      · rcases hw with hw | hw <;> simp only [execInstr, hw]
        · exact d1 _
        · exact d2 _
  | br cnd t => exact ⟨⟨hs, trivial⟩, rfl, he⟩
  | jmp t => exact ⟨⟨hs, trivial⟩, rfl, he⟩
  | label s => exact ⟨⟨hs, trivial⟩, rfl, he⟩
  | prim s => exact ⟨⟨hs, trivial⟩, rfl, he⟩
  | fetchAdd x r e => simp [secOK] at hs
  | cas x r a b => simp [secOK] at hs
  | choose x b => simp [secOK] at hs
  | fence => simp [secOK] at hs
  | switch a b => simp [secOK] at hs
  | ctxinit a b => simp [secOK] at hs

/-- The frame: a section's run from `g` under the views `V` is its
run from the memory and views a step of another CPU leaves, to a
memory the same step apart. -/
theorem frame {prog : List Instr} (hj : j ≠ me) (he : Env j g V g' V') {m : Nat} {c : Cpu}
    {post : Store × Cpu → Prop} (hw : Wp prog (G V me) m (g, c) post) :
    Wp prog (G V' me) m (g', c) (fun s' => ∃ g1, Env j g1 V s'.1 V' ∧ post (g1, s'.2)) :=
  Wp.sim (R := fun a b => Env j a V b V') (G.sim hj) he hw

/-- info: 'Proc.Tree.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame

end Proc.Tree
