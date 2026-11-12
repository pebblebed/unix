-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_j

/-!
# files/walk_facts.lean

What files/walk_own.lean's steps use: the form of a step's claim
(`Nx`), the choices the theorem is about (`Fair`), the step's answer
case by case (`st_*`), the answer of the whole walk from a turn's
(`a_*`), and the mount table's readers under `Boot` (`dd_*`,
`down_*`); and the two tactics that open a step and close one that
only carries its facts along.
-/

set_option warningAsError true

namespace Files.Walk
open Model Files.Naming

/-- `Jp` of a CPU and a memory. -/
def Jg (E : Env) (K : Kc) (G : Gh) (g : Store) (c : Cpu) : Prop :=
  Jp E K G c.pc c.l (g "ws_p" K.X) (g "ws_comp" K.X) (g "ws_len" K.X) (g "ws_end" K.X)

/-- After the instruction, `Jp` again, in this turn or the next. -/
def Nx (E : Env) (K : Kc) (g : Store) (c : Cpu) (v : Nat) (ins : Instr) : Prop :=
  ∃ G', Jg E K G' (execInstr g c v ins).1 (execInstr g c v ins).2

/-- Memory nobody writes is as it was. -/
def RO (E : Env) (g : Store) : Prop :=
  g "pbyte" = E.g0 "pbyte" ∧ g "isdir" = E.g0 "isdir" ∧ g "mcov" = E.g0 "mcov" ∧ g "mroot" = E.g0 "mroot"

/-- The choices are the filesystem's and the mount table's answers. -/
def Fair (E : Env) (g : Store) (c : Cpu) (v : Nat) : Prop :=
  ((c.pc = 159 ∨ c.pc = 177) → v = E.ra (c.l "dir")) ∧
  (c.pc = 182 → v = E.lk (c.l "dir") (bytesAt g (c.l "name") (c.l "len"))) ∧
  (c.pc = 200 → v = E.cv (c.l "w"))

/-- The answers name vnodes and mounts the model has. -/
def InRange (E : Env) : Prop := (∀ d nm, E.lk d nm < 4) ∧ (∀ x, E.ra x < 3) ∧ (∀ x, E.cv x < 3)

variable {E : Env} {K : Kc} {G : Gh}

theorem isdir_true (v : Nat) : E.W.isdir v = true ↔ E.g0 "isdir" v ≠ 0 := by simp [Env.W]
theorem isdir_false (v : Nat) : E.W.isdir v = false ↔ E.g0 "isdir" v = 0 := by simp [Env.W]

/-! ## The step's answer -/

theorem st_notdir (h : E.g0 "isdir" G.cur = 0) : ST E K G = .error .notdir := by
  simp [ST, Naming.stepL, isdir_false, h]

theorem st_self (h : E.g0 "isdir" G.cur ≠ 0) (h2 : G.wd = DOT ∨ (G.wd = DOTDOT ∧ G.cur = K.root)) :
    ST E K G = .ok G.cur := by
  have hd : ¬ (E.W.isdir G.cur = false) := by rw [isdir_false]; exact h
  rcases h2 with h2 | h2
  · simp [ST, Naming.stepL, hd, h2]
  · have hd' : E.W.isdir K.root = true := by rw [← h2.2, isdir_true]; exact h
    simp [ST, Naming.stepL, h2.1, h2.2, DOT, DOTDOT, hd']

theorem st_look (h : E.g0 "isdir" G.cur ≠ 0) (h1 : G.wd ≠ DOT) (h2 : ¬ (G.wd = DOTDOT ∧ G.cur = K.root)) :
    ST E K G = if E.lk (Dd E G) G.wd = 0 then .error (.fs 1)
      else .ok ((E.W.down (E.lk (Dd E G) G.wd)).getD (E.lk (Dd E G) G.wd)) := by
  have hd : ¬ (E.W.isdir G.cur = false) := by rw [isdir_false]; exact h
  unfold ST Naming.stepL
  simp only [hd, h1, h2, ite_false]
  show (match E.W.child (Dd E G) G.wd with | .error e => Except.error e | .ok w => _) = _
  by_cases hl : E.lk (Dd E G) G.wd = 0 <;> simp [Env.W, hl]

/-! ## The walk's answer, from a turn's -/

theorem a_end (h : It E K G) (hr : G.rem = []) : K.A = .ok G.cur := by
  rw [← h.2, hr, loopA_nil]

theorem a_long (h : It E K G) (hr : G.rem ≠ []) (hl : 255 < G.wd.length) :
    K.A = .error (if E.g0 "isdir" G.cur ≠ 0 then .toolong else .notdir) := by
  rw [← h.2, loopA_step _ _ _ _ hr]
  have : NAME_MAX < (word G.rem).length := hl
  by_cases hd : E.g0 "isdir" G.cur = 0 <;> simp [this, isdir_true, hd]

theorem a_step (h : It E K G) (hr : G.rem ≠ []) (hl : ¬ 255 < G.wd.length) :
    K.A = match ST E K G with
      | .error e => .error e
      | .ok v =>
        if G.rest = [] then (if G.aw ≠ [] ∧ E.g0 "isdir" v = 0 then .error .notdir else .ok v)
        else loopA E.W K.root v G.rest := by
  rw [← h.2, loopA_step _ _ _ _ hr]
  have : ¬ NAME_MAX < (word G.rem).length := hl
  simp only [this, ite_false, isdir_false]
  rfl

/-! ## The mount table -/

theorem dd_flat (h : E.ra G.cur = 0) : Dd E G = G.cur := by simp [Dd, Env.W, h]

theorem dd_none (h : E.g0 "mcov" (E.ra G.cur) = 0) : Dd E G = G.cur := by
  unfold Dd; split <;> simp [Env.W, h]

theorem dd_up (hw : G.wd = DOTDOT) (h1 : E.ra G.cur ≠ 0) (h2 : E.g0 "mcov" (E.ra G.cur) ≠ 0) :
    Dd E G = E.g0 "mcov" (E.ra G.cur) := by simp [Dd, Env.W, hw, h1, h2]

/-- A mountpoint is the root of no mount. -/
theorem up_flat (hB : Boot E.W K.root) (h1 : E.ra G.cur ≠ 0) (h2 : E.g0 "mcov" (E.ra G.cur) ≠ 0) :
    E.ra (E.g0 "mcov" (E.ra G.cur)) = 0 := by
  have hu : E.W.up G.cur = some (E.g0 "mcov" (E.ra G.cur)) := by simp [Env.W, h1, h2]
  have hc := hB.covered _ _ hu
  refine Classical.byContradiction (fun hn => hc (hB.flat _ ?_))
  simpa [Env.W] using hn

theorem down_none (h : E.cv w = 0) : (E.W.down w).getD w = w := by simp [Env.W, h]
theorem down_zero (h : E.g0 "mroot" (E.cv w) = 0) : (E.W.down w).getD w = w := by simp [Env.W, h]
theorem down_some (h1 : E.cv w ≠ 0) (h2 : E.g0 "mroot" (E.cv w) ≠ 0) :
    (E.W.down w).getD w = E.g0 "mroot" (E.cv w) := by simp [Env.W, h1, h2]

/-! ## The steps that are more than a frame -/

variable {l : L} {P C N En : Nat}

theorem store_ite (b : Prop) [Decidable b] (g g' : Store) (w : String) (i : Nat) :
    (if b then g else g') w i = if b then g w i else g' w i := by split <;> rfl

theorem cas_other (b : Prop) [Decidable b] (g : Store) (a : String) (i v : Nat) (w : String) (j : Nat)
    (h : w ≠ a) : (if b then g.set a i v else g) w j = g w j := by
  split
  · simp [Store.set_def, h]
  · rfl

theorem post_ok {v : Nat} (h : K.A = .ok v) (hr : l "r" = 0) (hw : l "w" = v) : Post K l := by
  simp [Post, h, hr, hw]

theorem post_err {e : Err} (h : K.A = .error e) (hr : l "r" = code e) : Post K l := by
  simp [Post, h, hr]

theorem b18_head (hA : walkP E.W K.root K.start K.s = K.A) (h : B18 E K l P) (hw : l "wk" = 0) :
    H31 E K ⟨K.start, skip K.s, P⟩ l P := by
  obtain ⟨hf, hc, hs, h | h⟩ := h
  · exact ⟨hf, hc, rfl, hs, by rw [← hA, walkP_loopA]; simp [h.2]⟩
  · omega

theorem b30_head (hA : walkP E.W K.root K.start K.s = K.A) (h : B19 E K l P) (hc : l "cur" = K.root) :
    H31 E K ⟨K.root, skip K.s, P⟩ l P :=
  ⟨h.1, hc, rfl, h.2.1, by rw [← hA, walkP_loopA]; simp [h.2.2]⟩

theorem k80_end (h : K80 E K G l P C N En) (hw : l "wk" = 0) : K.A = .ok G.cur := by
  obtain ⟨_, _, hI, h | h | h⟩ := h
  · exact a_end hI h.1
  · have := h.2.2; split at this <;> omega
  · have := h.2.2.1; split at this <;> omega

theorem k80_long (h : K80 E K G l P C N En) (hw : l "wk" = 1) : K.A = .error .toolong := by
  obtain ⟨_, _, hI, h | h | h⟩ := h
  · omega
  · have h3 := h.2.2
    by_cases hd : E.g0 "isdir" G.cur ≠ 0
    · simpa [hd] using a_long hI h.1 h.2.1
    · simp [hd] at h3; omega
  · have := h.2.2.1; split at this <;> omega

theorem k80_notdir (h : K80 E K G l P C N En) (hw : l "wk" = 2) : K.A = .error .notdir := by
  obtain ⟨_, _, hI, h | h | h⟩ := h
  · omega
  · have h3 := h.2.2
    by_cases hd : E.g0 "isdir" G.cur ≠ 0
    · simp [hd] at h3; omega
    · simpa [hd] using a_long hI h.1 h.2.1
  · have := h.2.2.1; split at this <;> omega

theorem k80_step (h : K80 E K G l P C N En) (h0 : l "wk" ≠ 0) (h1 : l "wk" ≠ 1) (h2 : l "wk" ≠ 2) :
    Sc E K G l P C N En ∧ l "cur" = G.cur := by
  obtain ⟨hf, hc, hI, h | h | h⟩ := h
  · exact absurd h.2 h0
  · have := h.2.2; split at this <;> omega
  · exact ⟨⟨hf, hI, h⟩, hc⟩

theorem sk_zero (h : SK E K G = 0) : E.g0 "isdir" G.cur = 0 := by
  unfold SK at h; (repeat' split at h) <;> first | assumption | omega

theorem sk_one (h : SK E K G = 1) : ST E K G = .ok G.cur := by
  unfold SK at h
  by_cases hd : E.g0 "isdir" G.cur = 0
  · rw [ite_eq_left hd] at h; omega
  by_cases h1 : G.wd = DOT
  · exact st_self hd (.inl h1)
  by_cases h2 : G.wd = DOTDOT
  · by_cases hr : G.cur = K.root
    · exact st_self hd (.inr ⟨h2, hr⟩)
    · rw [ite_eq_right hd, ite_eq_right h1, ite_eq_left h2, ite_eq_right hr] at h; omega
  · rw [ite_eq_right hd, ite_eq_right h1, ite_eq_right h2] at h; omega

theorem sk_two (h : SK E K G = 2) : E.g0 "isdir" G.cur ≠ 0 ∧ G.wd = DOTDOT ∧ G.cur ≠ K.root := by
  unfold SK at h
  by_cases hd : E.g0 "isdir" G.cur = 0
  · rw [ite_eq_left hd] at h; omega
  by_cases h1 : G.wd = DOT
  · rw [ite_eq_right hd, ite_eq_left h1] at h; omega
  by_cases h2 : G.wd = DOTDOT
  · by_cases hr : G.cur = K.root
    · rw [ite_eq_right hd, ite_eq_right h1, ite_eq_left h2, ite_eq_left hr] at h; omega
    · exact ⟨hd, h2, hr⟩
  · rw [ite_eq_right hd, ite_eq_right h1, ite_eq_right h2] at h; omega

theorem sk_three (h0 : SK E K G ≠ 0) (h1 : SK E K G ≠ 1) (h2 : SK E K G ≠ 2) :
    E.g0 "isdir" G.cur ≠ 0 ∧ G.wd ≠ DOT ∧ G.wd ≠ DOTDOT := by
  unfold SK at h0 h1 h2
  by_cases hd : E.g0 "isdir" G.cur = 0
  · rw [ite_eq_left hd] at h0; omega
  by_cases h3 : G.wd = DOT
  · rw [ite_eq_right hd, ite_eq_left h3] at h1; omega
  by_cases h4 : G.wd = DOTDOT
  · by_cases hr : G.cur = K.root
    · rw [ite_eq_right hd, ite_eq_right h3, ite_eq_left h4, ite_eq_left hr] at h1; omega
    · rw [ite_eq_right hd, ite_eq_right h3, ite_eq_left h4, ite_eq_right hr] at h2; omega
  · exact ⟨hd, h3, h4⟩

theorem dd_name (h : G.wd ≠ DOTDOT) : Dd E G = G.cur := by simp [Dd, h]

theorem sd_notdir (hs : Sc E K G l P C N En) (hd : E.g0 "isdir" G.cur = 0) (hr : l "r" = 20) :
    SD E K G l P C N En :=
  ⟨hs, .inr ⟨.notdir, st_notdir hd, by simp [code, hr], by omega⟩⟩

theorem sd_ok (hs : Sc E K G l P C N En) (h : ST E K G = .ok (l "w")) (hr : l "r" = 0) :
    SD E K G l P C N En := ⟨hs, .inl ⟨h, hr⟩⟩

theorem bytes_wd {g : Store} (hro : RO E g) (hI : It E K G) : bytesAt g G.p G.wd.length = G.wd := by
  have : bytesAt g G.p G.wd.length = bytesAt E.g0 G.p G.wd.length := by simp [bytesAt, hro.1]
  rw [this]; exact Str.bytes hI.1

theorem u160_out (h : (l "dir" = G.cur ∧ l "m" = E.ra G.cur) ∨ (l "dir" = Dd E G ∧ l "m" = 0)) (hm : l "m" = 0) :
    l "dir" = Dd E G := by
  rcases h with h | h
  · rw [h.1, dd_flat (by rw [← h.2, hm])]
  · exact h.1

theorem l183_fail (h : L183 E K G l P C N En) (hw : l "w" = 0) : ST E K G = .error (.fs 1) := by
  obtain ⟨⟨_, hd, h1, h2⟩, hl⟩ := h
  rw [st_look hd h1 h2, ← hl]; simp [hw]

theorem l183_found (h : L183 E K G l P C N En) (hw : l "w" ≠ 0) :
    ST E K G = .ok ((E.W.down (l "w")).getD (l "w")) := by
  obtain ⟨⟨_, hd, h1, h2⟩, hl⟩ := h
  rw [st_look hd h1 h2, ← hl]; simp [hw]

theorem m201_none (h : M201 E K G l P C N En) (hm : l "m" = 0) : SD E K G l P C N En := by
  obtain ⟨hs, hr, hst, hmv⟩ := h
  exact sd_ok hs (by rw [hst, down_none (by rw [← hmv, hm])]) hr

theorem m201_zero (h : M201 E K G l P C N En) (hc : E.g0 "mroot" (l "m") = 0) : SD E K G l P C N En := by
  obtain ⟨hs, hr, hst, hmv⟩ := h
  exact sd_ok hs (by rw [hst, down_zero (by rw [← hmv, hc])]) hr

theorem m201_cross (h : M201 E K G l P C N En) (hm : l "m" ≠ 0) (hc : E.g0 "mroot" (l "m") ≠ 0) :
    ST E K G = .ok (E.g0 "mroot" (l "m")) := by
  obtain ⟨hs, hr, hst, hmv⟩ := h
  rw [hst, down_some (by rw [← hmv]; exact hm) (by rw [← hmv]; exact hc), hmv]

theorem sd_err (h : SD E K G l P C N En) (hr : l "r" ≠ 0) : ∃ e, K.A = .error e ∧ l "r" = code e := by
  obtain ⟨⟨_, hI, hs⟩, h | ⟨e, he, hc, _⟩⟩ := h
  · exact absurd h.2 hr
  · exact ⟨e, by rw [a_step hI hs.1 hs.2.1, he], hc⟩

theorem sd_t (h : SD E K G l P C N En) (hr : l "r" = 0) : T223 E K G l P C N En := by
  obtain ⟨hs, h | ⟨e, _, _, hn⟩⟩ := h
  · exact ⟨hs, h.1, hr⟩
  · exact absurd hr hn

theorem t223_four (h : T223 E K G l P C N En) (hw : l "wk" ≠ 3) : l "wk" = 4 ∧ G.rest ≠ [] := by
  have := h.1.2.2.2.2.1
  by_cases hr : G.rest = []
  · simp [hr] at this; exact absurd this hw
  · simp [hr] at this; exact ⟨this, hr⟩

theorem t223_three (h : T223 E K G l P C N En) (hw : l "wk" = 3) : G.rest = [] := by
  have := h.1.2.2.2.2.1
  by_cases hr : G.rest = []
  · exact hr
  · simp [hr] at this; omega

theorem t231_nd (h : T231 E K G l P C N En) (hn : l "nd" ≠ 0) : K.A = .error .notdir := by
  obtain ⟨⟨⟨_, hI, hs⟩, hst, _⟩, hrest, hnd⟩ := h
  rw [a_step hI hs.1 hs.2.1, hst]
  by_cases hc : G.aw ≠ [] ∧ E.g0 "isdir" (l "w") = 0
  · simp [hrest, hc]
  · simp [hc] at hnd; exact absurd hnd hn

theorem t231_ok (h : T231 E K G l P C N En) (hn : l "nd" = 0) : K.A = .ok (l "w") := by
  obtain ⟨⟨⟨_, hI, hs⟩, hst, _⟩, hrest, hnd⟩ := h
  rw [a_step hI hs.1 hs.2.1, hst]
  by_cases hc : G.aw ≠ [] ∧ E.g0 "isdir" (l "w") = 0
  · simp [hc] at hnd; omega
  · simp [hrest, hc]

theorem t246 (h : T223 E K G l P C N En) (hr : G.rest ≠ []) :
    Str E.g0 P G.rest ∧ loopA E.W K.root (l "w") G.rest = K.A := by
  obtain ⟨⟨_, hI, hs⟩, hst, _⟩ := h
  refine ⟨hs.2.2.2.2.2.2, ?_⟩
  rw [a_step hI hs.1 hs.2.1, hst]; simp [hr]

/-! ## The tactics -/

/-- The step at a numeral pc, opened: the predicate there, the
instruction, its effect. -/
macro "wopen " hpc:ident hJ:ident hi:ident : tactic =>
  `(tactic| (simp only [progL, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at $hi:ident
             subst $hi:ident
             simp only [Jg, $hpc:ident, Jp] at $hJ:ident
             simp only [Nx, Jg, execInstr, $hpc:ident, Nat.reduceAdd]))

set_option hygiene false in
/-- A step that carries the pc's facts to the next pc's. -/
macro "wclose" : tactic =>
  `(tactic| (simp only [Jp]
             first
             | simpa [upd_apply, Store.set_def, Fx, Expr.eval, Cond.eval, Ref.eval, B18, B19, H31, K80, Sc, Sn, Uc,
                      U161, Lc, L183, M201, SD, T223, T231, hro.1, hro.2.1, hro.2.2.1, hro.2.2.2] using hJ
             | simp_all [upd_apply, Store.set_def, store_ite, cas_other, RO, Fx, Expr.eval, Cond.eval, Ref.eval,
                         B18, B19, H31, K80, Sc, Sn, Uc, U161, Lc, L183, M201, SD, T223, T231]))

set_option hygiene false in
/-- The same after a branch, whose condition is `h`. -/
macro "wcloseh" : tactic =>
  `(tactic| (simp only [Jp]
             first
             | simpa [upd_apply, Store.set_def, Fx, Expr.eval, Cond.eval, Ref.eval, B18, B19, H31, K80, Sc, Sn, Uc,
                      U161, Lc, L183, M201, SD, T223, T231, hro.1, hro.2.1, hro.2.2.1, hro.2.2.2, h] using hJ
             | simpa [upd_apply, Store.set_def, Fx, Expr.eval, Cond.eval, Ref.eval, B18, B19, H31, K80, Sc, Sn, Uc,
                      U161, Lc, L183, M201, SD, T223, T231, hro.1, hro.2.1, hro.2.2.1, hro.2.2.2] using hJ
             | simp_all [upd_apply, Store.set_def, store_ite, cas_other, RO, Fx, Expr.eval, Cond.eval, Ref.eval,
                         B18, B19, H31, K80, Sc, Sn, Uc, U161, Lc, L183, M201, SD, T223, T231]))

set_option hygiene false in
macro "wdef" : tactic => `(tactic| (refine ⟨G, ?_⟩; wclose))

set_option hygiene false in
macro "wbr" : tactic => `(tactic| (refine ⟨G, ?_⟩; split <;> (rename_i h; wcloseh)))

/-- A branch's condition, as a proposition on the locals. -/
macro "wcond " h:ident : tactic =>
  `(tactic| simp only [Cond.eval, Expr.eval, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true, beq_eq_false_iff_ne,
                       bne_eq_false_iff_eq, Bool.and_eq_true, Decidable.not_not] at $h:ident)

end Files.Walk
