-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_j

/-!
# files/walk_facts.lean

What files/walk_own.lean's steps use: the form of a step's claim
(`Nx`), the step's answer case by case (`st_*`), the answer of the
whole walk from a turn's (`a_*`), the mount table's readers under
`Boot` (`dd_*`, `down_*`), a text's end and its frame's closing
(`pop_*`, `fin_ans`), `walk_link`'s answers (`sl_*`, `da_*`, `fa_*`,
`fol_*`) and the frame's opening (`push_open`, `pq_*`); and the
tactics that open a step and close one that only carries its facts
along.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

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
  g "pbyte" = E.g0 "pbyte" ∧ g "isdir" = E.g0 "isdir" ∧ g "mcov" = E.g0 "mcov" ∧ g "mroot" = E.g0 "mroot" ∧
  g "vmnt" = E.g0 "vmnt" ∧ g "mnext" = E.g0 "mnext" ∧ g "mounts" = E.g0 "mounts" ∧
  g "iparent" = E.g0 "iparent" ∧ g "ichild" = E.g0 "ichild" ∧ g "inext" = E.g0 "inext" ∧
  g "inlen" = E.g0 "inlen" ∧ g "iname" = E.g0 "iname" ∧ g "islnk" = E.g0 "islnk" ∧ g "vlink" = E.g0 "vlink"

/-- The links, as memory has them: NULL is no link, and a link's text
is the string at its `vlink`, which `lt` lists. -/
structure Lnk (E : Env) : Prop where
  null : E.g0 "islnk" 0 = 0
  text : ∀ v, E.g0 "islnk" v ≠ 0 → Str E.g0 (E.g0 "vlink" v) (E.lt v)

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
    ST E K G = if E.lk (Dd E G) G.wd = 0 then .error (.fs 2)
      else .ok ((E.W.down (E.lk (Dd E G) G.wd)).getD (E.lk (Dd E G) G.wd)) := by
  have hd : ¬ (E.W.isdir G.cur = false) := by rw [isdir_false]; exact h
  unfold ST Naming.stepL
  simp only [hd, h1, h2, ite_false]
  show (match E.W.child (Dd E G) G.wd with | .error e => Except.error e | .ok w => _) = _
  by_cases hl : E.lk (Dd E G) G.wd = 0 <;> simp [Env.W, hl]

/-! ## The walk's answer, from a turn's -/

theorem lnk_none {v : Nat} (h : E.g0 "islnk" v = 0) : E.W.link v = none := by simp [Env.W, h]
theorem lnk_some {v : Nat} (h : E.g0 "islnk" v ≠ 0) : E.W.link v = some (E.lt v) := by simp [Env.W, h]

theorem a_long (h : It E K G) (hr : G.rem ≠ []) (hl : 255 < G.wd.length) :
    K.A = .error (if E.g0 "isdir" G.cur ≠ 0 then .toolong else .notdir) := by
  have e := h.2
  rw [walkZ_long _ _ _ _ _ _ _ _ hr hl] at e
  rw [← (Prod.mk.inj e).1]
  by_cases hd : E.g0 "isdir" G.cur = 0 <;> simp [isdir_true, hd]

theorem rn_q (h : Rn K G) : ¬ (K.par = true ∧ G.texts = [] ∧ skip (afterWord G.rem) = []) :=
  fun x => h.2 ⟨x.1, by simpa [Gh.texts] using x.2.1, x.2.2⟩

/-- The step failed. -/
theorem a_err (h : It E K G) (hr : Rn K G) (hl : ¬ 255 < G.wd.length) {e : Err}
    (hst : ST E K G = .error e) : K.A = .error e := by
  have e' := h.2
  rw [walkZ_err _ _ _ _ _ _ _ _ hr.1 hl (rn_q hr) hst] at e'
  exact (Prod.mk.inj e').1.symm

/-- The step found what is not followed here. -/
theorem a_next (h : It E K G) (hr : Rn K G) (hl : ¬ 255 < G.wd.length) {w : Nat}
    (hst : ST E K G = .ok w) (hn : ¬ (E.g0 "islnk" w ≠ 0 ∧ followsAt K.follow G.rem G.texts)) :
    walkZ K.par E.W K.root K.follow w G.rest G.texts G.nl G.da = (K.A, K.tl) := by
  rw [← h.2]
  by_cases hk : E.g0 "islnk" w = 0
  · exact (walkZ_none _ _ _ _ _ _ _ _ hr.1 hl (rn_q hr) hst (lnk_none hk)).symm
  · exact (walkZ_stay _ _ _ _ _ _ _ _ hr.1 hl (rn_q hr) hst (lnk_some hk) (fun x => hn ⟨hk, x⟩)).symm

/-- The step found a link to follow at the limit. -/
theorem a_loop (h : It E K G) (hr : Rn K G) (hl : ¬ 255 < G.wd.length) {w : Nat}
    (hst : ST E K G = .ok w) (hk : E.g0 "islnk" w ≠ 0) (hf : followsAt K.follow G.rem G.texts)
    (hn : 40 ≤ G.nl) : K.A = .error .loop := by
  have e := h.2
  rw [walkZ_loop _ _ _ _ _ _ _ _ hr.1 hl (rn_q hr) hst (lnk_some hk) hf hn] at e
  exact (Prod.mk.inj e).1.symm

/-- The step found a link to follow, below the limit: the answer is
the loop's over the link's text. -/
theorem a_push (h : It E K G) (hr : Rn K G) (hl : ¬ 255 < G.wd.length) {w : Nat}
    (hst : ST E K G = .ok w) (hk : E.g0 "islnk" w ≠ 0) (hf : followsAt K.follow G.rem G.texts)
    (hn : G.nl < 40) (P : Nat) : Ia E K (pushG E G w P) := by
  unfold Ia
  rw [← h.2]
  exact (walkZ_push _ _ _ _ _ _ _ _ hr.1 hl (rn_q hr) hst (lnk_some hk) hf (by unfold SYMLINK_MAX; omega)).symm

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

theorem down_none {w : Nat} (h : E.cv w = 0) : (E.W.down w).getD w = w := by simp [Env.W, h]
theorem down_zero {w : Nat} (h : E.g0 "mroot" (E.cv w) = 0) : (E.W.down w).getD w = w := by simp [Env.W, h]
theorem down_some {w : Nat} (h1 : E.cv w ≠ 0) (h2 : E.g0 "mroot" (E.cv w) ≠ 0) :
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

/-- The answer is in `r` and `w`: a local that is neither does not
change it. -/
theorem post_upd (x : String) (v : Nat) (hr : x ≠ "r") (hw : x ≠ "w") : Post K (upd l x v) ↔ Post K l := by
  unfold Post; simp [upd_apply, hr.symm, hw.symm]

theorem post_ok {v : Nat} (h : K.A = .ok v) (hr : l "r" = 0) (hw : l "w" = v) : Post K l := by
  simp [Post, h, hr, hw]

theorem post_err {e : Err} (h : K.A = .error e) (hr : l "r" = code e) : Post K l := by
  simp [Post, h, hr]

/-! ## Accessors -/

theorem hd_fx (h : Hd E K G l) : Fx K l := h.1
theorem hd_it (h : Hd E K G l) : It E K G := h.2.2.1
theorem hd_fw (h : Hd E K G l) : Fw E G l := h.2.2.2
theorem sc_fx (h : Sc E K G l P C N En) : Fx K l := h.1.1.1
theorem sc_it (h : Sc E K G l P C N En) : It E K G := h.1.1.2.2.1
theorem sc_s0 (h : Sc E K G l P C N En) : S0c E K G (l "wk") P C N En := h.2.1
theorem k80_fx (h : K80 E K G l P C N En) : Fx K l := h.1.1.1
theorem ek_fx (h : Ek E K G l) : Fx K l := h.1.1.1
theorem ek_cur (h : Ek E K G l) : l "cur" = G.cur := h.1.1.2.1
theorem sd_fx (h : SD E K G l P C N En) : Fx K l := sc_fx h.1
theorem ro_islnk {g : Store} (h : RO E g) : g "islnk" = E.g0 "islnk" := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ro_vlink {g : Store} (h : RO E g) : g "vlink" = E.g0 "vlink" := h.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem texts_len (G : Gh) : G.texts.length = G.stk.length := by simp [Gh.texts]

/-! ## A text begun -/

theorem be_init (hS : Str E.g0 K.path K.s)
    (hA : walkPz K.par E.W K.root K.start K.follow K.s = (K.A, K.tl))
    (h : I0 K l ∧ l "wfd" = 0 ∧ l "wfdir" = 0 ∧ l "wfr" = 0 ∧ l "wfl" = 0 ∧ l "cur" = K.start) :
    Be E K ⟨K.start, K.s, K.path, [], 0, 0⟩ (upd l "nl" 0) := by
  obtain ⟨⟨hf, hp⟩, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by simpa [Fx, upd_apply] using hf, by simpa [upd_apply] using h5, ⟨by simpa [upd_apply] using h1,
    by simpa [upd_apply, enc] using h3, by simpa [upd_apply, enc] using h4, by simp, by simp, by simp⟩,
    by simpa [upd_apply] using h2, by simp [upd_apply], by simpa [upd_apply] using hp, hS, hA⟩

theorem b18_head (h : B18 E K G l P) (hw : l "wk" = 0) :
    H31 E K ⟨G.cur, skip G.rem, P, G.stk, G.nl, G.dir⟩ l P := by
  obtain ⟨⟨hf, hfw, hd, hn, hs, hi⟩, hc, h | h⟩ := h
  · refine ⟨⟨⟨hf, hc, ⟨hs, ?_⟩, hfw⟩, hd⟩, hn, rfl⟩
    have := hi; unfold Ia at this; simp only [eq_false h.2, ↓reduceIte] at this; exact this
  · omega

theorem b18_abs (h : B18 E K G l P) (hw : l "wk" ≠ 0) : B19 E K G l P := by
  obtain ⟨hb, _, h | h⟩ := h
  · exact absurd h.1 hw
  · exact ⟨hb, h.2⟩

theorem b30_head (h : B19 E K G l P) (hc : l "cur" = K.root) :
    H31 E K ⟨K.root, skip G.rem, P, G.stk, G.nl, G.dir⟩ l P := by
  obtain ⟨⟨hf, hfw, hd, hn, hs, hi⟩, hh⟩ := h
  refine ⟨⟨⟨hf, hc, ⟨hs, ?_⟩, hfw⟩, hd⟩, hn, rfl⟩
  have := hi; unfold Ia at this; simp only [hh, ↓reduceIte] at this; exact this

/-! ## After `path_component` -/

theorem k80_end (h : K80 E K G l P C N En) (hw : l "wk" = 0) : Ek E K G l := by
  obtain ⟨hc, hn, h | h | h⟩ := h
  · exact ⟨hc, hn, h.1⟩
  · rcases h.2 with a | a <;> omega
  · have := h.2.2.1; split at this <;> omega

theorem k80_long (h : K80 E K G l P C N En) (hw : l "wk" = 1) : K.A = .error .toolong := by
  obtain ⟨_, _, h | h | h⟩ := h
  · omega
  · rcases h.2 with a | a
    · exact a.2
    · omega
  · have := h.2.2.1; split at this <;> omega

theorem k80_notdir (h : K80 E K G l P C N En) (hw : l "wk" = 2) : K.A = .error .notdir := by
  obtain ⟨_, _, h | h | h⟩ := h
  · omega
  · rcases h.2 with a | a
    · omega
    · exact a.2
  · have := h.2.2.1; split at this <;> omega

theorem k80_step (h : K80 E K G l P C N En) (h0 : l "wk" ≠ 0) (h1 : l "wk" ≠ 1) (h2 : l "wk" ≠ 2) :
    Sp E K G l P C N En := by
  obtain ⟨hc, hn, h | h | h⟩ := h
  · exact absurd h.2 h0
  · rcases h.2 with a | a <;> omega
  · exact ⟨hc, h, hn⟩

/-! ## A text's end -/

theorem ek_empty (h : Ek E K G l) (h0 : l "wfd" = 0) : G.stk = [] := by
  have := (hd_fw h.1.1).1; rw [h0] at this
  exact List.length_eq_zero_iff.1 this.symm

theorem ek_open (h : Ek E K G l) (h0 : l "wfd" ≠ 0) : G.stk ≠ [] := by
  intro e; have := (hd_fw h.1.1).1; rw [e] at this; exact h0 this

theorem ep1_dec (h : Ek E K G l) (hne : G.stk ≠ []) : Ep1 E K G (upd l "wfd" (l "wfd" - 1)) := by
  obtain ⟨⟨⟨hf, hc, hi, hd, hr, hl, hs⟩, hdir⟩, hn, hrem⟩ := h
  have hpos : 0 < G.stk.length := List.length_pos_iff.2 hne
  refine ⟨⟨by simpa [Fx, upd_apply] using hf, by simpa [upd_apply] using hc, hi,
    hrem.resolve_right (fun t => hne t.2.2.2.1), hne, hs, ?_,
    by simpa [upd_apply] using hdir, by simpa [upd_apply] using hn⟩, by simpa [upd_apply] using hr,
    by simpa [upd_apply] using hl⟩
  simp only [upd_apply, ite_true]; omega

theorem ep_frame (h : Ep E K G l) {l' : L} (e : ∀ x, x ≠ "wfl" → x ≠ "wfr" → l' x = l x) : Ep E K G l' := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hc, hi, hrem, hne, hs, hd, hdir, hn⟩ := h
  exact ⟨⟨by rw [e _ (by decide) (by decide)]; exact h1, by rw [e _ (by decide) (by decide)]; exact h2,
    by rw [e _ (by decide) (by decide)]; exact h3, by rw [e _ (by decide) (by decide)]; exact h4,
    by rw [e _ (by decide) (by decide)]; exact h5⟩, by rw [e _ (by decide) (by decide)]; exact hc, hi, hrem,
    hne, hs, by rw [e _ (by decide) (by decide)]; exact hd, by rw [e _ (by decide) (by decide)]; exact hdir,
    by rw [e _ (by decide) (by decide)]; exact hn⟩

theorem pop_link (h : Ep1 E K G l) (hp : pair (l "sq") (l "lnk") = l "wfl") :
    E96 E K G (upd l "wfl" (l "sq")) := by
  obtain ⟨he, hr, hl⟩ := h
  obtain ⟨f, tl, hst⟩ := List.exists_cons_of_ne_nil he.2.2.2.2.1
  have : pair (l "sq") (l "lnk") = pair (enc (tl.map Fr.link)) f.link := by rw [hp, hl, hst]; rfl
  obtain ⟨e1, e2⟩ := pair_inj this
  refine .inr ⟨ep_frame he (fun x h1 _ => by simp [upd_apply, h1]), by simpa [upd_apply] using hr, f, tl, hst,
    by simpa [upd_apply] using e2, by simp [upd_apply, e1]⟩

theorem e96_open (h : E96 E K G l) (hl : l "lnk" ≠ 0) : Eq1 E K G l := by
  rcases h with h | h
  · exact absurd h.2.2 hl
  · exact h

theorem e96_none (h : E96 E K G l) (hl : l "lnk" = 0) (P : Nat) : E106 E K G l P := by
  rcases h with h | h
  · exact .inl h
  · obtain ⟨he, _, f, tl, hst, hk, _⟩ := h
    have := (he.2.2.2.2.2.1.1 f (by rw [hst]; exact List.mem_cons_self ..)).2
    rw [← hk] at this; exact absurd hl this

theorem pop_rest (h : Eq1 E K G l) (hp : pair (l "sq") (l "pp") = l "wfr") :
    Eq2 E K G (upd l "wfr" (l "sq")) := by
  obtain ⟨he, hr, f, tl, hst, hk, hl⟩ := h
  have : pair (l "sq") (l "pp") = pair (enc (tl.map Fr.addr)) f.addr := by rw [hp, hr, hst]; rfl
  obtain ⟨e1, e2⟩ := pair_inj this
  exact ⟨ep_frame he (fun x _ h2 => by simp [upd_apply, h2]), f, tl, hst, by simpa [upd_apply] using hk,
    by simpa [upd_apply] using hl, by simpa [upd_apply] using e2, by simp [upd_apply, e1]⟩

theorem pop_head (h : Eq2 E K G l) : H31 E K (popG G) l (l "pp") ∧ l "lnk" ≠ 0 := by
  obtain ⟨⟨hf, hc, hi, hrem, _, hs, hd, hdir, hn⟩, f, tl, hst, hk, hl, hpp, hr⟩ := h
  have hf' := hs.1 f (by rw [hst]; exact List.mem_cons_self ..)
  have hG : popG G = ⟨G.cur, f.text, f.addr, tl, G.nl, G.dir⟩ := by simp [popG, hst]
  rw [hG]
  refine ⟨⟨⟨⟨hf, hc, ⟨hf'.1, ?_⟩, ?_, hr, hl, ?_, ?_, hs.2.2⟩, hdir⟩, hn, hpp⟩, by rw [hk]; exact hf'.2⟩
  · rw [← hi.2, hrem]
    show _ = walkZ K.par E.W K.root K.follow G.cur [] (G.stk.map Fr.text) G.nl G.dir
    rw [hst]; exact (walkZ_pop _ _ _ _ _ _ _ _ _).symm
  · show l "wfd" = tl.length
    rw [hst] at hd; simp only [List.length_cons] at hd; omega
  · intro x hx; exact hs.1 x (by rw [hst]; exact List.mem_cons_of_mem _ hx)
  · show tl.length ≤ G.nl
    have := hs.2.1; rw [hst] at this; simp only [List.length_cons] at this; omega

theorem e106_none (h : E106 E K G l P) (hl : l "lnk" = 0) : Ek E K G l ∧ G.stk = [] := by
  rcases h with h | h
  · exact ⟨h.1, h.2.1⟩
  · exact absurd hl h.2

theorem e106_open (h : E106 E K G l P) (hl : l "lnk" ≠ 0) : H31 E K G l P := by
  rcases h with h | h
  · exact absurd h.2.2 hl
  · exact h.1

theorem fin_ans (h : Ek E K G l) (hs : G.stk = []) :
    K.A = if l "wfdir" ≠ 0 ∧ E.g0 "isdir" G.cur = 0 then .error .notdir else .ok G.cur := by
  obtain ⟨⟨hd, hdir⟩, _, hrem⟩ := h
  have e := (hd_it hd).2
  have ht : G.texts = [] := by simp [Gh.texts, hs]
  rcases hrem with hrem | ⟨h1, h2, h3, _, h5, h6⟩
  · rw [hrem, ht, walkZ_end] at e
    rw [← (Prod.mk.inj e).1, hdir]; simp [isdir_false]
  · rw [ht, h3, walkZ_last _ _ _ _ _ _ h1 h2 h5] at e
    rw [← (Prod.mk.inj e).1]; simp [isdir_true, h6]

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

theorem l183_fail (h : L183 E K G l P C N En) (hw : l "w" = 0) : ST E K G = .error (.fs 2) := by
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
  obtain ⟨hs, h | ⟨e, he, hc, _⟩⟩ := h
  · exact absurd h.2 hr
  · exact ⟨e, a_err (sc_it hs) (sc_s0 hs).1 (sc_s0 hs).2.1 he, hc⟩

theorem sp_sc (h : Sp E K G l P C N En) : Sc E K G (upd l "nl0" (l "nl")) P C N En := by
  obtain ⟨⟨⟨hf, hc, hi, hd, hr, hl, hs⟩, hdir⟩, h0, hn⟩ := h
  exact ⟨⟨⟨by simpa [Fx, upd_apply] using hf, by simpa [upd_apply] using hc, hi, by simpa [upd_apply] using hd,
    by simpa [upd_apply] using hr, by simpa [upd_apply] using hl, hs⟩, by simpa [upd_apply] using hdir⟩,
    by simpa [upd_apply] using h0, by simpa [upd_apply] using hn⟩

theorem sc_frame (h : Sc E K G l P C N En) {l' : L}
    (e : ∀ x, x ∈ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wfdir", "wk",
      "nl0"] → l' x = l x) : Sc E K G l' P C N En := by
  obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, hc, hi, hd, hr, hl, hs⟩, hdir⟩, h0, hn⟩ := h
  exact ⟨⟨⟨⟨by rw [e _ (by decide)]; exact h1, by rw [e _ (by decide)]; exact h2, by rw [e _ (by decide)]; exact h3,
    by rw [e _ (by decide)]; exact h4, by rw [e _ (by decide)]; exact h5⟩, by rw [e _ (by decide)]; exact hc, hi,
    by rw [e _ (by decide)]; exact hd, by rw [e _ (by decide)]; exact hr, by rw [e _ (by decide)]; exact hl, hs⟩,
    by rw [e _ (by decide)]; exact hdir⟩, by rw [e _ (by decide)]; exact h0, by rw [e _ (by decide)]; exact hn⟩

/-- A local the step's facts do not read. -/
theorem sc_upd (h : Sc E K G l P C N En) (x : String) (v : Nat)
    (hx : x ∉ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wfdir", "wk", "nl0"]) :
    Sc E K G (upd l x v) P C N En :=
  sc_frame h (fun y hy => by
    have : y ≠ x := fun e => hx (e ▸ hy)
    simp [upd_apply, this])

theorem sn_upd (h : Sn E K G l P C N En) (x : String) (v : Nat)
    (hx : x ∉ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wfdir", "wk", "nl0",
      "name", "len"]) : Sn E K G (upd l x v) P C N En := by
  have h1 : x ≠ "name" := by rintro rfl; revert hx; decide
  have h2 : x ≠ "len" := by rintro rfl; revert hx; decide
  exact ⟨sc_upd h.1 x v (fun hm => hx (by revert hm; simp only [List.mem_cons]; intro hm; rcases hm with e | e | e |
      e | e | e | e | e | e | e | e | e | e <;> simp_all)),
    by simpa [upd_apply, h1.symm] using h.2.1, by simpa [upd_apply, h2.symm] using h.2.2⟩

theorem uc_upd (h : Uc E K G l P C N En) (x : String) (v : Nat)
    (hx : x ∉ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wfdir", "wk", "nl0",
      "name", "len"]) : Uc E K G (upd l x v) P C N En := ⟨sn_upd h.1 x v hx, h.2⟩

theorem l183_upd (h : L183 E K G l P C N En) (x : String) (v : Nat)
    (hx : x ∉ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wfdir", "wk", "nl0",
      "name", "len"]) (hw : x ≠ "w") : L183 E K G (upd l x v) P C N En :=
  ⟨⟨sn_upd h.1.1 x v hx, h.1.2⟩, by simpa [upd_apply, hw.symm] using h.2⟩

theorem sn_frame (h : Sn E K G l P C N En) {l' : L}
    (e : ∀ x, x ∈ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wfdir", "wk",
      "nl0", "name", "len"] → l' x = l x) : Sn E K G l' P C N En :=
  ⟨sc_frame h.1 (fun x hx => e x (by revert hx; simp only [List.mem_cons]; intro hm; rcases hm with e | e | e |
      e | e | e | e | e | e | e | e | e | e <;> simp_all)),
    by rw [e _ (by decide)]; exact h.2.1, by rw [e _ (by decide)]; exact h.2.2⟩

theorem hc_frame (h : Hc E K G l) {l' : L}
    (e : ∀ x, x ∈ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wfdir"] →
      l' x = l x) : Hc E K G l' := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, hc, hi, hd, hr, hl, hs⟩, hdir⟩ := h
  exact ⟨⟨⟨by rw [e _ (by decide)]; exact h1, by rw [e _ (by decide)]; exact h2, by rw [e _ (by decide)]; exact h3,
    by rw [e _ (by decide)]; exact h4, by rw [e _ (by decide)]; exact h5⟩, by rw [e _ (by decide)]; exact hc, hi,
    by rw [e _ (by decide)]; exact hd, by rw [e _ (by decide)]; exact hr, by rw [e _ (by decide)]; exact hl, hs⟩,
    by rw [e _ (by decide)]; exact hdir⟩

theorem sd_nl (h : SD E K G l P C N En) :
    SD E K G (upd l "nl" (l "nl0")) P C N En ∧ (upd l "nl" (l "nl0")) "nl" = G.nl := by
  obtain ⟨hs, hx⟩ := h
  refine ⟨⟨sc_frame hs (fun x hx => ?_), by simpa [upd_apply] using hx⟩, by simpa [upd_apply] using hs.2.2⟩
  have : x ≠ "nl" := by rintro rfl; revert hx; decide
  simp [upd_apply, this]

theorem sd_t (h : SD E K G l P C N En) (hr : l "r" = 0) (hn : l "nl" = G.nl) :
    Td E K G l P C N En ∧ l "wfdir" = G.dir := by
  obtain ⟨hs, h | ⟨e, _, _, hne⟩⟩ := h
  · exact ⟨⟨hs.1.1, hs.2.1, h.1, hr, hn⟩, hs.1.2⟩
  · exact absurd hr hne

theorem fin_notdir (h : Ek E K G l) (hs : G.stk = []) (hpd : l "pd" = E.g0 "isdir" G.cur)
    (hc : l "wfdir" ≠ 0 ∧ l "pd" = 0) : K.A = .error .notdir := by
  rw [fin_ans h hs, ← hpd]; simp [hc.1, hc.2]

theorem fin_ok (h : Ek E K G l) (hs : G.stk = []) (hpd : l "pd" = E.g0 "isdir" G.cur)
    (hc : ¬ (l "wfdir" ≠ 0 ∧ l "pd" = 0)) : K.A = .ok G.cur := by
  rw [fin_ans h hs, ← hpd]; simp only [hc, ite_false]

/-! ## `walk_link` -/

theorem td_frame (h : Td E K G l P C N En) {l' : L}
    (e : ∀ x, x ∈ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wk", "w", "r",
      "nl"] → l' x = l x) : Td E K G l' P C N En := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, hc, hi, hd, hr, hl, hs⟩, h0, hst, hr0, hn⟩ := h
  exact ⟨⟨⟨by rw [e _ (by decide)]; exact h1, by rw [e _ (by decide)]; exact h2, by rw [e _ (by decide)]; exact h3,
    by rw [e _ (by decide)]; exact h4, by rw [e _ (by decide)]; exact h5⟩, by rw [e _ (by decide)]; exact hc, hi,
    by rw [e _ (by decide)]; exact hd, by rw [e _ (by decide)]; exact hr, by rw [e _ (by decide)]; exact hl, hs⟩,
    by rw [e _ (by decide)]; exact h0, by rw [e _ (by decide)]; exact hst, by rw [e _ (by decide)]; exact hr0,
    by rw [e _ (by decide)]; exact hn⟩

/-- A local the turn's facts do not read. -/
theorem td_upd (h : Td E K G l P C N En) (x : String) (v : Nat)
    (hx : x ∉ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wk", "w", "r", "nl"]) :
    Td E K G (upd l x v) P C N En :=
  td_frame h (fun y hy => by
    have : y ≠ x := fun e => hx (e ▸ hy)
    simp [upd_apply, this])

theorem td_slash (h : Td E K G l P C N En) :
    (E.g0 "pbyte" (G.p + G.wd.length) = 47 ↔ G.aw ≠ []) ∧ (l "wk" = 3 ↔ G.rest = []) := by
  obtain ⟨hd, h0, _⟩ := h
  refine ⟨Str.after_slash G.rem (Str.comp (hd_it hd).1).2.2.1, ?_⟩
  have := h0.2.2.1
  by_cases hr : G.rest = [] <;> simp [hr] at this <;> simp [hr, this]

theorem sl_one (h : Td E K G l P C N En) (hw : l "wk" = 3) (hb : E.g0 "pbyte" (G.p + G.wd.length) = 47) :
    SL G = 1 := by
  obtain ⟨h1, h2⟩ := td_slash h
  simp [SL, h2.1 hw, h1.1 hb]

theorem sl_zero (h : Td E K G l P C N En)
    (hn : ¬ (l "wk" = 3 ∧ E.g0 "pbyte" (G.p + G.wd.length) = 47)) : SL G = 0 := by
  obtain ⟨h1, h2⟩ := td_slash h
  unfold SL
  by_cases hc : G.rest = [] ∧ G.aw ≠ []
  · exact absurd ⟨h2.2 hc.1, h1.2 hc.2⟩ hn
  · simp [hc]

theorem d1_zero (h : Td E K G l P C N En) (hd : l "wfdir" = G.dir)
    (hc : l "wfdir" ≠ 0 ∧ l "wfd" + 1 < l "wfdir") : D1 G = 0 := by
  have := (hd_fw h.1).1
  rw [hd, this] at hc
  simp [D1, hc]

theorem d1_same (h : Td E K G l P C N En) (hd : l "wfdir" = G.dir)
    (hc : ¬ (l "wfdir" ≠ 0 ∧ l "wfd" + 1 < l "wfdir")) : l "wfdir" = D1 G := by
  have := (hd_fw h.1).1
  rw [hd, this] at hc
  simp [D1, hc, hd]

theorem da_def (G : Gh) : G.da = if (G.rest = [] ∧ G.aw ≠ []) ∧ D1 G = 0 then G.stk.length + 1 else D1 G := by
  simp [Gh.da, dirAfter, D1, Gh.rest, Gh.aw, texts_len]

theorem da_keep (hs : l "sl" = SL G) (hd : l "wfdir" = D1 G) (hc : ¬ (l "sl" ≠ 0 ∧ l "wfdir" = 0)) :
    l "wfdir" = G.da := by
  rw [da_def, hd]
  rw [hs, hd] at hc
  by_cases h1 : G.rest = [] ∧ G.aw ≠ []
  · have : SL G = 1 := by simp [SL, h1]
    rw [this] at hc
    have : D1 G ≠ 0 := fun e => hc ⟨by decide, e⟩
    simp [this]
  · simp [h1]

theorem da_set (h : Td E K G l P C N En) (hs : SL G ≠ 0) (hd : D1 G = 0) : l "wfd" + 1 = G.da := by
  have h1 : G.rest = [] ∧ G.aw ≠ [] := by
    by_cases hc : G.rest = [] ∧ G.aw ≠ []
    · exact hc
    · simp [SL, hc] at hs
  rw [da_def, (hd_fw h.1).1]; simp [h1, hd]

theorem tf_of (h : Tl E K G l P C N En) (x : Nat) (hx : x = FOL E K G (l "w")) :
    Tf E K G (upd l "fol" x) P C N En :=
  ⟨td_upd h.1 "fol" x (by decide), by simpa [upd_apply] using h.2.2, by simpa [upd_apply] using hx⟩

theorem fol_none (h : Tl E K G l P C N En) (hk : E.g0 "islnk" (l "w") = 0) :
    Tf E K G (upd l "fol" 0) P C N En := tf_of h 0 (by simp [FOL, hk])

theorem fa_more (h : Tl E K G l P C N En) (hw : l "wk" ≠ 3) : followsAt K.follow G.rem G.texts := by
  have := (td_slash h.1).2
  exact .inl (fun e => hw (this.2 e))

theorem fa_iff (h : Tl E K G l P C N En) (hw : l "wk" = 3) :
    (l "follow" ≠ 0 ∨ l "sl" ≠ 0 ∨ l "wfd" ≠ 0) ↔ followsAt K.follow G.rem G.texts := by
  have hr : G.rest = [] := (td_slash h.1).2.1 hw
  have hf := (hd_fx h.1.1).2.2.2.2
  have hd := (hd_fw h.1.1).1
  have hsl : l "sl" ≠ 0 ↔ G.aw ≠ [] := by
    rw [h.2.1]; unfold SL
    by_cases ha : G.aw = [] <;> simp [hr, ha]
  have hst : l "wfd" ≠ 0 ↔ G.texts ≠ [] := by
    rw [hd, ← texts_len]
    constructor
    · intro hx e; rw [e] at hx; exact hx rfl
    · intro hx e; exact hx (List.length_eq_zero_iff.1 e)
  unfold followsAt
  have hr' : skip (afterWord G.rem) = [] := hr
  simp only [hr', ne_eq, not_true_eq_false, false_or, true_and]
  constructor
  · rintro (a | a | a)
    · exact .inl (hf.2 a)
    · exact .inr (.inl (hsl.1 a))
    · exact .inr (.inr (hst.1 a))
  · rintro (a | a | a)
    · exact .inl (hf.1 a)
    · exact .inr (.inl (hsl.2 a))
    · exact .inr (.inr (hst.2 a))

theorem fol_yes (h : Tl E K G l P C N En) (hk : E.g0 "islnk" (l "w") ≠ 0)
    (hf : followsAt K.follow G.rem G.texts) : Tf E K G (upd l "fol" 1) P C N En :=
  tf_of h 1 (by simp [FOL, hk, hf])

theorem fol_no (h : Tl E K G l P C N En) (hf : ¬ followsAt K.follow G.rem G.texts) :
    Tf E K G (upd l "fol" 0) P C N En := tf_of h 0 (by simp [FOL, hf])

theorem tf_te (h : Tf E K G l P C N En) (hf : l "fol" ≠ 0) : Te E K G l P C N En ∧ l "nl" = G.nl := by
  obtain ⟨⟨hd, h0, hst, hr, hn⟩, hda, hfol⟩ := h
  have : E.g0 "islnk" (l "w") ≠ 0 ∧ followsAt K.follow G.rem G.texts := by
    rw [hfol] at hf
    exact Classical.byContradiction (fun hc => hf (by simp [FOL, hc]))
  exact ⟨⟨hd, h0, hst, hr, hda, this.1, this.2⟩, hn⟩

theorem tf_n1 (h : Tf E K G l P C N En) (hf : l "fol" = 0) : N1 E K G l P := by
  obtain ⟨⟨hd, h0, hst, hr, hn⟩, hda, hfol⟩ := h
  have hc : ¬ (E.g0 "islnk" (l "w") ≠ 0 ∧ followsAt K.follow G.rem G.texts) := by
    intro hc; rw [hfol] at hf; simp [FOL, hc] at hf
  exact ⟨hd.1, hd.2.2.2, hda, hn, h0.2.2.2.2.2.2, a_next (hd_it hd) h0.1 h0.2.1 hst hc⟩

theorem te_nl (h : Te E K G l P C N En ∧ l "nl" = G.nl) :
    Te E K G (upd l "nl" (l "nl" + 1)) P C N En ∧ (upd l "nl" (l "nl" + 1)) "nl" = G.nl + 1 := by
  obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, hc, hi, hd, hr, hl, hs⟩, h0, hst, hr0, hda, hk, hf⟩, hn⟩ := h
  exact ⟨⟨⟨by simpa [Fx, upd_apply] using ⟨h1, h2, h3, h4, h5⟩, by simpa [upd_apply] using hc, hi,
    by simpa [upd_apply] using hd, by simpa [upd_apply] using hr, by simpa [upd_apply] using hl, hs⟩,
    by simpa [upd_apply] using h0, by simpa [upd_apply] using hst, by simpa [upd_apply] using hr0,
    by simpa [upd_apply] using hda, by simpa [upd_apply] using hk, hf⟩, by simp [upd_apply, hn]⟩

theorem te_loop (h : Te E K G l P C N En) (hn : l "nl" = G.nl + 1) (hc : 40 < l "nl") : K.A = .error .loop := by
  obtain ⟨hd, h0, hst, _, _, hk, hf⟩ := h
  exact a_loop (hd_it hd) h0.1 h0.2.1 hst hk hf (by omega)

theorem te_depth (h : Te E K G l P C N En) (hn : G.nl < 40) : ¬ 39 < l "wfd" := by
  have h1 := (hd_fw h.1).1
  have h2 := (hd_fw h.1).2.2.2.2.1
  omega

/-! ## `walk_push` -/

theorem push_open (hW : Lnk E) (h : Te E K G l P C N En) (hn1 : l "nl" = G.nl + 1) (hn : G.nl < 40) :
    Pq0 E K (pushG E G (l "w") P) (upd l "pp" P) := by
  obtain ⟨⟨hf, hc, hi, hd, hr, hl, hs⟩, h0, hst, _, hda, hk, hfa⟩ := h
  have hw0 : l "w" ≠ 0 := fun e => hk (by rw [e]; exact hW.null)
  refine ⟨⟨by simpa [Fx, upd_apply] using hf, by simpa [upd_apply, pushG] using hc, ⟨?_, ?_, ?_⟩,
    by simpa [upd_apply, pushG] using hda, by simpa [upd_apply, pushG] using hn1, hW.text _ hk,
    a_push hi h0.1 h0.2.1 hst hk hfa hn P⟩, ⟨G.rest, P, l "w"⟩, G.stk, rfl, by simp [upd_apply],
    by simp [upd_apply], rfl, by simpa [upd_apply] using hd, by simpa [upd_apply] using hr,
    by simpa [upd_apply] using hl⟩
  · intro f hf'
    rcases List.mem_cons.1 hf' with e | e
    · rw [e]; exact ⟨h0.2.2.2.2.2.2, hw0⟩
    · exact hs.1 f e
  · show (⟨G.rest, P, l "w"⟩ :: G.stk).length ≤ G.nl + 1
    simp only [List.length_cons]; have := hs.2.1; omega
  · show G.nl + 1 ≤ 40
    omega

theorem pq_r (h : Pq0 E K G l) : Pq1 E K G (upd l "wfr" (pair (l "wfr") (l "pp"))) := by
  obtain ⟨⟨hf, hc, hs, hdir, hn, hstr, hia⟩, f, tl, hst, hw, hpp, hp, hd, hr, hl⟩ := h
  refine ⟨⟨by simpa [Fx, upd_apply] using hf, by simpa [upd_apply] using hc, hs, by simpa [upd_apply] using hdir,
    by simpa [upd_apply] using hn, hstr, hia⟩, f, tl, hst, by simpa [upd_apply] using hw, hp,
    by simpa [upd_apply] using hd, ?_, by simpa [upd_apply] using hl⟩
  simp only [upd_apply, ite_true]; rw [hr, hpp, hst]; rfl

theorem pq_l (h : Pq1 E K G l) : Pq2 E K G (upd l "wfl" (pair (l "wfl") (l "w"))) := by
  obtain ⟨⟨hf, hc, hs, hdir, hn, hstr, hia⟩, f, tl, hst, hw, hp, hd, hr, hl⟩ := h
  refine ⟨⟨by simpa [Fx, upd_apply] using hf, by simpa [upd_apply] using hc, hs, by simpa [upd_apply] using hdir,
    by simpa [upd_apply] using hn, hstr, hia⟩, f, tl, hst, by simpa [upd_apply] using hw, hp,
    by simpa [upd_apply] using hd, by simpa [upd_apply] using hr, ?_⟩
  simp only [upd_apply, ite_true]; rw [hl, hw, hst]; rfl

theorem pq_d (h : Pq2 E K G l) : Pr E K G (upd l "wfd" (l "wfd" + 1)) := by
  obtain ⟨⟨hf, hc, hs, hdir, hn, hstr, hia⟩, f, tl, hst, hw, hp, hd, hr, hl⟩ := h
  refine ⟨⟨by simpa [Fx, upd_apply] using hf, by simpa [upd_apply] using hc, hs, by simpa [upd_apply] using hdir,
    by simpa [upd_apply] using hn, hstr, hia⟩, ⟨?_, by simpa [upd_apply] using hr, by simpa [upd_apply] using hl,
    hs⟩, ?_⟩
  · simp only [upd_apply, ite_true]; rw [hd, hst]; rfl
  · simp only [upd_apply]; rw [hp, hw]; rfl

theorem pr_be (h : Pr E K G l) : Be E K G (upd l "path" (E.g0 "vlink" (l "w"))) := by
  obtain ⟨⟨hf, hc, _, hdir, hn, hstr, hia⟩, ⟨hd, hr, hl, hs⟩, hp⟩ := h
  exact ⟨by simpa [Fx, upd_apply] using hf, by simpa [upd_apply] using hc,
    ⟨by simpa [upd_apply] using hd, by simpa [upd_apply] using hr, by simpa [upd_apply] using hl, hs⟩,
    by simpa [upd_apply] using hdir, by simpa [upd_apply] using hn, by simp [upd_apply, hp], hstr, hia⟩

theorem n1_head (h : N1 E K G l P) :
    H31 E K ⟨l "w", G.rest, P, G.stk, G.nl, G.da⟩ (upd l "cur" (l "w")) P := by
  obtain ⟨hf, ⟨hd, hr, hl, hs⟩, hda, hn, hstr, ha⟩ := h
  exact ⟨⟨⟨by simpa [Fx, upd_apply] using hf, by simp [upd_apply], ⟨hstr, ha⟩, by simpa [upd_apply] using hd,
    by simpa [upd_apply] using hr, by simpa [upd_apply] using hl, hs⟩, by simpa [upd_apply] using hda⟩,
    by simpa [upd_apply] using hn, rfl⟩

/-! ## The crossings: the record looked at again (PLAN.md, u1b3) -/

theorem u222_in (h : U222 E K G l P C N En) (hm : l "m" ≠ 0) : Um E K G l P C N En :=
  ⟨h.1, hm, h.2.1.elim (fun a => .inl a.1) (fun a => .inr ⟨a.1, a.2 hm⟩), fun f => h.2.2 f hm⟩

theorem u222_out (h : U222 E K G l P C N En) (hm : l "m" = 0) : l "dir" = Dd E G :=
  h.2.1.elim (fun a => by rw [a.1, dd_flat (a.2 hm)]) (fun a => a.1)

theorem um_upd (h : Um E K G l P C N En) (x : String) (v : Nat)
    (hx : x ∉ ["root", "start", "ws", "want_last", "follow", "cur", "wfd", "wfr", "wfl", "wfdir", "wk", "nl0",
      "name", "len"]) (hm : x ≠ "m") (hd : x ≠ "dir") : Um E K G (upd l x v) P C N En := by
  obtain ⟨hu, h1, h2, h3⟩ := h
  refine ⟨uc_upd hu x v hx, ?_, ?_, ?_⟩ <;> simpa [upd_apply, hm.symm, hd.symm]

/-- The second look's load, in `mount_up`: the root the record has
now is `r0`, and the world answers `mount_rooted_at(dir)` as the look
says. -/
theorem look_up (h : Um E K G l P C N En) (hx : l "x" = 0) (r0 : Nat)
    (hsee : E.ra (l "dir") = (if r0 = l "dir" then l "m" else 0)) : Ul E K G (upd l "r0" r0) P C N En :=
  ⟨um_upd h "r0" r0 (by decide) (by decide) (by decide), by simpa [upd_apply] using hx,
    by simpa [upd_apply] using hsee⟩

theorem ul_yes (h : Ul E K G l P C N En) (hr : l "r0" = l "dir") : U161 E K G l P C N En := by
  obtain ⟨⟨hu, hm, hd, _⟩, _, hs⟩ := h
  simp only [hr, ↓reduceIte] at hs
  rcases hd with hd | ⟨hd, h0⟩
  · exact ⟨hu, hd, by rw [← hd]; exact hs.symm, hm⟩
  · exact absurd (by rw [← hs, hd]; exact h0) hm

theorem ul_no (h : Ul E K G l P C N En) (hr : l "r0" ≠ l "dir") : Ux E K G l P C N En (l "x") := by
  obtain ⟨⟨hu, _, hd, _⟩, hx, hs⟩ := h
  simp only [hr, ↓reduceIte] at hs
  rcases hd with hd | ⟨hd, _⟩
  · exact .inr ⟨hu, by rw [hd, dd_flat (by rw [← hd]; exact hs)], hx⟩
  · exact .inr ⟨hu, hd, hx⟩

theorem ux_some (h : Ux E K G l P C N En (l "c")) (hc : l "c" ≠ 0) :
    U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0 :=
  h.elim (fun a => ⟨a.1, a.2, hc⟩) (fun a => absurd a.2.2 hc)

theorem ux_zero (h : Ux E K G l P C N En (l "c")) (hc : l "c" = 0) : Uq E K G (upd l "m" 0) P C N En := by
  have hd : l "dir" = Dd E G := by
    rcases h with ⟨⟨_, hd, hm, _⟩, hx⟩ | ⟨_, hd, _⟩
    · rw [hd, dd_none (by rw [← hm, ← hx]; exact hc)]
    · exact hd
  have hu : Uc E K G l P C N En := h.elim (fun a => a.1.1) (fun a => a.1)
  exact ⟨uc_upd hu "m" 0 (by decide), by simpa [upd_apply] using hd, by simp [upd_apply], by simp [upd_apply]⟩

theorem uq_222 (h : Uq E K G l P C N En) : U222 E K G l P C N En := ⟨h.1, .inr ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩

theorem m0_in (h : M0 E K G l P C N En) (hm : l "m" ≠ 0) : Mm E K G l P C N En := ⟨h.1, hm, h.2.2⟩

theorem m0_none (h : M0 E K G l P C N En) (hm : l "m" = 0) : SD E K G l P C N En := by
  obtain ⟨⟨hs, hr, hst⟩, h0, _⟩ := h
  exact sd_ok hs (by rw [hst, down_none (h0 hm)]) hr

/-- The second look's load, in `mount_down`: what the record covers
now is `c0`, and the world answers `mount_covering(w)` as the look
says. -/
theorem look_down (h : Mm E K G l P C N En) (hx : l "x" = 0) (c0 : Nat)
    (hsee : E.cv (l "w") = (if c0 = l "w" then l "m" else 0)) : Ml E K G (upd l "c0" c0) P C N En := by
  obtain ⟨⟨hs, hr, hst⟩, hm, hf⟩ := h
  exact ⟨⟨⟨sc_upd hs "c0" c0 (by decide), by simpa [upd_apply] using hr, by simpa [upd_apply] using hst⟩,
    by simpa [upd_apply] using hm, by simpa [upd_apply] using hf⟩, by simpa [upd_apply] using hx,
    by simpa [upd_apply] using hsee⟩

theorem ml_yes (h : Ml E K G l P C N En) (hc : l "c0" = l "w") : M201 E K G l P C N En ∧ l "m" ≠ 0 := by
  obtain ⟨⟨⟨hs, hr, hst⟩, hm, _⟩, _, hsee⟩ := h
  simp only [hc, ↓reduceIte] at hsee
  exact ⟨⟨hs, hr, hst, hsee.symm⟩, hm⟩

theorem ml_no (h : Ml E K G l P C N En) (hc : l "c0" ≠ l "w") : Mx E K G l P C N En (l "x") := by
  obtain ⟨⟨hb, _, _⟩, hx, hsee⟩ := h
  simp only [hc, ↓reduceIte] at hsee
  exact .inr ⟨hb, hsee, hx⟩

theorem mx_some (h : Mx E K G l P C N En (l "c")) (hc : l "c" ≠ 0) :
    M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0 :=
  h.elim (fun a => ⟨a.1, a.2.1, a.2.2, hc⟩) (fun a => absurd a.2.2 hc)

theorem mx_zero (h : Mx E K G l P C N En (l "c")) (hc : l "c" = 0) : SD E K G l P C N En := by
  rcases h with ⟨hm, _, hx⟩ | ⟨⟨hs, hr, hst⟩, h0, _⟩
  · exact m201_zero hm (by rw [← hx]; exact hc)
  · exact sd_ok hs (by rw [hst, down_none h0]) hr

/-! ## The tactics -/

/-- The step at a numeral pc, opened: the predicate there (by its
lemma of files/walk_jp.lean), the instruction, its effect. -/
macro "wopen' " hpc:ident hJ:ident hi:ident j:ident : tactic =>
  `(tactic| (simp only [progL, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at $hi:ident
             subst $hi:ident
             simp only [Jg, $hpc:ident, $j:ident] at $hJ:ident
             simp only [Nx, Jg, execInstr, $hpc:ident, Nat.reduceAdd]))

set_option hygiene false in
/-- A step that carries the pc's facts to the next pc's. -/
macro "wclose' " "[" js:ident,* "]" : tactic =>
  `(tactic| (simp only [$[$js:ident],*]
             first
             | simpa [upd_apply, Store.set_def, Expr.eval, Cond.eval, Ref.eval, Fx, I0, Be, Bq, B18, B19, H31, Hc, Hd, Fw, K80, Ek, Ep, Ep1, Eq1, Eq2, Sp, Sc, Sn, Uc, U161, U222, Um, Ul, Ux, Uq, Mb, M0, Mm, Ml, Mx, Lc, L183,
                      M201, SD, Td, Tl, Tf, Te, N1, Ref.at, Ref.scalar, post_upd, hro.1, hro.2.1, hro.2.2.1,
                      hro.2.2.2.1] using hJ
             | simp_all [upd_apply, Store.set_def, store_ite, cas_other, RO, Expr.eval, Cond.eval, Ref.eval,
                         Fx, I0, Be, Bq, B18, B19, H31, Hc, Hd, Fw, K80, Ek, Ep, Ep1, Eq1, Eq2, Sp, Sc, Sn, Uc, U161, U222, Um, Ul, Ux, Uq, Mb, M0, Mm, Ml, Mx, Lc, L183,
                      M201, SD, Td, Tl, Tf, Te, N1, Ref.at, Ref.scalar, post_upd]))

set_option hygiene false in
/-- The same after a branch, whose condition is `h`. -/
macro "wcloseh' " "[" js:ident,* "]" : tactic =>
  `(tactic| (simp only [$[$js:ident],*]
             first
             | simpa [upd_apply, Store.set_def, Expr.eval, Cond.eval, Ref.eval, Fx, I0, Be, Bq, B18, B19, H31, Hc, Hd, Fw, K80, Ek, Ep, Ep1, Eq1, Eq2, Sp, Sc, Sn, Uc, U161, U222, Um, Ul, Ux, Uq, Mb, M0, Mm, Ml, Mx, Lc, L183,
                      M201, SD, Td, Tl, Tf, Te, N1, Ref.at, Ref.scalar, post_upd, hro.1, hro.2.1, hro.2.2.1,
                      hro.2.2.2.1, h] using hJ
             | simpa [upd_apply, Store.set_def, Expr.eval, Cond.eval, Ref.eval, Fx, I0, Be, Bq, B18, B19, H31, Hc, Hd, Fw, K80, Ek, Ep, Ep1, Eq1, Eq2, Sp, Sc, Sn, Uc, U161, U222, Um, Ul, Ux, Uq, Mb, M0, Mm, Ml, Mx, Lc, L183,
                      M201, SD, Td, Tl, Tf, Te, N1, Ref.at, Ref.scalar, post_upd, hro.1, hro.2.1, hro.2.2.1,
                      hro.2.2.2.1] using hJ
             | simp_all [upd_apply, Store.set_def, store_ite, cas_other, RO, Expr.eval, Cond.eval, Ref.eval,
                         Fx, I0, Be, Bq, B18, B19, H31, Hc, Hd, Fw, K80, Ek, Ep, Ep1, Eq1, Eq2, Sp, Sc, Sn, Uc, U161, U222, Um, Ul, Ux, Uq, Mb, M0, Mm, Ml, Mx, Lc, L183,
                      M201, SD, Td, Tl, Tf, Te, N1, Ref.at, Ref.scalar, post_upd]))

set_option hygiene false in
macro "wdef' " "[" js:ident,* "]" : tactic => `(tactic| (refine ⟨G, ?_⟩; wclose' [$[$js:ident],*]))

set_option hygiene false in
macro "wbr' " "[" js:ident,* "]" : tactic =>
  `(tactic| (refine ⟨G, ?_⟩; split <;> (rename_i h; wcloseh' [$[$js:ident],*])))

/-- A branch's condition, as a proposition on the locals. -/
macro "wcond " h:ident : tactic =>
  `(tactic| simp only [Cond.eval, Expr.eval, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true, beq_eq_false_iff_ne,
                       bne_eq_false_iff_eq, Bool.and_eq_true, Bool.or_eq_true, Decidable.not_not,
                       decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                       Nat.not_lt] at $h:ident)

end Files.Walk
