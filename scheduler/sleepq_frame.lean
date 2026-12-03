-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq

/-!
# scheduler/sleepq_frame.lean

The steps of scheduler/sleepq.lean's invariant by the word they write:
a step that writes no shared word and leaves its CPU's view alone
(`Inv.step_local`), the locks' tickets, the thread's state, mark and
`sq_idx`, and the list words. scheduler/sleepq_step.lean's closers take
each pc to one of these.
-/

set_option warningAsError true

namespace Scheduler.Sleepq
open Model

variable {n : Nat}

theorem upd_eq {α : Type} (f : Fin n → α) (k : Fin n) (a : α) : upd f k a k = a := by simp
theorem upd_ne {α : Type} (f : Fin n → α) {k c : Fin n} (a : α) (h : c ≠ k) : upd f k a c = f c := by
  simp [h]

theorem view_upd (cpu : Fin n → Cpu) (k : Fin n) (c' : Cpu) :
    (fun c => view (upd cpu k c' c)) = upd (fun c => view (cpu c)) k (view c') := by
  funext c; by_cases h : c = k <;> simp [h]

theorem ids_upd {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; rw [upd_eq, hid, h.ids]
  · rw [upd_ne _ _ hck, h.ids]

theorem loc_upd {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hloc : LocOK c') :
    ∀ c, LocOK (upd s.cpu k c' c) := by
  intro c; by_cases hck : c = k
  · subst hck; rw [upd_eq]; exact hloc
  · rw [upd_ne _ _ hck]; exact h.loc c

theorem glob_upd {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (hglob : GlobOK g' c')
    (hother : ∀ c, c ≠ k → GlobOK g' (s.cpu c)) : ∀ c, GlobOK g' (upd s.cpu k c' c) := by
  intro c; by_cases hck : c = k
  · subst hck; rw [upd_eq]; exact hglob
  · rw [upd_ne _ _ hck]; exact hother c hck

theorem hold_upd {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (L : Nat → List Nat)
    (hk : HoldOK g' L c') (hother : ∀ c, c ≠ k → HoldOK g' L (s.cpu c)) :
    ∀ c, HoldOK g' L (upd s.cpu k c' c) := by
  intro c; by_cases hck : c = k
  · subst hck; rw [upd_eq]; exact hk
  · rw [upd_ne _ _ hck]; exact hother c hck

/-- The general step: the new CPU's clauses, the others' over the new
words, and the shared clauses over the new words and views. -/
theorem Inv.step_gen {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) (L' : Nat → List Nat)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK g' c')
    (hother : ∀ c, c ≠ k → GlobOK g' (s.cpu c))
    (hc' : Cross g' L' (upd (fun c => view (s.cpu c)) k (view c')))
    (hk' : HoldOK g' L' c') (ho' : ∀ c, c ≠ k → HoldOK g' L' (s.cpu c)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨ids_upd h k c' hid, h.small, loc_upd h k c' hloc, glob_upd k c' g' hglob hother, L', ?_, ?_⟩
  · show Cross g' L' (fun c => view (upd s.cpu k c' c))
    rw [view_upd]; exact hc'
  · exact hold_upd k c' g' L' hk' ho'

/-- A step that writes no shared word, its CPU's view changing as `hc'`
allows. -/
theorem Inv.step_lview {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) {L : Nat → List Nat}
    (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK s.g c') (hhold : HoldOK s.g L c')
    (hc' : Cross s.g L (upd (fun c => view (s.cpu c)) k (view c'))) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } :=
  h.step_gen k c' s.g L hid hloc hglob (fun c _ => h.glob c) hc' hhold (fun c _ => hh c)

/-- A step that writes no shared word and leaves the CPU's view as it
was. -/
theorem Inv.step_local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) {L : Nat → List Nat}
    (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK s.g c') (hhold : HoldOK s.g L c')
    (hv : view c' = view (s.cpu k)) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } := by
  refine h.step_lview k c' hh hid hloc hglob hhold ?_
  have : upd (fun c => view (s.cpu c)) k (view c') = fun c => view (s.cpu c) := by
    funext c; by_cases hck : c = k
    · subst hck; rw [upd_eq, hv]
    · rw [upd_ne _ _ hck]
  rw [this]; exact hc

/-! ## The locks -/

/-- In a section of its slot-1 or slot-2 lock: past the spin, or at the
spin's test with the owner word just read as its ticket. -/
def own1 (c : Cpu) : Prop := crit1 c ∨ (fresh1 c ∧ c.l "sv" = c.l "tk")
def own2 (c : Cpu) : Prop := crit2 c ∨ (fresh2 c ∧ c.l "sv2" = c.l "tk2")

theorem own1_held {c : Cpu} (h : own1 c) : held1 c := by
  unfold own1 crit1 fresh1 at h; unfold held1; omega

theorem own2_held {c : Cpu} (hl : LocOK c) (h : own2 c) : held2 c := by
  unfold own2 crit2 fresh2 at h; unfold held2
  rcases h with h | ⟨h, _⟩
  · exact ⟨by omega, h.2⟩
  · exact ⟨by omega, hl.hl2 (by omega)⟩

theorem own1_owner {g : Store} {c : Cpu} (hg : GlobOK g c) (h : own1 c) : c.l "tk" = g "lk_owner" (lk1 c) := by
  rcases h with h | ⟨h, e⟩
  · exact hg.cr1 h
  · have h1 := hg.fr1 h
    have h2 := (hg.tk1 (own1_held (Or.inr ⟨h, e⟩))).1
    omega

theorem own2_owner {g : Store} {c : Cpu} (hl : LocOK c) (hg : GlobOK g c) (h : own2 c) :
    c.l "tk2" = g "lk_owner" (c.l "hi") := by
  rcases h with h | ⟨h, e⟩
  · exact hg.cr2 h
  · have h1 := hg.fr2 h
    have h2 := (hg.tk2 (own2_held hl (Or.inr ⟨h, e⟩))).1
    omega

/-- Slot 1's lock is a lock. -/
theorem lk1_range {c : Cpu} (hl : LocOK c) (h : held1 c) : 1 ≤ lk1 c ∧ lk1 c ≤ NQ := by
  unfold held1 at h; unfold lk1
  have hch := hl.chanA
  by_cases hr : 163 ≤ c.pc ∧ c.pc ≤ 318
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
    have := hl.rLoHi (by omega); have := hl.rI (by omega); have := hl.rJ (by omega)
    have := hch (by omega); have := hl.chanDa (by omega)
    simp only [NQ]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
    rcases h with h | h | h | h | h | h
    · have := hl.wI (by omega); have := hch (by omega); simp only [NQ]; omega
    · have := hl.wI (by omega); have := hch (by omega); simp only [NQ]; omega
    · have := hl.kI (by omega); have := hch (by omega); simp only [NQ]; omega
    · omega
    · have := hl.kNZ (by omega); have := hl.kQ (by omega); omega
    · have := hl.kNZ (by omega); have := hl.kQ (by omega); omega

theorem hi_range {c : Cpu} (hl : LocOK c) (h : held2 c) : 1 ≤ c.l "hi" ∧ c.l "hi" ≤ NQ := by
  unfold held2 at h
  have := hl.rLoHi (by omega); have := hl.rI (by omega); have := hl.rJ (by omega)
  have := hl.chanA (by omega); have := hl.chanDa (by omega)
  simp only [NQ]; omega

theorem view_h1q {c : Cpu} (h : held1 c) : (view c).h1q = lk1 c := by simp [view, h]
theorem view_h1t {c : Cpu} (h : held1 c) : (view c).h1t = c.l "tk" := by simp [view, h]
theorem view_h2q {c : Cpu} (h : held2 c) : (view c).h2q = c.l "hi" := by simp [view, h]
theorem view_h2t {c : Cpu} (h : held2 c) : (view c).h2t = c.l "tk2" := by simp [view, h]

/-- The CPU holding lock `q` by either slot. -/
def ownsQ (c : Cpu) (q : Nat) : Prop := (own1 c ∧ lk1 c = q) ∨ (own2 c ∧ c.l "hi" = q)

/-- One CPU holds a lock. -/
theorem Inv.excl {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    {c c' : Fin n} {q : Nat} (h1 : ownsQ (s.cpu c) q) (h2 : ownsQ (s.cpu c') q) : c = c' := by
  refine Classical.byContradiction fun hne => ?_
  have hl := h.loc c; have hl' := h.loc c'
  have hg := h.glob c; have hg' := h.glob c'
  rcases h1 with ⟨a, ea⟩ | ⟨a, ea⟩ <;> rcases h2 with ⟨b, eb⟩ | ⟨b, eb⟩
  · have ha := own1_held a; have hb := own1_held b
    have := hc.tx.dist11 c c' hne (by simp only [view_h1q ha]; have := lk1_range hl ha; omega)
      (by simp only [view_h1q ha, view_h1q hb]; omega)
    simp only [view_h1t ha, view_h1t hb] at this
    have e1 := own1_owner hg a; have e2 := own1_owner hg' b
    rw [ea] at e1; rw [eb] at e2; omega
  · have ha := own1_held a; have hb := own2_held hl' b
    have := hc.tx.dist12 c c' (by simp only [view_h1q ha]; have := lk1_range hl ha; omega)
      (by simp only [view_h1q ha, view_h2q hb]; omega)
    simp only [view_h1t ha, view_h2t hb] at this
    have e1 := own1_owner hg a; have e2 := own2_owner hl' hg' b
    rw [ea] at e1; rw [eb] at e2; omega
  · have ha := own2_held hl a; have hb := own1_held b
    have := hc.tx.dist12 c' c (by simp only [view_h1q hb]; have := lk1_range hl' hb; omega)
      (by simp only [view_h1q hb, view_h2q ha]; omega)
    simp only [view_h1t hb, view_h2t ha] at this
    have e1 := own2_owner hl hg a; have e2 := own1_owner hg' b
    rw [ea] at e1; rw [eb] at e2; omega
  · have ha := own2_held hl a; have hb := own2_held hl' b
    have := hc.tx.dist22 c c' hne (by simp only [view_h2q ha]; have := hi_range hl ha; omega)
      (by simp only [view_h2q ha, view_h2q hb]; omega)
    simp only [view_h2t ha, view_h2t hb] at this
    have e1 := own2_owner hl hg a; have e2 := own2_owner hl' hg' b
    rw [ea] at e1; rw [eb] at e2; omega

/-! ## Congruence: a clause group survives a step that changes none of
the words and view fields it reads -/

/-- A view field of the CPUs after `k`'s view becomes `v'`, when `v'`
agrees with `k`'s old view on it. -/
theorem fld_upd {V : Fin n → View} {k : Fin n} {v' : View} (f : View → Nat) (hf : f v' = f (V k)) :
    ∀ c, f (upd V k v' c) = f (V c) := by
  intro c; by_cases h : c = k
  · subst h; rw [upd_eq]; exact hf
  · rw [upd_ne _ _ h]

theorem CL.congr {g g' : Store} {L : Nat → List Nat} {V V' : Fin n → View} (h : CL g L V)
    (hh : ∀ i, g' "head" i = g "head" i) (hn : ∀ i, g' "nxt" i = g "nxt" i)
    (ht : ∀ i, g' "tail" i = g "tail" i) (hp : ∀ i, g' "prv" i = g "prv" i)
    (htl : ∀ c, (V' c).tl = (V c).tl) (hpv : ∀ c, (V' c).pv = (V c).pv) : CL g' L V' := by
  have hN : Nxt g' = Nxt g := by funext a b; simp only [Nxt, hn]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  exact ⟨by simpa only [hh, hN] using a1, a2, a3, a4, by simpa only [ht, htl] using a5,
    by simpa only [hp, hpv] using a6, by simpa only [hp, hpv] using a7⟩

theorem CM.congr {g g' : Store} {L : Nat → List Nat} {V V' : Fin n → View} (h : CM g L V)
    (hs : ∀ i, g' "state" i = g "state" i) (hq : ∀ i, g' "sqi" i = g "sqi" i)
    (hm : ∀ i, g' "mark" i = g "mark" i)
    (hph : ∀ c, (V' c).ph = (V c).ph) (hphQ : ∀ c, (V' c).phQ = (V c).phQ)
    (hoff : ∀ c, (V' c).off = (V c).off) (htrn : ∀ c, (V' c).trn = (V c).trn)
    (hlag : ∀ c, (V' c).lag = (V c).lag) (hlagJ : ∀ c, (V' c).lagJ = (V c).lagJ)
    (hwv : ∀ c, (V' c).wv = (V c).wv) (hwq : ∀ c, (V' c).wq = (V c).wq)
    (hkk : ∀ c, (V' c).kk = (V c).kk) : CM g' L V' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  exact ⟨by simpa only [hs, hph, hphQ] using a1, by simpa only [hoff] using a2,
    by simpa only [hs, hph, hoff] using a3, by simpa only [hoff] using a4,
    by simpa only [hq, hlag, hlagJ] using a5, by simpa only [hq, hwv, hwq] using a6,
    by simpa only [hq] using a7, by simpa only [hq, htrn] using a8, by simpa only [hq, hlag] using a9,
    by simpa only [hlag, hlagJ] using a10, by simpa only [hq, hoff, hwq] using a11,
    by simpa only [hs, hm, hq, hph, hoff] using a12, by simpa only [hm, htrn, hph, hkk] using a13⟩

theorem CT.congr {g g' : Store} {V V' : Fin n → View} (h : CT g V)
    (ho : ∀ i, g' "lk_owner" i = g "lk_owner" i) (hx : ∀ i, g' "lk_next" i = g "lk_next" i)
    (h1q : ∀ c, (V' c).h1q = (V c).h1q) (h1t : ∀ c, (V' c).h1t = (V c).h1t)
    (h2q : ∀ c, (V' c).h2q = (V c).h2q) (h2t : ∀ c, (V' c).h2t = (V c).h2t) : CT g' V' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨by simpa only [ho, hx] using a1, by simpa only [h1q, h1t] using a2,
    by simpa only [h1q, h1t, h2q, h2t] using a3, by simpa only [h2q, h2t] using a4⟩

/-- What a CPU's `GlobOK` reads, by its pc. -/
def readsG (c : Cpu) (w : String) (i : Nat) : Prop :=
  (w = "current" ∧ i = c.id ∧ 1 ≤ c.pc) ∨
  (w = "sqi" ∧ ((i = c.l "t" ∧ (sqWin c ∨ c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 81))) ∨
                (i = c.id + 1 ∧ (c.pc ≤ 47 ∨ (55 ≤ c.pc ∧ c.pc ≤ 59) ∨
                  (60 ≤ c.pc ∧ c.pc ≤ 67 ∧ c.l "r" ≠ 0) ∨ 87 ≤ c.pc)) ∨
                (i = c.l "kt" ∧ c.pc = 334 ∧ c.l "i2" = c.l "i") ∨
                (i = c.l "dt" ∧ (c.pc = 141 ∨ c.pc = 218 ∨ c.pc = 276)) ∨ (i = c.l "kt" ∧ c.pc = 352) ∨
                (i = c.l "nc" ∧ (c.pc = 285 ∨ (287 ≤ c.pc ∧ c.pc ≤ 303))))) ∨
  (w = "state" ∧ i = c.id + 1 ∧ ((2 ≤ c.pc ∧ (c.pc ≤ 80 ∨ 88 ≤ c.pc)) ∨ c.pc = 87 ∨
                ((c.pc = 83 ∨ c.pc = 86) ∧ c.l "st2" ≠ BLOCKED))) ∨
  (w = "mark" ∧ ((i = c.id + 1 ∧ 87 ≤ c.pc ∧ c.pc ≤ 91) ∨
                 (i = c.l "dt" ∧ ((140 ≤ c.pc ∧ c.pc ≤ 141) ∨ (217 ≤ c.pc ∧ c.pc ≤ 218) ∨
                   (275 ≤ c.pc ∧ c.pc ≤ 276))) ∨
                 (i = c.l "kt" ∧ ((c.pc = 336 ∧ c.l "mk" ≠ 0) ∨ (337 ≤ c.pc ∧ c.pc ≤ 352))))) ∨
  ((w = "lk_owner" ∨ w = "lk_next") ∧ ((i = lk1 c ∧ held1 c) ∨ (i = c.l "hi" ∧ (held2 c ∨ fresh2 c))))

theorem GlobOK.frame {g g' : Store} {c : Cpu} (h : GlobOK g c)
    (hf : ∀ w i, readsG c w i → g' w i = g w i) : GlobOK g' c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ := h
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun h1 h2 => ?_, fun hp => ?_, fun h1 h2 => ?_,
    fun hp => ?_, fun h1 h2 => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_,
    fun hp => ?_, fun hp => ?_, fun hp => ?_, ⟨fun hp => ?_, fun hp => ?_⟩, fun hp => ?_⟩
  · rw [hf _ _ (by simp [readsG, hp])]; exact a1 hp
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, hp⟩⟩))]; exact a2 hp
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, hp⟩)⟩))]; exact a3 hp
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨h1, h2⟩⟩)))]
    exact a4 h1 h2
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl hp)⟩)))]
    exact a5 hp
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨h1, h2⟩)⟩)))]
    exact a6 h1 h2
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, hp⟩⟩))))]
    exact a7 hp
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))⟩))]
    exact a8 h1 h2
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, hp⟩)⟩))))]
    exact a9 hp
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, hp⟩)⟩))))]
    exact a10 hp
  · have := a11 hp
    rw [hf "lk_owner" _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl ⟨rfl, hp⟩⟩)))),
      hf "lk_next" _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl ⟨rfl, hp⟩⟩))))]
    exact this
  · rw [hf "lk_owner" _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl ⟨rfl, own1_held (Or.inl hp)⟩⟩))))]
    exact a12 hp
  · rw [hf "lk_owner" _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl ⟨rfl, by unfold fresh1 at hp; unfold held1; omega⟩⟩))))]
    exact a13 hp
  · have := a14 hp
    rw [hf "lk_owner" _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr ⟨rfl, Or.inl hp⟩⟩)))),
      hf "lk_next" _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inr ⟨rfl, Or.inl hp⟩⟩))))]
    exact this
  · rw [hf "lk_owner" _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr ⟨rfl, Or.inl (by unfold crit2 at hp; unfold held2; omega)⟩⟩))))]
    exact a15 hp
  · rw [hf "lk_owner" _ (by unfold readsG; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr ⟨rfl, Or.inr hp⟩⟩))))]
    exact a16 hp
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hp⟩)))⟩))]
    exact a17.1 hp
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hp⟩))))⟩))]
    exact a17.2 hp
  · rw [hf _ _ (by unfold readsG; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hp⟩))))⟩))]
    exact a18 hp

/-- What a CPU's `HoldOK` reads of the words, by its pc. -/
def readsH (c : Cpu) (w : String) (i : Nat) : Prop :=
  (w = "nxt" ∧ ((i = c.l "et" ∧ (enqPre c ∨ enqPost c)) ∨ (i = c.l "ut" ∧ unlPre c))) ∨
  (w = "tail" ∧ ((i = c.l "eq" ∧ (enqPre c ∨ enqPost c)) ∨ (i = c.l "uq" ∧ unlMid c))) ∨
  (w = "prv" ∧ ((i = c.l "et" ∧ enqPre c) ∨ (i = c.l "ut" ∧ unlPre c) ∨ (i = c.l "nx" ∧ unlMid c)))

theorem HoldOK.frame {g g' : Store} {L : Nat → List Nat} {c : Cpu} (h : HoldOK g L c)
    (hf : ∀ w i, readsH c w i → g' w i = g w i) : HoldOK g' L c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
  refine ⟨fun h1 h2 => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, a5, fun h1 h2 => ?_, fun hp => ?_,
    a8, a9, fun h1 h2 => ?_, fun h1 h2 => ?_, a12, a13, a14, a15⟩
  · rw [hf _ _ (by unfold readsH; exact Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl h1⟩⟩)]; exact a1 h1 h2
  · have : enqPre c := by unfold enqPre; unfold enqAt at hp ⊢; omega
    rw [hf _ _ (by unfold readsH; exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl this⟩⟩))]; exact a2 hp
  · have : enqPre c := by unfold enqPre; unfold enqAt at hp ⊢; omega
    rw [hf _ _ (by unfold readsH; exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, this⟩⟩))]; exact a3 hp
  · obtain ⟨e1, e2, e3⟩ := a4 hp
    refine ⟨e1, ?_, ?_⟩
    · rw [hf _ _ (by unfold readsH; exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr hp⟩⟩))]; exact e2
    · rw [hf _ _ (by unfold readsH; exact Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr hp⟩⟩)]; exact e3
  · rw [hf _ _ (by unfold readsH; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, h1⟩)⟩))]; exact a6 h1 h2
  · have : unlPre c := by unfold unlPre; unfold unlAt at hp ⊢; omega
    rw [hf _ _ (by unfold readsH; exact Or.inl ⟨rfl, Or.inr ⟨rfl, this⟩⟩)]; exact a7 hp
  · obtain ⟨e1, e2⟩ := a10 h1 h2
    refine ⟨e1, ?_⟩
    rw [hf _ _ (by unfold readsH; exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, h1⟩⟩))]; exact e2
  · obtain ⟨e1, e2⟩ := a11 h1 h2
    refine ⟨e1, ?_⟩
    rw [hf _ _ (by unfold readsH; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, h1⟩)⟩))]; exact e2

/-! ## Stores nothing reads, and `current` -/

theorem set_ne {g : Store} {w w' : String} {i v : Nat} (h : w' ≠ w) (j : Nat) : g.set w i v w' j = g w' j := by
  simp [Store.set_def, h]

theorem view_same {V : Fin n → View} {k : Fin n} {v' : View} (hv : v' = V k) : upd V k v' = V := by
  funext c; by_cases hck : c = k
  · subst hck; rw [upd_eq, hv]
  · rw [upd_ne _ _ hck]

/-- A store to a word no clause reads (a waiter's channel, the CPU's
block lock), the CPU's view as it was. -/
theorem Inv.step_irr {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (i v : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hw : w ≠ "head" ∧ w ≠ "nxt" ∧ w ≠ "tail" ∧ w ≠ "prv" ∧ w ≠ "state" ∧ w ≠ "sqi" ∧ w ≠ "mark" ∧
          w ≠ "lk_owner" ∧ w ≠ "lk_next" ∧ w ≠ "current")
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK s.g c') (hhold : HoldOK s.g L c')
    (hv : view c' = view (s.cpu k)) :
    Inv { s with g := s.g.set w i v, cpu := upd s.cpu k c' } := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := hw
  have hG : ∀ (c : Cpu), GlobOK s.g c → GlobOK (s.g.set w i v) c := fun c hg => hg.frame (fun w' j hr => by
    unfold readsG at hr
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e | e, _⟩ <;> subst e <;> exact set_ne (Ne.symm ‹_›) j)
  have hH : ∀ (c : Cpu), HoldOK s.g L c → HoldOK (s.g.set w i v) L c := fun c hk => hk.frame (fun w' j hr => by
    unfold readsH at hr
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> subst e <;> exact set_ne (Ne.symm ‹_›) j)
  refine h.step_gen k c' _ L hid hloc (hG _ hglob) (fun c _ => hG _ (h.glob c)) ?_ (hH _ hhold)
    (fun c _ => hH _ (hh c))
  rw [view_same hv]
  obtain ⟨hl, hm, ht⟩ := hc
  exact ⟨hl.congr (set_ne (Ne.symm w1)) (set_ne (Ne.symm w2)) (set_ne (Ne.symm w3)) (set_ne (Ne.symm w4))
      (fun _ => rfl) (fun _ => rfl),
    hm.congr (set_ne (Ne.symm w5)) (set_ne (Ne.symm w6)) (set_ne (Ne.symm w7)) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    ht.congr (set_ne (Ne.symm w8)) (set_ne (Ne.symm w9)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)⟩

/-- The once-per-CPU write of `current`, which only its own CPU reads. -/
theorem Inv.step_cur {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (v : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "current" (s.cpu k).id v) c')
    (hhold : HoldOK s.g L c') (hv : view c' = view (s.cpu k)) :
    Inv { s with g := s.g.set "current" (s.cpu k).id v, cpu := upd s.cpu k c' } := by
  have hG : ∀ c, c ≠ k → GlobOK (s.g.set "current" (s.cpu k).id v) (s.cpu c) := fun c hck =>
    (h.glob c).frame (fun w' j hr => by
      unfold readsG at hr
      rcases hr with ⟨e, ej, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e | e, _⟩ <;> subst e
      · have : j ≠ (s.cpu k).id := by
          rw [ej, h.ids, h.ids]; exact fun e => hck (Fin.ext e)
        simp [Store.set_def, this]
      all_goals exact set_ne (by decide) j)
  have hH : ∀ (c : Cpu), HoldOK s.g L c → HoldOK (s.g.set "current" (s.cpu k).id v) L c := fun c hk =>
    hk.frame (fun w' j hr => by
      unfold readsH at hr
      rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> subst e <;> exact set_ne (by decide) j)
  refine h.step_gen k c' _ L hid hloc hglob hG ?_ (hH _ hhold) (fun c _ => hH _ (hh c))
  rw [view_same hv]
  obtain ⟨hl, hm, ht⟩ := hc
  exact ⟨hl.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide))
      (fun _ => rfl) (fun _ => rfl),
    hm.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    ht.congr (set_ne (by decide)) (set_ne (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)⟩

/-! ## A thread's own state -/

/-- A thread whose CPU is not in phases 2 to 4 is on no list. -/
theorem CM.not_mem {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n}
    (hph : (V k).ph < 2 ∨ 4 < (V k).ph) (q : Nat) : k.val + 1 ∉ L q := by
  intro hm
  obtain ⟨w, ew, h2, h4, _, _⟩ := h.member q _ hm
  have : w = k := Fin.ext (by omega)
  subst this; omega

/-- A thread whose CPU is not in phase 4 is no one's to wake. -/
theorem CM.not_off {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n}
    (hph : (V k).ph ≠ 4) (c : Fin n) : (V c).off ≠ k.val + 1 := by
  intro e
  obtain ⟨w, ew, h4, _⟩ := h.pendSt c (by omega)
  have : w = k := Fin.ext (by omega)
  subst this; exact hph h4

/-- A store to the state of a thread on no list, held off by no one,
whose CPU is not asleep. -/
theorem CM.set_state {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {τ v : Nat}
    (hl : ∀ q, τ ∉ L q) (ho : ∀ c, (V c).off ≠ τ) (hw : ∀ w : Fin n, ((V w).ph = 3 ∨ (V w).ph = 4) → w.val + 1 ≠ τ) :
    CM (g.set "state" τ v) L V := by
  have hs : ∀ τ', τ' ≠ τ → g.set "state" τ v "state" τ' = g "state" τ' := fun τ' hne => by
    simp [Store.set_def, hne]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  refine ⟨fun q τ' hm => ?_, a2, fun c hc => ?_, a4, fun q τ' hm => ?_, fun τ' hq => ?_, fun τ' => ?_, a8, a9,
    a10, a11, fun w hw' => ?_, fun τ' h0 hcm hmk => ?_⟩
  · obtain ⟨w, e1, e2, e3, e4, e5⟩ := a1 q τ' hm
    exact ⟨w, e1, e2, e3, e4, fun h3 => by rw [hs _ (fun e => hl q (e ▸ hm))]; exact e5 h3⟩
  · obtain ⟨w, e1, e2, e3⟩ := a3 c hc
    exact ⟨w, e1, e2, by rw [hs _ (ho c)]; exact e3⟩
  · simpa [Store.set_def] using a5 q τ' hm
  · simpa [Store.set_def] using a6 τ' (by simpa [Store.set_def] using hq)
  · simpa [Store.set_def] using a7 τ'
  · rw [hs _ (hw w hw')]
    have := a12 w hw'
    simpa [Store.set_def] using this
  · simpa [Store.set_def] using a13 τ' h0 hcm (by simpa [Store.set_def] using hmk)

/-- The other CPUs' clauses over a store to `k`'s own thread's state,
which only `k` reads. -/
theorem glob_own_state {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) :
    ∀ c, c ≠ k → GlobOK (s.g.set "state" ((s.cpu k).id + 1) v) (s.cpu c) := fun c hck =>
  (h.glob c).frame (fun w' j hr => by
    unfold readsG at hr
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, ej, _⟩ | ⟨e, _⟩ | ⟨e | e, _⟩ <;> subst e
    · exact set_ne (by decide) j
    · exact set_ne (by decide) j
    · have : j ≠ (s.cpu k).id + 1 := by
        rw [ej, h.ids, h.ids]; exact fun e => hck (Fin.ext (by omega))
      simp [Store.set_def, this]
    all_goals exact set_ne (by decide) j)

theorem hold_state {g : Store} {L : Nat → List Nat} {c : Cpu} (hk : HoldOK g L c) (τ v : Nat) :
    HoldOK (g.set "state" τ v) L c :=
  hk.frame (fun w' j hr => by
    unfold readsH at hr
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> subst e <;> exact set_ne (by decide) j)

/-- A thread's own store to its state outside its sleep (its first,
and on its way out). -/
theorem Inv.step_ownState {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ v : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hτ : τ = (s.cpu k).id + 1) (hph : (view (s.cpu k)).ph = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "state" τ v) c')
    (hhold : HoldOK s.g L c') (hv : view c' = view (s.cpu k)) :
    Inv { s with g := s.g.set "state" τ v, cpu := upd s.cpu k c' } := by
  subst hτ
  have hk : (s.cpu k).id + 1 = k.val + 1 := by rw [h.ids]
  refine h.step_gen k c' _ L hid hloc hglob (glob_own_state h k v) ?_ (hold_state hhold _ _)
    (fun c _ => hold_state (hh c) _ _)
  rw [view_same hv]
  obtain ⟨hl, hm, ht⟩ := hc
  refine ⟨hl.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide))
      (fun _ => rfl) (fun _ => rfl), hm.set_state (fun q => ?_) (fun c => ?_) (fun w hw => ?_),
    ht.congr (set_ne (by decide)) (set_ne (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)⟩
  · rw [hk]; exact hm.not_mem (V := fun c => view (s.cpu c)) (k := k) (by simp only [hph]; omega) q
  · rw [hk]; exact hm.not_off (V := fun c => view (s.cpu c)) (k := k) (by simp only [hph]; omega) c
  · rw [hk]; intro e
    have : w = k := Fin.ext (by omega)
    subst this; simp only [hph] at hw; omega

/-- The waiter's BLOCKED, published holding its lock: phase 2 to 3. -/
theorem Inv.step_block {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hτ : τ = (s.cpu k).id + 1) (hph : (view (s.cpu k)).ph = 2) (hon : τ ∈ L (view (s.cpu k)).phQ)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "state" τ BLOCKED) c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with ph := 3 }) :
    Inv { s with g := s.g.set "state" τ BLOCKED, cpu := upd s.cpu k c' } := by
  subst hτ
  have hk : (s.cpu k).id + 1 = k.val + 1 := by rw [h.ids]
  refine h.step_gen k c' _ L hid hloc hglob (glob_own_state h k _) ?_ (hold_state hhold _ _)
    (fun c _ => hold_state (hh c) _ _)
  obtain ⟨hl, hm, ht⟩ := hc
  have hv' : ∀ (f : View → Nat), f { view (s.cpu k) with ph := 3 } = f (view (s.cpu k)) →
      ∀ c, f (upd (fun c => view (s.cpu c)) k (view c') c) = f (view (s.cpu c)) := fun f hf =>
    fld_upd (V := fun c => view (s.cpu c)) f (by rw [hv]; exact hf)
  have hs : ∀ τ', τ' ≠ k.val + 1 → (s.g.set "state" ((s.cpu k).id + 1) BLOCKED) "state" τ' = s.g "state" τ' :=
    fun τ' hne => by simp [Store.set_def, hk, hne]
  have hph' : ∀ c, (upd (fun c => view (s.cpu c)) k (view c') c).ph =
      if c = k then 3 else (view (s.cpu c)).ph := by
    intro c; by_cases e : c = k
    · subst e; simp [hv]
    · simp [e]
  refine ⟨hl.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide))
      (hv' View.tl rfl) (hv' View.pv rfl), ?_,
    ht.congr (set_ne (by decide)) (set_ne (by decide)) (hv' View.h1q rfl) (hv' View.h1t rfl) (hv' View.h2q rfl)
      (hv' View.h2t rfl)⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hm
  have e_off := hv' View.off rfl; have e_trn := hv' View.trn rfl; have e_lag := hv' View.lag rfl
  have e_lagJ := hv' View.lagJ rfl; have e_wv := hv' View.wv rfl; have e_wq := hv' View.wq rfl
  have e_kk := hv' View.kk rfl; have e_phQ := hv' View.phQ rfl
  refine ⟨fun q τ' hm => ?_, by simpa only [e_off] using a2, fun c hc => ?_, by simpa only [e_off] using a4,
    by simpa [Store.set_def, e_lag, e_lagJ] using a5, by simpa [Store.set_def, e_wv, e_wq] using a6,
    by simpa [Store.set_def] using a7, by simpa [Store.set_def, e_trn] using a8,
    by simpa [Store.set_def, e_lag] using a9, by simpa only [e_lag, e_lagJ] using a10,
    by simpa [Store.set_def, e_off, e_wq] using a11, fun w hw => ?_, fun τ' h0 hcm hmk => ?_⟩
  · obtain ⟨w, e1, e2, e3, e4, e5⟩ := a1 q τ' hm
    by_cases ew : w = k
    · subst ew
      refine ⟨w, e1, by rw [hph' w]; simp, by rw [hph' w]; simp, fun _ => by rw [e_phQ]; exact e4 (by omega), ?_⟩
      intro _; rw [← e1, ← hk]; simp [Store.set_def]
    · refine ⟨w, e1, by rw [hph' w, ite_eq_right ew]; exact e2, by rw [hph' w, ite_eq_right ew]; exact e3,
        fun h3 => by rw [e_phQ]; exact e4 (by rw [hph' w, ite_eq_right ew] at h3; exact h3), fun h3 => ?_⟩
      rw [hs _ (by rw [← e1]; exact fun e => ew (Fin.ext (by omega)))]
      exact e5 (by rw [hph' w, ite_eq_right ew] at h3; exact h3)
  · rw [e_off] at hc ⊢
    obtain ⟨w, e1, e2, e3⟩ := a3 c hc
    have ew : w ≠ k := fun e => by subst e; simp only [hph] at e2; omega
    refine ⟨w, e1, by rw [hph' w, ite_eq_right ew]; exact e2, ?_⟩
    rw [hs _ (by rw [← e1]; exact fun e => ew (Fin.ext (by omega)))]; exact e3
  · by_cases ew : w = k
    · subst ew
      left
      refine ⟨by rw [← hk]; simp [Store.set_def], Or.inl ⟨(view (s.cpu w)).phQ, ?_⟩⟩
      rw [h.ids] at hon; exact hon
    · rw [hph' w, ite_eq_right ew] at hw
      have hne : w.val + 1 ≠ k.val + 1 := fun e => ew (Fin.ext (by omega))
      rcases a12 w hw with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
      · exact Or.inl ⟨by rw [hs _ hne]; exact b1, by simpa only [e_off] using b2⟩
      · exact Or.inr ⟨by rw [hph' w, ite_eq_right ew]; exact b1, by rw [hs _ hne]; exact b2, by simpa [Store.set_def] using b3,
          by simpa [Store.set_def] using b4⟩
  · have hcm' : (∃ q, τ' ∈ L q) ∨ (∃ c, (view (s.cpu c)).trn = τ') ∨
        ∃ w : Fin n, w.val + 1 = τ' ∧ (view (s.cpu w)).ph = 1 := by
      rcases hcm with h1 | ⟨c, hc⟩ | ⟨w, e1, e2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨c, by rw [← e_trn c]; exact hc⟩)
      · refine Or.inr (Or.inr ⟨w, e1, ?_⟩)
        by_cases ew : w = k
        · subst ew; rw [hph' w] at e2; simp at e2
        · rw [hph' w, ite_eq_right ew] at e2; exact e2
    obtain ⟨c, hc⟩ := a13 τ' h0 hcm' (by simpa [Store.set_def] using hmk)
    exact ⟨c, by rw [e_kk c]; exact hc⟩

/-! ## The wake: BLOCKED to WAKING -/

theorem view_trn_off (c : Cpu) (h : (view c).trn ≠ 0) : (view c).off = (view c).trn := by
  unfold view at h ⊢
  by_cases ht : transit c
  · simp [ht]
  · simp [ht] at h

/-- The thread a dequeuer holds off its list is no one else's, and is on
no list. -/
theorem CM.off_unique {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k c : Fin n}
    (hk : (V k).off ≠ 0) (e : (V c).off = (V k).off) : c = k :=
  Classical.byContradiction fun hne => h.pendU k c (Ne.symm hne) hk e.symm

/-- The dequeuer's compare-and-swap of its thread's state, BLOCKED to
WAKING: its hold on the thread ends, and the thread's sleep is over with
its reason in its mark. -/
theorem Inv.step_wake {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hoff : (view (s.cpu k)).off = τ) (hτ : τ ≠ 0) (hwv : (view (s.cpu k)).wv = τ)
    (hkk : (view (s.cpu k)).kk = 0 ∨ (view (s.cpu k)).kk = τ) (htrn : (view (s.cpu k)).trn = 0)
    (hmark : s.g "mark" τ ≠ 0) (hsqi : s.g "sqi" τ = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "state" τ WAKING) c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with off := 0, wv := 0, wq := 0, kk := 0 }) :
    Inv { s with g := s.g.set "state" τ WAKING, cpu := upd s.cpu k c' } := by
  obtain ⟨hl, hm, ht⟩ := hc
  have hoffk : (view (s.cpu k)).off ≠ 0 := by rw [hoff]; exact hτ
  have hnot : ∀ q, τ ∉ L q := fun q => by rw [← hoff]; exact hm.offNot k q hoffk
  obtain ⟨w0, ew0, hw04, hst⟩ := hm.pendSt k hoffk
  rw [hoff] at ew0 hst
  have hs : ∀ τ', τ' ≠ τ → (s.g.set "state" τ WAKING) "state" τ' = s.g "state" τ' := fun τ' hne => by
    simp [Store.set_def, hne]
  -- The other CPUs' clauses: only τ's waiter reads its state, asleep, and BLOCKED.
  have hother : ∀ c, c ≠ k → GlobOK (s.g.set "state" τ WAKING) (s.cpu c) := fun c _ =>
    (h.glob c).frame (fun w' j hr => by
      by_cases ew : w' = "state" ∧ j = τ
      · obtain ⟨e1, e2⟩ := ew; subst e1 e2
        unfold readsG at hr
        rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, ej, hp⟩ | ⟨e, _⟩ | ⟨e | e, _⟩
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · have hcw : c = w0 := Fin.ext (by rw [h.ids] at ej; omega)
          subst hcw
          have hph4 := hw04
          simp only [view] at hph4
          have hpc : 82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 86 := by
            revert hph4; unfold ph1; split <;> (try split) <;> (try split) <;> (try split) <;> omega
          rcases hp with ⟨_, hp⟩ | hp | ⟨hp, hst2⟩
          · omega
          · omega
          · have := (h.glob c).st2 hp hst2
            rw [← ej] at this; rw [this] at hst; exact absurd hst (by decide)
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact absurd e (by decide)
      · simp only [Store.set_def]
        rw [ite_eq_right (fun e => ew ⟨e.1, e.2⟩)])
  refine h.step_gen k c' _ L hid hloc hglob hother ?_ (hold_state hhold _ _) (fun c _ => hold_state (hh c) _ _)
  have hv' : ∀ (f : View → Nat), f { view (s.cpu k) with off := 0, wv := 0, wq := 0, kk := 0 } = f (view (s.cpu k)) →
      ∀ c, f (upd (fun c => view (s.cpu c)) k (view c') c) = f (view (s.cpu c)) := fun f hf =>
    fld_upd (V := fun c => view (s.cpu c)) f (by rw [hv]; exact hf)
  have hz : ∀ (f : View → Nat), f { view (s.cpu k) with off := 0, wv := 0, wq := 0, kk := 0 } = 0 →
      ∀ c, f (upd (fun c => view (s.cpu c)) k (view c') c) = if c = k then 0 else f (view (s.cpu c)) := by
    intro f hf c; by_cases e : c = k
    · subst e; simp [hv, hf]
    · simp [e]
  have e_off := hz View.off rfl; have e_wv := hz View.wv rfl; have e_wq := hz View.wq rfl
  have e_kk := hz View.kk rfl
  have e_ph := hv' View.ph rfl; have e_phQ := hv' View.phQ rfl; have e_trn := hv' View.trn rfl
  have e_lag := hv' View.lag rfl; have e_lagJ := hv' View.lagJ rfl
  refine ⟨hl.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide))
      (hv' View.tl rfl) (hv' View.pv rfl), ?_,
    ht.congr (set_ne (by decide)) (set_ne (by decide)) (hv' View.h1q rfl) (hv' View.h1t rfl) (hv' View.h2q rfl)
      (hv' View.h2t rfl)⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hm
  have offne : ∀ c, c ≠ k → (view (s.cpu c)).off ≠ τ := fun c hck e => by
    rw [← hoff] at e; exact hck (CM.off_unique ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ hoffk e)
  refine ⟨fun q τ' hq => ?_, fun c q hc0 => ?_, fun c hc0 => ?_, fun c c₂ hcc hc0 => ?_,
    fun q τ' hq => ?_, fun τ' hq => ?_, by simpa [Store.set_def] using a7, by simpa [Store.set_def, e_trn] using a8,
    by simpa [Store.set_def, e_lag] using a9, by simpa only [e_lag, e_lagJ] using a10,
    fun c hc0 => ?_, fun w hw => ?_, fun τ' h0 hcm hmk => ?_⟩
  · obtain ⟨w, e1, e2, e3, e4, e5⟩ := a1 q τ' hq
    refine ⟨w, e1, by rw [e_ph]; exact e2, by rw [e_ph]; exact e3, fun h3 => by rw [e_phQ]; exact e4 (by rw [e_ph] at h3; exact h3),
      fun h3 => ?_⟩
    rw [hs _ (fun e => hnot q (e ▸ hq))]; exact e5 (by rw [e_ph] at h3; exact h3)
  · rw [e_off] at hc0 ⊢
    by_cases e : c = k
    · simp [e] at hc0
    · simp only [e, ite_false]; simp only [e, ite_false] at hc0; exact a2 c q hc0
  · rw [e_off] at hc0 ⊢
    by_cases e : c = k
    · simp [e] at hc0
    · simp only [e, ite_false] at hc0 ⊢
      obtain ⟨w, e1, e2, e3⟩ := a3 c hc0
      exact ⟨w, e1, by rw [e_ph]; exact e2, by rw [hs _ (offne c e)]; exact e3⟩
  · rw [e_off, e_off]; rw [e_off] at hc0
    by_cases e : c = k
    · simp [e] at hc0
    · simp only [e, ite_false] at hc0 ⊢
      by_cases e2 : c₂ = k
      · simp only [e2, ite_true]; exact hc0
      · simp only [e2, ite_false]; exact a4 c c₂ hcc hc0
  · simpa [Store.set_def, e_lag, e_lagJ] using a5 q τ' hq
  · have hq' : s.g "sqi" τ' ≠ 0 := by simpa [Store.set_def] using hq
    have hne : τ' ≠ τ := fun e => by rw [e] at hq'; exact hq' hsqi
    simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    rcases a6 τ' hq' with h1 | ⟨c, hc1, hc2⟩
    · exact Or.inl h1
    · have hck : c ≠ k := fun e => by subst e; rw [hwv] at hc1; exact hne hc1.symm
      exact Or.inr ⟨c, by rw [e_wv]; simp only [hck, ite_false]; exact hc1, by rw [e_wq]; simp only [hck, ite_false]; exact hc2⟩
  · rw [e_off] at hc0 ⊢; rw [e_wq]
    by_cases e : c = k
    · simp [e] at hc0
    · simp only [e, ite_false] at hc0 ⊢; simpa [Store.set_def] using a11 c hc0
  · rw [e_ph] at hw
    by_cases ew : w.val + 1 = τ
    · have : w = w0 := Fin.ext (by omega)
      subst this
      right; refine ⟨by rw [e_ph]; exact hw04, by rw [ew]; simp [Store.set_def], by rw [ew]; simpa [Store.set_def] using hmark,
        by rw [ew]; simpa [Store.set_def] using hsqi⟩
    · rcases a12 w hw with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
      · left; refine ⟨by rw [hs _ ew]; exact b1, ?_⟩
        rcases b2 with b2 | ⟨c, hc⟩
        · exact Or.inl b2
        · have hck : c ≠ k := fun e => by subst e; rw [hoff] at hc; exact ew hc.symm
          exact Or.inr ⟨c, by rw [e_off]; simp only [hck, ite_false]; exact hc⟩
      · right; exact ⟨by rw [e_ph]; exact b1, by rw [hs _ ew]; exact b2, by simpa [Store.set_def] using b3,
          by simpa [Store.set_def] using b4⟩
  · have hcm' : (∃ q, τ' ∈ L q) ∨ (∃ c, (view (s.cpu c)).trn = τ') ∨
        ∃ w : Fin n, w.val + 1 = τ' ∧ (view (s.cpu w)).ph = 1 := by
      rcases hcm with h1 | ⟨c, hc⟩ | ⟨w, e1, e2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨c, by rw [← e_trn c]; exact hc⟩)
      · exact Or.inr (Or.inr ⟨w, e1, by rw [← e_ph w]; exact e2⟩)
    have hne : τ' ≠ τ := by
      intro e; subst e
      rcases hcm' with ⟨q, hq⟩ | ⟨c, hc⟩ | ⟨w, e1, e2⟩
      · exact hnot q hq
      · have h0' : (view (s.cpu c)).trn ≠ 0 := by rw [hc]; exact h0
        have e3 := view_trn_off _ h0'
        rw [hc] at e3
        have hck : c = k := CM.off_unique ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ hoffk
          (by rw [e3, hoff])
        subst hck; rw [htrn] at hc; exact h0 hc.symm
      · have : w = w0 := Fin.ext (by omega)
        subst this; rw [hw04] at e2; exact absurd e2 (by decide)
    obtain ⟨c, hc⟩ := a13 τ' h0 hcm' (by simpa [Store.set_def] using hmk)
    have hck : c ≠ k := fun e => by
      subst e; rcases hkk with e | e <;> rw [e] at hc
      · exact h0 hc.symm
      · exact hne hc.symm
    exact ⟨c, by rw [e_kk]; simp only [hck, ite_false]; exact hc⟩

/-- The thread a CPU holds off its list is asleep, so not its own. -/
theorem off_facts {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) (hk : (view (s.cpu k)).off ≠ 0) (hph : (view (s.cpu k)).ph ≠ 4) :
    (view (s.cpu k)).off ≠ (s.cpu k).id + 1 ∧ s.g "state" (view (s.cpu k)).off = BLOCKED := by
  obtain ⟨w, e1, e2, e3⟩ := hc.th.pendSt k hk
  refine ⟨fun e => ?_, e3⟩
  have : w = k := Fin.ext (by rw [h.ids] at e; omega)
  subst this; exact hph e2

/-! ## A thread's mark -/

theorem view_off_of {c : Cpu} (h : pending c ∨ transit c) : (view c).off = c.l "ut" := by
  unfold view; simp [h]
theorem view_off_not {c : Cpu} (h : ¬ (pending c ∨ transit c)) : (view c).off = 0 := by
  unfold view; simp [h]

/-- Every clause on a mark says it is set: a nonzero store keeps them. -/
theorem GlobOK.set_mark_nz {g : Store} {c : Cpu} (h : GlobOK g c) (τ v : Nat) (hv : v ≠ 0) :
    GlobOK (g.set "mark" τ v) c := by
  have hm : ∀ j, g "mark" j ≠ 0 → (g.set "mark" τ v) "mark" j ≠ 0 := fun j hj => by
    simp only [Store.set_def, true_and]; split <;> assumption
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ := h
  exact ⟨by simpa [Store.set_def] using a1, by simpa [Store.set_def] using a2, by simpa [Store.set_def] using a3,
    by simpa [Store.set_def] using a4, by simpa [Store.set_def] using a5, by simpa [Store.set_def] using a6,
    fun hp => hm _ (a7 hp), by simpa [Store.set_def] using a8, fun hp => hm _ (a9 hp), fun hp => hm _ (a10 hp),
    by simpa [Store.set_def] using a11, by simpa [Store.set_def] using a12, by simpa [Store.set_def] using a13,
    by simpa [Store.set_def] using a14, by simpa [Store.set_def] using a15, by simpa [Store.set_def] using a16,
    by simpa [Store.set_def] using a17,
    by simpa [Store.set_def] using a18⟩

theorem hold_mark {g : Store} {L : Nat → List Nat} {c : Cpu} (hk : HoldOK g L c) (τ v : Nat) :
    HoldOK (g.set "mark" τ v) L c :=
  hk.frame (fun w' j hr => by
    unfold readsH at hr
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> subst e <;> exact set_ne (by decide) j)

/-- A nonzero store to the mark of a thread that is committed only if a
kick is in flight for it. -/
theorem CM.set_mark_nz {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) (τ v : Nat)
    (hv : v ≠ 0)
    (hk : ((∃ q, τ ∈ L q) ∨ (∃ c, (V c).trn = τ) ∨ ∃ w : Fin n, w.val + 1 = τ ∧ (V w).ph = 1) → ∃ c, (V c).kk = τ) :
    CM (g.set "mark" τ v) L V := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  refine ⟨by simpa [Store.set_def] using a1, a2, by simpa [Store.set_def] using a3, a4,
    by simpa [Store.set_def] using a5, by simpa [Store.set_def] using a6, by simpa [Store.set_def] using a7,
    by simpa [Store.set_def] using a8, by simpa [Store.set_def] using a9, a10,
    by simpa [Store.set_def] using a11, fun w hw => ?_, fun τ' h0 hcm hmk => ?_⟩
  · rcases a12 w hw with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
    · exact Or.inl ⟨by simpa [Store.set_def] using b1, b2⟩
    · refine Or.inr ⟨b1, by simpa [Store.set_def] using b2, ?_, by simpa [Store.set_def] using b4⟩
      simp only [Store.set_def, true_and]; split <;> assumption
  · by_cases e : τ' = τ
    · subst e; exact hk hcm
    · exact a13 τ' h0 hcm (by simpa [Store.set_def, e] using hmk)

/-- Who reads a mark but its own CPU: a dequeuer or a kick of a thread on
a list or held off it, whose CPU is in its sleep. -/
theorem mark_reader {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (hh : ∀ c, HoldOK s.g L (s.cpu c)) (c : Fin n) {j : Nat} (hr : readsG (s.cpu c) "mark" j)
    (hj : j ≠ (s.cpu c).id + 1) : ∃ w : Fin n, w.val + 1 = j ∧ 2 ≤ (view (s.cpu w)).ph := by
  have hl := h.loc c
  unfold readsG at hr
  rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, hr⟩ | ⟨e | e, _⟩
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  rotate_left
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  rcases hr with ⟨e, _⟩ | ⟨e, hp⟩ | ⟨e, hp⟩
  · exact absurd e hj
  · -- a dequeuer's thread, held off its list
    have hoff : (view (s.cpu c)).off = j := by
      have := hl.uD1b; have := hl.uD2b; have := hl.uD3b; have := hl.dD1b; have := hl.dD2b
      have := hl.dD3b
      rw [view_off_of (by unfold pending transit; omega)]; omega
    have hne : (view (s.cpu c)).off ≠ 0 := by
      have := hl.ncNZ (by omega); have := hl.dD1b; have := hl.dD2b; have := hl.dD3b; omega
    obtain ⟨w, e1, e2, _⟩ := hc.th.pendSt c hne
    exact ⟨w, by omega, by omega⟩
  · by_cases hon : (335 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 342) ∨ (s.cpu c).pc = 344
    · have hm : j ∈ L ((s.cpu c).l (if (s.cpu c).pc ≤ 338 then "i" else "uq")) := by
        split
        · rw [e]; exact (hh c).kOn (by omega)
        · have := hl.uKb (by omega)
          rw [e, ← this]; exact (hh c).unlA (by unfold unlPre unlAt; omega)
      obtain ⟨w, e1, e2, _⟩ := hc.th.member _ _ hm
      exact ⟨w, e1, e2⟩
    · have hoff : (view (s.cpu c)).off = j := by
        have := hl.uKb (by omega)
        rw [view_off_of (by unfold pending transit; omega)]; omega
      have hne : (view (s.cpu c)).off ≠ 0 := by have := hl.kT (by omega); omega
      obtain ⟨w, e1, e2, _⟩ := hc.th.pendSt c hne
      exact ⟨w, by omega, by omega⟩

/-- A cleared mark: of a thread whose CPU is not asleep. -/
theorem CM.set_mark_zero {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) (τ : Nat)
    (hw : ∀ w : Fin n, ((V w).ph = 3 ∨ (V w).ph = 4) → w.val + 1 ≠ τ) :
    CM (g.set "mark" τ 0) L V := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  refine ⟨by simpa [Store.set_def] using a1, a2, by simpa [Store.set_def] using a3, a4,
    by simpa [Store.set_def] using a5, by simpa [Store.set_def] using a6, by simpa [Store.set_def] using a7,
    by simpa [Store.set_def] using a8, by simpa [Store.set_def] using a9, a10,
    by simpa [Store.set_def] using a11, fun w hw' => ?_, fun τ' h0 hcm hmk => ?_⟩
  · have hne := hw w hw'
    simpa [Store.set_def, hne] using a12 w hw'
  · by_cases e : τ' = τ
    · subst e; simp [Store.set_def] at hmk
    · exact a13 τ' h0 hcm (by simpa [Store.set_def, e] using hmk)

/-- A view that adds a kick in flight for a thread, where there was none
from this CPU. -/
theorem CM.kk_up {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n} {v' : View}
    (hkk : (V k).kk = 0)
    (e_ph : v'.ph = (V k).ph) (e_phQ : v'.phQ = (V k).phQ) (e_off : v'.off = (V k).off) (e_trn : v'.trn = (V k).trn)
    (e_lag : v'.lag = (V k).lag) (e_lagJ : v'.lagJ = (V k).lagJ) (e_wv : v'.wv = (V k).wv) (e_wq : v'.wq = (V k).wq) :
    CM g L (upd V k v') := by
  have f := fun (f : View → Nat) (hf : f v' = f (V k)) => fld_upd (V := V) (k := k) f hf
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  have g_ph := f View.ph e_ph; have g_phQ := f View.phQ e_phQ; have g_off := f View.off e_off
  have g_trn := f View.trn e_trn; have g_lag := f View.lag e_lag; have g_lagJ := f View.lagJ e_lagJ
  have g_wv := f View.wv e_wv; have g_wq := f View.wq e_wq
  refine ⟨by simpa only [g_ph, g_phQ] using a1, by simpa only [g_off] using a2, by simpa only [g_off, g_ph] using a3,
    by simpa only [g_off] using a4, by simpa only [g_lag, g_lagJ] using a5, by simpa only [g_wv, g_wq] using a6, a7,
    by simpa only [g_trn] using a8, by simpa only [g_lag] using a9, by simpa only [g_lag, g_lagJ] using a10,
    by simpa only [g_off, g_wq] using a11, by simpa only [g_ph, g_off] using a12, fun τ h0 hcm hmk => ?_⟩
  have hcm' : (∃ q, τ ∈ L q) ∨ (∃ c, (V c).trn = τ) ∨ ∃ w : Fin n, w.val + 1 = τ ∧ (V w).ph = 1 := by
    simpa only [g_trn, g_ph] using hcm
  obtain ⟨c, hc⟩ := a13 τ h0 hcm' hmk
  have hck : c ≠ k := fun e => by subst e; rw [hkk] at hc; exact h0 hc.symm
  exact ⟨c, by rw [upd_ne _ _ hck]; exact hc⟩

/-- The waiter clears its mark before it can be kicked. -/
theorem Inv.step_markZ {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hτ : τ = (s.cpu k).id + 1) (hph : (view (s.cpu k)).ph = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "mark" τ 0) c')
    (hhold : HoldOK s.g L c') (hv : view c' = view (s.cpu k)) :
    Inv { s with g := s.g.set "mark" τ 0, cpu := upd s.cpu k c' } := by
  have hk : τ = k.val + 1 := by rw [hτ, h.ids]
  have hother : ∀ c, c ≠ k → GlobOK (s.g.set "mark" τ 0) (s.cpu c) := fun c hck =>
    (h.glob c).frame (fun w' j hr => by
      by_cases ew : w' = "mark" ∧ j = τ
      · obtain ⟨e1, e2⟩ := ew; subst e1 e2
        exfalso
        by_cases ej : j = (s.cpu c).id + 1
        · rw [h.ids] at ej; exact hck (Fin.ext (by omega))
        · obtain ⟨w, e1, e2⟩ := mark_reader h hc hh c hr ej
          have : w = k := Fin.ext (by omega)
          subst this; omega
      · simp only [Store.set_def]
        rw [ite_eq_right (fun e => ew ⟨e.1, e.2⟩)])
  refine h.step_gen k c' _ L hid hloc hglob hother ?_ (hold_mark hhold _ _) (fun c _ => hold_mark (hh c) _ _)
  rw [view_same hv]
  obtain ⟨hl, hm, ht⟩ := hc
  refine ⟨hl.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide))
      (fun _ => rfl) (fun _ => rfl), hm.set_mark_zero τ (fun w hw e => ?_),
    ht.congr (set_ne (by decide)) (set_ne (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)⟩
  have : w = k := Fin.ext (by omega)
  subst this; simp only [hph] at hw; omega

/-- The dequeuer's reason into the mark of the thread it holds. -/
theorem Inv.step_markNZ {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ v : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hoff : (view (s.cpu k)).off = τ) (hτ : τ ≠ 0) (hv0 : v ≠ 0) (htrn : (view (s.cpu k)).trn = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "mark" τ v) c')
    (hhold : HoldOK s.g L c') (hv : view c' = view (s.cpu k)) :
    Inv { s with g := s.g.set "mark" τ v, cpu := upd s.cpu k c' } := by
  refine h.step_gen k c' _ L hid hloc hglob (fun c _ => (h.glob c).set_mark_nz τ v hv0) ?_ (hold_mark hhold _ _)
    (fun c _ => hold_mark (hh c) _ _)
  rw [view_same hv]
  obtain ⟨hl, hm, ht⟩ := hc
  have hoffk : (view (s.cpu k)).off ≠ 0 := by rw [hoff]; exact hτ
  refine ⟨hl.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide))
      (fun _ => rfl) (fun _ => rfl), hm.set_mark_nz τ v hv0 (fun hcm => ?_),
    ht.congr (set_ne (by decide)) (set_ne (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)⟩
  exfalso
  rcases hcm with ⟨q, hq⟩ | ⟨c, hc⟩ | ⟨w, e1, e2⟩
  · exact hm.offNot k q hoffk (by rw [hoff]; exact hq)
  · have h0 : (view (s.cpu c)).trn ≠ 0 := by rw [hc]; exact hτ
    have e3 := view_trn_off _ h0
    have hck : c = k := hm.off_unique hoffk (by rw [e3, hc, hoff])
    subst hck; rw [htrn] at hc; exact hτ hc.symm
  · obtain ⟨w0, e4, e5, _⟩ := hm.pendSt k hoffk
    have : w = w0 := Fin.ext (by rw [hoff] at e4; omega)
    subst this; rw [e5] at e2; exact absurd e2 (by decide)

/-- The kick's compare-and-swap of the mark, 0 to its reason: from here
it is in flight. -/
theorem Inv.step_kcas {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ v : Nat) (g' : Store)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hg : g' = s.g.set "mark" τ v ∨ g' = s.g) (hv0 : v ≠ 0) (hkk : (view (s.cpu k)).kk = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK g' c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with kk := τ }) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨hl, hm, ht⟩ := hc
  have f := fun (f : View → Nat) (hf : f { view (s.cpu k) with kk := τ } = f (view (s.cpu k))) =>
    fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := view c') f (by rw [hv]; exact hf)
  have hm' : CM s.g L (upd (fun c => view (s.cpu c)) k (view c')) :=
    hm.kk_up hkk (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
  have hl' := hl.congr (g' := s.g) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (f View.tl rfl)
    (f View.pv rfl)
  have ht' := ht.congr (g' := s.g) (fun _ => rfl) (fun _ => rfl) (f View.h1q rfl) (f View.h1t rfl) (f View.h2q rfl)
    (f View.h2t rfl)
  rcases hg with rfl | rfl
  rotate_left
  · exact h.step_gen k c' _ L hid hloc hglob (fun c _ => h.glob c) ⟨hl', hm', ht'⟩ hhold (fun c _ => hh c)
  · refine h.step_gen k c' _ L hid hloc hglob (fun c _ => (h.glob c).set_mark_nz τ v hv0) ⟨?_, ?_, ?_⟩
      (hold_mark hhold _ _) (fun c _ => hold_mark (hh c) _ _)
    · exact hl'.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide))
        (fun _ => rfl) (fun _ => rfl)
    · exact hm'.set_mark_nz τ v hv0 (fun _ => ⟨k, by rw [upd_eq, hv]⟩)
    · exact ht'.congr (set_ne (by decide)) (set_ne (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl)

/-! ## The tickets -/

theorem GlobOK.next_up {g : Store} {c : Cpu} (h : GlobOK g c) (q : Nat) :
    GlobOK (g.set "lk_next" q (g "lk_next" q + 1)) c := by
  have hn : ∀ j, g "lk_next" j ≤ (g.set "lk_next" q (g "lk_next" q + 1)) "lk_next" j := fun j => by
    simp only [Store.set_def, true_and]; split <;> (try subst_vars) <;> omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ := h
  refine ⟨by simpa [Store.set_def] using a1, by simpa [Store.set_def] using a2, by simpa [Store.set_def] using a3,
    by simpa [Store.set_def] using a4, by simpa [Store.set_def] using a5, by simpa [Store.set_def] using a6,
    by simpa [Store.set_def] using a7, by simpa [Store.set_def] using a8, by simpa [Store.set_def] using a9,
    by simpa [Store.set_def] using a10, fun hp => ?_, by simpa [Store.set_def] using a12,
    by simpa [Store.set_def] using a13, fun hp => ?_, by simpa [Store.set_def] using a15,
    by simpa [Store.set_def] using a16, by simpa [Store.set_def] using a17,
    by simpa [Store.set_def] using a18⟩
  · have := a11 hp; have := hn (lk1 c); simp only [set_ne (show "lk_owner" ≠ "lk_next" by decide)]; omega
  · have := a14 hp; have := hn (c.l "hi"); simp only [set_ne (show "lk_owner" ≠ "lk_next" by decide)]; omega

theorem GlobOK.owner_up {g : Store} {c : Cpu} (h : GlobOK g c) (q : Nat)
    (hne1 : held1 c → lk1 c = q → c.l "tk" ≠ g "lk_owner" q)
    (hne2 : held2 c → c.l "hi" = q → c.l "tk2" ≠ g "lk_owner" q) :
    GlobOK (g.set "lk_owner" q (g "lk_owner" q + 1)) c := by
  have ho : ∀ j, (g.set "lk_owner" q (g "lk_owner" q + 1)) "lk_owner" j =
      if j = q then g "lk_owner" q + 1 else g "lk_owner" j := fun j => by
    simp only [Store.set_def, true_and]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ := h
  refine ⟨by simpa [Store.set_def] using a1, by simpa [Store.set_def] using a2, by simpa [Store.set_def] using a3,
    by simpa [Store.set_def] using a4, by simpa [Store.set_def] using a5, by simpa [Store.set_def] using a6,
    by simpa [Store.set_def] using a7, by simpa [Store.set_def] using a8, by simpa [Store.set_def] using a9,
    by simpa [Store.set_def] using a10, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_,
    fun hp => ?_, by simpa [Store.set_def] using a17,
    by simpa [Store.set_def] using a18⟩
  · have := a11 hp
    simp only [ho, set_ne (show "lk_next" ≠ "lk_owner" by decide)]
    split
    · subst_vars; have := hne1 hp rfl; omega
    · exact this
  · have hh := own1_held (Or.inl hp)
    have := a12 hp
    simp only [ho]; split
    · subst_vars; exact absurd this (hne1 hh rfl)
    · exact this
  · have hh : held1 c := by unfold fresh1 at hp; unfold held1; omega
    have := a13 hp
    simp only [ho]; split <;> (try subst_vars) <;> omega
  · have := a14 hp
    simp only [ho, set_ne (show "lk_next" ≠ "lk_owner" by decide)]
    split
    · subst_vars; have := hne2 hp rfl; omega
    · exact this
  · have hh : held2 c := by unfold crit2 at hp; unfold held2; omega
    have := a15 hp
    simp only [ho]; split
    · subst_vars; exact absurd this (hne2 hh rfl)
    · exact this
  · have := a16 hp
    simp only [ho]; split <;> (try subst_vars) <;> omega

theorem hold_lk {g : Store} {L : Nat → List Nat} {c : Cpu} (hk : HoldOK g L c) (w : String) (q v : Nat)
    (hw : w = "lk_next" ∨ w = "lk_owner") : HoldOK (g.set w q v) L c :=
  hk.frame (fun w' j hr => by
    unfold readsH at hr
    rcases hw with rfl | rfl <;> rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> subst e <;> exact set_ne (by decide) j)

/-- The non-ticket clause groups over a step that changes only the lock
words and the ticket fields of `k`'s view. -/
theorem cross_tix {g g' : Store} {L : Nat → List Nat} {V : Fin n → View} {k : Fin n} {v' : View}
    (hl : CL g L V) (hm : CM g L V)
    (hg : ∀ w i, w ≠ "lk_owner" → w ≠ "lk_next" → g' w i = g w i)
    (e_tl : v'.tl = (V k).tl) (e_pv : v'.pv = (V k).pv) (e_ph : v'.ph = (V k).ph) (e_phQ : v'.phQ = (V k).phQ)
    (e_off : v'.off = (V k).off) (e_trn : v'.trn = (V k).trn) (e_lag : v'.lag = (V k).lag)
    (e_lagJ : v'.lagJ = (V k).lagJ) (e_wv : v'.wv = (V k).wv) (e_wq : v'.wq = (V k).wq) (e_kk : v'.kk = (V k).kk) :
    CL g' L (upd V k v') ∧ CM g' L (upd V k v') := by
  have f := fun (f : View → Nat) (hf : f v' = f (V k)) => fld_upd (V := V) (k := k) f hf
  exact ⟨hl.congr (hg _ · (by decide) (by decide)) (hg _ · (by decide) (by decide)) (hg _ · (by decide) (by decide))
      (hg _ · (by decide) (by decide)) (f View.tl e_tl) (f View.pv e_pv),
    hm.congr (hg _ · (by decide) (by decide)) (hg _ · (by decide) (by decide)) (hg _ · (by decide) (by decide))
      (f View.ph e_ph) (f View.phQ e_phQ) (f View.off e_off) (f View.trn e_trn) (f View.lag e_lag)
      (f View.lagJ e_lagJ) (f View.wv e_wv) (f View.wq e_wq) (f View.kk e_kk)⟩

/-- Slot 1's ticket taken: the next one, which no CPU holds. -/
theorem Inv.step_take1 {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (q : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hq : q ≠ 0) (h1 : (view (s.cpu k)).h1q = 0) (h2 : (view (s.cpu k)).h2q = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "lk_next" q (s.g "lk_next" q + 1)) c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with h1q := q, h1t := s.g "lk_next" q }) :
    Inv { s with g := s.g.set "lk_next" q (s.g "lk_next" q + 1), cpu := upd s.cpu k c' } := by
  obtain ⟨hl, hm, ht⟩ := hc
  refine h.step_gen k c' _ L hid hloc hglob (fun c _ => (h.glob c).next_up q) ?_ (hold_lk hhold _ _ _ (Or.inl rfl))
    (fun c _ => hold_lk (hh c) _ _ _ (Or.inl rfl))
  obtain ⟨cl, cm⟩ := cross_tix (g' := s.g.set "lk_next" q (s.g "lk_next" q + 1)) (k := k) (v' := view c') hl hm
    (fun w i _ h2 => set_ne h2 i) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
    (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
  refine ⟨cl, cm, ?_⟩
  -- every other slot ticket of lock q is below the next one
  have below1 : ∀ c, (view (s.cpu c)).h1q = q → (view (s.cpu c)).h1t < s.g "lk_next" q := fun c e => by
    simp only [view] at e ⊢
    split at e
    · simp only [*, ite_true]; have := ((h.glob c).tk1 ‹_›).2; rw [e] at this; exact this
    · exact absurd e.symm hq
  have below2 : ∀ c, (view (s.cpu c)).h2q = q → (view (s.cpu c)).h2t < s.g "lk_next" q := fun c e => by
    simp only [view] at e ⊢
    split at e
    · simp only [*, ite_true]; have := ((h.glob c).tk2 ‹_›).2; rw [e] at this; exact this
    · exact absurd e.symm hq
  have vk : ∀ c, (upd (fun c => view (s.cpu c)) k (view c') c) =
      if c = k then { view (s.cpu k) with h1q := q, h1t := s.g "lk_next" q } else view (s.cpu c) := by
    intro c; by_cases e : c = k
    · subst e; simp [hv]
    · simp [e]
  obtain ⟨a1, a2, a3, a4⟩ := ht
  refine ⟨fun j => ?_, fun c c₂ hcc hq0 he => ?_, fun c c₂ hq0 he => ?_, fun c c₂ hcc hq0 he => ?_⟩
  · have := a1 j
    simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and]; split <;> (try subst_vars) <;> omega
  · rw [vk, vk] at *
    by_cases e1 : c = k <;> by_cases e2 : c₂ = k
    · exact absurd (e1.trans e2.symm) hcc
    · simp only [e1, e2, ite_true, ite_false] at hq0 he ⊢
      have := below1 c₂ he.symm; omega
    · simp only [e1, e2, ite_true, ite_false] at hq0 he ⊢
      have := below1 c he; omega
    · simp only [e1, e2, ite_false] at hq0 he ⊢; exact a2 c c₂ hcc hq0 he
  · rw [vk, vk] at *
    by_cases e1 : c = k <;> by_cases e2 : c₂ = k
    · subst e1; subst e2; simp only [ite_true] at hq0 he; rw [h2] at he; exact absurd he hq0
    · simp only [e1, e2, ite_true, ite_false] at hq0 he ⊢
      have := below2 c₂ he.symm; omega
    · subst e2; simp only [e1, ite_true, ite_false] at hq0 he ⊢; rw [h2] at he; exact absurd he hq0
    · simp only [e1, e2, ite_false] at hq0 he ⊢; exact a3 c c₂ hq0 he
  · rw [vk, vk] at *
    by_cases e1 : c = k <;> by_cases e2 : c₂ = k
    · exact absurd (e1.trans e2.symm) hcc
    · subst e1; simp only [e2, ite_true, ite_false] at hq0 he ⊢; rw [h2] at hq0; exact absurd rfl hq0
    · subst e2; simp only [e1, ite_true, ite_false] at hq0 he ⊢; rw [h2] at he; exact absurd he hq0
    · simp only [e1, e2, ite_false] at hq0 he ⊢; exact a4 c c₂ hcc hq0 he

/-- Slot 2's ticket taken (requeue's higher lock). -/
theorem Inv.step_take2 {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (q : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hq : q ≠ 0) (h1 : (view (s.cpu k)).h1q ≠ q) (h2 : (view (s.cpu k)).h2q = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "lk_next" q (s.g "lk_next" q + 1)) c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with h2q := q, h2t := s.g "lk_next" q }) :
    Inv { s with g := s.g.set "lk_next" q (s.g "lk_next" q + 1), cpu := upd s.cpu k c' } := by
  obtain ⟨hl, hm, ht⟩ := hc
  refine h.step_gen k c' _ L hid hloc hglob (fun c _ => (h.glob c).next_up q) ?_ (hold_lk hhold _ _ _ (Or.inl rfl))
    (fun c _ => hold_lk (hh c) _ _ _ (Or.inl rfl))
  obtain ⟨cl, cm⟩ := cross_tix (g' := s.g.set "lk_next" q (s.g "lk_next" q + 1)) (k := k) (v' := view c') hl hm
    (fun w i _ h2 => set_ne h2 i) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
    (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
  refine ⟨cl, cm, ?_⟩
  have below1 : ∀ c, (view (s.cpu c)).h1q = q → (view (s.cpu c)).h1t < s.g "lk_next" q := fun c e => by
    simp only [view] at e ⊢
    split at e
    · simp only [*, ite_true]; have := ((h.glob c).tk1 ‹_›).2; rw [e] at this; exact this
    · exact absurd e.symm hq
  have below2 : ∀ c, (view (s.cpu c)).h2q = q → (view (s.cpu c)).h2t < s.g "lk_next" q := fun c e => by
    simp only [view] at e ⊢
    split at e
    · simp only [*, ite_true]; have := ((h.glob c).tk2 ‹_›).2; rw [e] at this; exact this
    · exact absurd e.symm hq
  have vk : ∀ c, (upd (fun c => view (s.cpu c)) k (view c') c) =
      if c = k then { view (s.cpu k) with h2q := q, h2t := s.g "lk_next" q } else view (s.cpu c) := by
    intro c; by_cases e : c = k
    · subst e; simp [hv]
    · simp [e]
  obtain ⟨a1, a2, a3, a4⟩ := ht
  refine ⟨fun j => ?_, fun c c₂ hcc hq0 he => ?_, fun c c₂ hq0 he => ?_, fun c c₂ hcc hq0 he => ?_⟩
  · have := a1 j
    simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and]; split <;> (try subst_vars) <;> omega
  · rw [vk, vk] at *
    by_cases e1 : c = k <;> by_cases e2 : c₂ = k
    · exact absurd (e1.trans e2.symm) hcc
    · simp only [e1, e2, ite_true, ite_false] at hq0 he ⊢; exact a2 k c₂ (by rw [← e1]; exact hcc) hq0 he
    · simp only [e1, e2, ite_true, ite_false] at hq0 he ⊢; exact a2 c k (by rw [← e2]; exact hcc) hq0 he
    · simp only [e1, e2, ite_false] at hq0 he ⊢; exact a2 c c₂ hcc hq0 he
  · rw [vk, vk] at *
    by_cases e1 : c = k <;> by_cases e2 : c₂ = k
    · subst e1; subst e2; simp only [ite_true] at hq0 he; exact absurd he h1
    · simp only [e1, e2, ite_true, ite_false] at hq0 he ⊢
      exact a3 k c₂ hq0 he
    · subst e2; simp only [e1, ite_true, ite_false] at hq0 he ⊢
      have := below1 c he; omega
    · simp only [e1, e2, ite_false] at hq0 he ⊢; exact a3 c c₂ hq0 he
  · rw [vk, vk] at *
    by_cases e1 : c = k <;> by_cases e2 : c₂ = k
    · exact absurd (e1.trans e2.symm) hcc
    · subst e1; simp only [e2, ite_true, ite_false] at hq0 he ⊢
      have := below2 c₂ he.symm; omega
    · subst e2; simp only [e1, ite_true, ite_false] at hq0 he ⊢
      have := below2 c he; omega
    · simp only [e1, e2, ite_false] at hq0 he ⊢; exact a4 c c₂ hcc hq0 he

/-- The release clause group for slot 1: `k` in its section of lock `q`. -/
theorem ct_rel1 {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) (c' : Cpu) (hcr : crit1 (s.cpu k))
    (hv1 : (view c').h1q = 0) (hv2 : (view c').h2q = (view (s.cpu k)).h2q) (hv3 : (view c').h2t = (view (s.cpu k)).h2t) :
    CT (s.g.set "lk_owner" (lk1 (s.cpu k)) (s.g "lk_owner" (lk1 (s.cpu k)) + 1))
      (upd (fun c => view (s.cpu c)) k (view c')) := by
  have hh1 := own1_held (Or.inl hcr)
  have hown := (h.glob k).cr1 hcr
  have htk := (h.glob k).tk1 hh1
  obtain ⟨a1, a2, a3, a4⟩ := hc.tx
  have vk : ∀ c, c ≠ k → upd (fun c => view (s.cpu c)) k (view c') c = view (s.cpu c) := fun c e => upd_ne _ _ e
  refine ⟨fun j => ?_, fun c c₂ hcc hq0 he => ?_, fun c c₂ hq0 he => ?_, fun c c₂ hcc hq0 he => ?_⟩
  · have := a1 j
    simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and]; split <;> (try subst_vars) <;> omega
  · by_cases e1 : c = k
    · subst e1; rw [upd_eq, hv1] at hq0; exact absurd rfl hq0
    · by_cases e2 : c₂ = k
      · subst e2; rw [upd_eq, hv1, vk c e1] at he; rw [vk c e1] at hq0; exact absurd he hq0
      · rw [vk c e1, vk c₂ e2] at *; exact a2 c c₂ hcc hq0 he
  · by_cases e1 : c = k
    · subst e1; rw [upd_eq, hv1] at hq0; exact absurd rfl hq0
    · by_cases e2 : c₂ = k
      · subst e2; rw [upd_eq, hv2, vk c e1] at he; rw [vk c e1] at hq0 ⊢; rw [upd_eq, hv3]; exact a3 c c₂ hq0 he
      · rw [vk c e1, vk c₂ e2] at *; exact a3 c c₂ hq0 he
  · by_cases e1 : c = k
    · subst e1
      rw [upd_eq] at hq0 he ⊢; rw [hv2] at hq0 he; rw [hv3]
      have e2 : c₂ ≠ c := fun e => hcc e.symm
      rw [vk c₂ e2] at he ⊢; exact a4 c c₂ hcc hq0 he
    · by_cases e2 : c₂ = k
      · subst e2
        rw [upd_eq, vk c e1] at he ⊢; rw [hv2] at he; rw [vk c e1] at hq0; rw [hv3]; exact a4 c c₂ hcc hq0 he
      · rw [vk c e1, vk c₂ e2] at *; exact a4 c c₂ hcc hq0 he

/-- The other CPUs' clauses over slot 1's release by `k`. -/
theorem glob_rel1 {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) (hcr : crit1 (s.cpu k)) :
    ∀ c, c ≠ k → GlobOK (s.g.set "lk_owner" (lk1 (s.cpu k)) (s.g "lk_owner" (lk1 (s.cpu k)) + 1)) (s.cpu c) := by
  intro c hck
  have hh1 := own1_held (Or.inl hcr)
  have hown := (h.glob k).cr1 hcr
  have hr := lk1_range (h.loc k) hh1
  refine (h.glob c).owner_up _ (fun hc1 e => ?_) (fun hc2 e => ?_)
  · have := hc.tx.dist11 k c (Ne.symm hck) (by simp only [view_h1q hh1]; omega)
      (by simp only [view_h1q hh1, view_h1q hc1]; omega)
    simp only [view_h1t hh1, view_h1t hc1] at this; omega
  · have := hc.tx.dist12 k c (by simp only [view_h1q hh1]; omega) (by simp only [view_h1q hh1, view_h2q hc2]; omega)
    simp only [view_h1t hh1, view_h2t hc2] at this; omega

/-- Slot 1's release. -/
theorem Inv.step_rel1 {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hcr : crit1 (s.cpu k))
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c')
    (hglob : GlobOK (s.g.set "lk_owner" (lk1 (s.cpu k)) (s.g "lk_owner" (lk1 (s.cpu k)) + 1)) c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with h1q := 0, h1t := 0 }) :
    Inv { s with g := s.g.set "lk_owner" (lk1 (s.cpu k)) (s.g "lk_owner" (lk1 (s.cpu k)) + 1),
                 cpu := upd s.cpu k c' } := by
  obtain ⟨hl, hm, ht⟩ := hc
  refine h.step_gen k c' _ L hid hloc hglob (glob_rel1 h ⟨hl, hm, ht⟩ k hcr) ?_ (hold_lk hhold _ _ _ (Or.inr rfl))
    (fun c _ => hold_lk (hh c) _ _ _ (Or.inr rfl))
  obtain ⟨cl, cm⟩ := cross_tix (k := k) (v' := view c') hl hm
    (fun w i h1 _ => set_ne h1 i) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
    (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
  exact ⟨cl, cm, ct_rel1 h ⟨hl, hm, ht⟩ k c' hcr (by rw [hv]) (by rw [hv]) (by rw [hv])⟩

theorem ct_rel2 {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) (c' : Cpu) (hcr : crit2 (s.cpu k))
    (hv1 : (view c').h2q = 0) (hv2 : (view c').h1q = (view (s.cpu k)).h1q) (hv3 : (view c').h1t = (view (s.cpu k)).h1t) :
    CT (s.g.set "lk_owner" ((s.cpu k).l "hi") (s.g "lk_owner" ((s.cpu k).l "hi") + 1))
      (upd (fun c => view (s.cpu c)) k (view c')) := by
  have hh2 : held2 (s.cpu k) := by unfold crit2 at hcr; unfold held2; omega
  have hown := (h.glob k).cr2 hcr
  have htk := (h.glob k).tk2 hh2
  obtain ⟨a1, a2, a3, a4⟩ := hc.tx
  have vk : ∀ c, c ≠ k → upd (fun c => view (s.cpu c)) k (view c') c = view (s.cpu c) := fun c e => upd_ne _ _ e
  refine ⟨fun j => ?_, fun c c₂ hcc hq0 he => ?_, fun c c₂ hq0 he => ?_, fun c c₂ hcc hq0 he => ?_⟩
  · have := a1 j
    simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and]; split <;> (try subst_vars) <;> omega
  · by_cases e1 : c = k
    · subst e1
      rw [upd_eq] at hq0 he ⊢; rw [hv2] at hq0 he; rw [hv3]
      have e2 : c₂ ≠ c := fun e => hcc e.symm
      rw [vk c₂ e2] at he ⊢; exact a2 c c₂ hcc hq0 he
    · by_cases e2 : c₂ = k
      · subst e2
        rw [upd_eq, vk c e1] at he ⊢; rw [hv2] at he; rw [vk c e1] at hq0; rw [hv3]; exact a2 c c₂ hcc hq0 he
      · rw [vk c e1, vk c₂ e2] at *; exact a2 c c₂ hcc hq0 he
  · by_cases e2 : c₂ = k
    · subst e2; rw [upd_eq, hv1] at he
      by_cases e1 : c = c₂
      · subst e1; simp only [upd_eq, hv2] at he hq0; exact absurd he hq0
      · rw [vk c e1] at he hq0; exact absurd he hq0
    · rw [vk c₂ e2] at he ⊢
      by_cases e1 : c = k
      · subst e1; rw [upd_eq] at hq0 he ⊢; rw [hv2] at hq0 he; rw [hv3]; exact a3 c c₂ hq0 he
      · rw [vk c e1] at hq0 he ⊢; exact a3 c c₂ hq0 he
  · by_cases e1 : c = k
    · subst e1; rw [upd_eq, hv1] at hq0; exact absurd rfl hq0
    · by_cases e2 : c₂ = k
      · subst e2; rw [upd_eq, hv1, vk c e1] at he; rw [vk c e1] at hq0; exact absurd he hq0
      · rw [vk c e1, vk c₂ e2] at *; exact a4 c c₂ hcc hq0 he

theorem glob_rel2 {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) (hcr : crit2 (s.cpu k)) :
    ∀ c, c ≠ k → GlobOK (s.g.set "lk_owner" ((s.cpu k).l "hi") (s.g "lk_owner" ((s.cpu k).l "hi") + 1)) (s.cpu c) := by
  intro c hck
  have hh2 : held2 (s.cpu k) := by unfold crit2 at hcr; unfold held2; omega
  have hown := (h.glob k).cr2 hcr
  have hr := hi_range (h.loc k) hh2
  refine (h.glob c).owner_up _ (fun hc1 e => ?_) (fun hc2 e => ?_)
  · have := hc.tx.dist12 c k (by simp only [view_h1q hc1]; have := lk1_range (h.loc c) hc1; omega)
      (by simp only [view_h1q hc1, view_h2q hh2]; omega)
    simp only [view_h1t hc1, view_h2t hh2] at this; omega
  · have := hc.tx.dist22 k c (Ne.symm hck) (by simp only [view_h2q hh2]; omega)
      (by simp only [view_h2q hh2, view_h2q hc2]; omega)
    simp only [view_h2t hh2, view_h2t hc2] at this; omega

/-- Slot 2's release. -/
theorem Inv.step_rel2 {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hcr : crit2 (s.cpu k))
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c')
    (hglob : GlobOK (s.g.set "lk_owner" ((s.cpu k).l "hi") (s.g "lk_owner" ((s.cpu k).l "hi") + 1)) c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with h2q := 0, h2t := 0 }) :
    Inv { s with g := s.g.set "lk_owner" ((s.cpu k).l "hi") (s.g "lk_owner" ((s.cpu k).l "hi") + 1),
                 cpu := upd s.cpu k c' } := by
  obtain ⟨hl, hm, ht⟩ := hc
  refine h.step_gen k c' _ L hid hloc hglob (glob_rel2 h ⟨hl, hm, ht⟩ k hcr) ?_ (hold_lk hhold _ _ _ (Or.inr rfl))
    (fun c _ => hold_lk (hh c) _ _ _ (Or.inr rfl))
  obtain ⟨cl, cm⟩ := cross_tix (k := k) (v' := view c') hl hm
    (fun w i h1 _ => set_ne h1 i) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
    (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
  exact ⟨cl, cm, ct_rel2 h ⟨hl, hm, ht⟩ k c' hcr (by rw [hv]) (by rw [hv]) (by rw [hv])⟩

/-- The waiter's phase 3 to 4: its lock served, it sleeps. -/
theorem CM.ph34 {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n} {v' : View}
    (h3 : (V k).ph = 3) (e_ph : v'.ph = 4)
    (e_off : v'.off = (V k).off) (e_trn : v'.trn = (V k).trn) (e_lag : v'.lag = (V k).lag)
    (e_lagJ : v'.lagJ = (V k).lagJ) (e_wv : v'.wv = (V k).wv) (e_wq : v'.wq = (V k).wq) (e_kk : v'.kk = (V k).kk) :
    CM g L (upd V k v') := by
  have f := fun (f : View → Nat) (hf : f v' = f (V k)) => fld_upd (V := V) (k := k) f hf
  have g_off := f View.off e_off; have g_trn := f View.trn e_trn; have g_lag := f View.lag e_lag
  have g_lagJ := f View.lagJ e_lagJ; have g_wv := f View.wv e_wv; have g_wq := f View.wq e_wq
  have g_kk := f View.kk e_kk
  have hph : ∀ c, (upd V k v' c).ph = if c = k then 4 else (V c).ph := by
    intro c; by_cases e : c = k
    · subst e; simp [e_ph]
    · simp [e]
  have hphQ : ∀ c, c ≠ k → (upd V k v' c).phQ = (V c).phQ := fun c e => by simp [e]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  refine ⟨fun q τ hm => ?_, by simpa only [g_off] using a2, fun c hc => ?_, by simpa only [g_off] using a4,
    by simpa only [g_lag, g_lagJ] using a5, by simpa only [g_wv, g_wq] using a6, a7, by simpa only [g_trn] using a8,
    by simpa only [g_lag] using a9, by simpa only [g_lag, g_lagJ] using a10, by simpa only [g_off, g_wq] using a11,
    fun w hw => ?_, fun τ h0 hcm hmk => ?_⟩
  · obtain ⟨w, e1, e2, e3, e4, e5⟩ := a1 q τ hm
    by_cases ew : w = k
    · subst ew
      exact ⟨w, e1, by rw [hph]; simp, by rw [hph]; simp, fun h' => by rw [hph] at h'; simp at h',
        fun _ => e5 (by omega)⟩
    · exact ⟨w, e1, by rw [hph, ite_eq_right ew]; exact e2, by rw [hph, ite_eq_right ew]; exact e3,
        fun h' => by rw [hphQ w ew]; exact e4 (by rw [hph, ite_eq_right ew] at h'; exact h'),
        fun h' => e5 (by rw [hph, ite_eq_right ew] at h'; exact h')⟩
  · rw [g_off] at hc ⊢
    obtain ⟨w, e1, e2, e3⟩ := a3 c hc
    have ew : w ≠ k := fun e => by subst e; omega
    exact ⟨w, e1, by rw [hph, ite_eq_right ew]; exact e2, e3⟩
  · by_cases ew : w = k
    · subst ew
      rcases a12 w (Or.inl h3) with ⟨b1, b2⟩ | ⟨b1, _⟩
      · exact Or.inl ⟨b1, by simpa only [g_off] using b2⟩
      · omega
    · rw [hph, ite_eq_right ew] at hw
      rcases a12 w hw with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
      · exact Or.inl ⟨b1, by simpa only [g_off] using b2⟩
      · exact Or.inr ⟨by rw [hph, ite_eq_right ew]; exact b1, b2, b3, b4⟩
  · have hcm' : (∃ q, τ ∈ L q) ∨ (∃ c, (V c).trn = τ) ∨ ∃ w : Fin n, w.val + 1 = τ ∧ (V w).ph = 1 := by
      rcases hcm with h1 | ⟨c, hc⟩ | ⟨w, e1, e2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨c, by rw [← g_trn c]; exact hc⟩)
      · refine Or.inr (Or.inr ⟨w, e1, ?_⟩)
        by_cases ew : w = k
        · subst ew; rw [hph] at e2; simp at e2
        · rw [hph, ite_eq_right ew] at e2; exact e2
    obtain ⟨c, hc⟩ := a13 τ h0 hcm' hmk
    exact ⟨c, by rw [g_kk]; exact hc⟩

/-- The waiter's lock served while it sleeps (the switch's finish). -/
theorem Inv.step_serve {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hcr : crit1 (s.cpu k)) (h3 : (view (s.cpu k)).ph = 3)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c')
    (hglob : GlobOK (s.g.set "lk_owner" (lk1 (s.cpu k)) (s.g "lk_owner" (lk1 (s.cpu k)) + 1)) c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with h1q := 0, h1t := 0, ph := 4, phQ := 0 }) :
    Inv { s with g := s.g.set "lk_owner" (lk1 (s.cpu k)) (s.g "lk_owner" (lk1 (s.cpu k)) + 1),
                 cpu := upd s.cpu k c' } := by
  obtain ⟨hl, hm, ht⟩ := hc
  refine h.step_gen k c' _ L hid hloc hglob (glob_rel1 h ⟨hl, hm, ht⟩ k hcr) ?_ (hold_lk hhold _ _ _ (Or.inr rfl))
    (fun c _ => hold_lk (hh c) _ _ _ (Or.inr rfl))
  have f := fun (f : View → Nat) (hf : f { view (s.cpu k) with h1q := 0, h1t := 0, ph := 4, phQ := 0 } = f (view (s.cpu k))) =>
    fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := view c') f (by rw [hv]; exact hf)
  have hg : ∀ w i, w ≠ "lk_owner" →
      (s.g.set "lk_owner" (lk1 (s.cpu k)) (s.g "lk_owner" (lk1 (s.cpu k)) + 1)) w i = s.g w i := fun w i hw => set_ne hw i
  refine ⟨hl.congr (hg _ · (by decide)) (hg _ · (by decide)) (hg _ · (by decide)) (hg _ · (by decide))
      (f View.tl rfl) (f View.pv rfl), ?_, ct_rel1 h ⟨hl, hm, ht⟩ k c' hcr (by rw [hv]) (by rw [hv]) (by rw [hv])⟩
  have hm' := hm.ph34 (k := k) (v' := view c') h3 (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
    (by rw [hv]) (by rw [hv]) (by rw [hv])
  exact hm'.congr (hg _ · (by decide)) (hg _ · (by decide)) (hg _ · (by decide)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem Inv.step_rel1' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (q : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hcr : crit1 (s.cpu k)) (hq : lk1 (s.cpu k) = q)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c')
    (hglob : GlobOK (s.g.set "lk_owner" q (s.g "lk_owner" q + 1)) c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with h1q := 0, h1t := 0 }) :
    Inv { s with g := s.g.set "lk_owner" q (s.g "lk_owner" q + 1), cpu := upd s.cpu k c' } := by
  subst hq; exact h.step_rel1 k c' hc hh hcr hid hloc hglob hhold hv

theorem Inv.step_serve' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (q : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hcr : crit1 (s.cpu k)) (h3 : (view (s.cpu k)).ph = 3) (hq : lk1 (s.cpu k) = q)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c')
    (hglob : GlobOK (s.g.set "lk_owner" q (s.g "lk_owner" q + 1)) c')
    (hhold : HoldOK s.g L c') (hv : view c' = { view (s.cpu k) with h1q := 0, h1t := 0, ph := 4, phQ := 0 }) :
    Inv { s with g := s.g.set "lk_owner" q (s.g "lk_owner" q + 1), cpu := upd s.cpu k c' } := by
  subst hq; exact h.step_serve k c' hc hh hcr h3 hid hloc hglob hhold hv

/-! ## Loads that read what the shared clauses say -/

/-- An asleep thread's state is BLOCKED or WAKING. -/
theorem st_asleep {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) (hph : (view (s.cpu k)).ph = 4) :
    s.g "state" ((s.cpu k).id + 1) = BLOCKED ∨ s.g "state" ((s.cpu k).id + 1) = WAKING := by
  rw [h.ids]
  rcases hc.th.asleep k (Or.inr hph) with ⟨e, _⟩ | ⟨_, e, _⟩
  · exact Or.inl e
  · exact Or.inr e

/-- A list's head is on it or 0. -/
theorem scan_head {s : Sys n} {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (q : Nat) (h1 : 1 ≤ q) (h2 : q ≤ NQ) : s.g "head" q = 0 ∨ s.g "head" q ∈ L q :=
  (hc.ls.chain q h1 h2).head_cases

/-- A node's successor on a list is on it or 0. -/
theorem chain_next {g : Store} {h : Nat} {L : List Nat} (hc : Chain (Nxt g) h L) {a : Nat} (ha : a ∈ L) :
    g "nxt" a = 0 ∨ g "nxt" a ∈ L := by
  induction hc with
  | nil => simp at ha
  | cons h0 hr hc' ih =>
    rcases List.mem_cons.1 ha with e | ha'
    · subst e; unfold Nxt at hr; rw [hr]; exact hc'.head_cases.imp id (List.mem_cons_of_mem _)
    · exact (ih ha').imp id (List.mem_cons_of_mem _)

/-- A CPU whose view accounts for a thread's lock index holds that lock. -/
theorem wv_owns {c : Cpu} (hl : LocOK c) (hv : (view c).wv ≠ 0) :
    ownsQ c (view c).wq := by
  have hwv : (view c).wv = if sqWin c then c.l "t" else if utWin c then c.l "ut" else 0 := rfl
  have hwq : (view c).wq = if sqWin c then c.l "i" else if utWin c then c.l "uq" else 0 := rfl
  have lk_lo : 163 ≤ c.pc ∧ c.pc ≤ 318 → lk1 c = c.l "lo" := fun h => by
    unfold lk1; simp only [h, and_self, ite_true]
  have lk_i : ¬ (163 ≤ c.pc ∧ c.pc ≤ 318) → lk1 c = c.l "i" := fun h => by
    unfold lk1; simp only [h, ite_false]
  by_cases hw : sqWin c
  · simp only [hw, ite_true] at hwq
    rw [hwq]; unfold sqWin at hw
    exact Or.inl ⟨Or.inl (by unfold crit1; omega), lk_i (by omega)⟩
  · by_cases hu : utWin c
    · simp only [hw, hu, ite_true, ite_false] at hwq
      rw [hwq]
      unfold utWin unlMid unlDone unlAt pending transit sqiLag at hu
      by_cases hr : 163 ≤ c.pc ∧ c.pc ≤ 318
      · have hua : c.l "uq" = c.l "i" := by
          by_cases r1 : 203 ≤ c.pc ∧ c.pc ≤ 218
          · exact hl.uD2a r1
          · by_cases r2 : 280 ≤ c.pc ∧ c.pc ≤ 303
            · exact hl.uMa r2
            · by_cases r3 : 261 ≤ c.pc ∧ c.pc ≤ 276
              · exact hl.uD3a r3
              · omega
        have := hl.rLoHi (by omega)
        rw [hua]
        by_cases e : c.l "i" = c.l "lo"
        · exact Or.inl ⟨Or.inl (by unfold crit1; omega), by rw [lk_lo hr, e]⟩
        · exact Or.inr ⟨Or.inl ⟨by omega, by omega⟩, by omega⟩
      · have hua : c.l "uq" = c.l "i" := by
          by_cases r1 : 126 ≤ c.pc ∧ c.pc ≤ 141
          · exact hl.uD1a r1
          · by_cases r2 : 338 ≤ c.pc ∧ c.pc ≤ 352
            · exact hl.uKa r2
            · omega
        rw [hua]
        exact Or.inl ⟨Or.inl (by unfold crit1; omega), lk_i hr⟩
    · simp only [hw, hu, ite_false] at hwv; exact absurd hwv hv

/-- A kick that finds its thread's index unchanged under that lock finds
the thread on that lock's list. -/
theorem kick_on {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) (hp : (s.cpu k).pc = 334) (he : (s.cpu k).l "i2" = (s.cpu k).l "i") :
    (s.cpu k).l "kt" ∈ L ((s.cpu k).l "i") := by
  have hl := h.loc k
  have hs := (h.glob k).kChk hp he
  have h0 : s.g "sqi" ((s.cpu k).l "kt") ≠ 0 := by rw [hs]; exact hl.kNZ (by omega)
  rcases hc.th.sqiOff _ h0 with hm | ⟨c, e1, e2⟩
  · rw [hs] at hm; exact hm
  · exfalso
    have hkt := hl.kT (by omega)
    have hcw : (view (s.cpu c)).wv ≠ 0 := by rw [e1]; omega
    have ho := wv_owns (h.loc c) hcw
    rw [e2, hs] at ho
    have hok : ownsQ (s.cpu k) ((s.cpu k).l "i") := by
      left; refine ⟨Or.inl (by unfold crit1; omega), ?_⟩
      unfold lk1; split
      · omega
      · rfl
    have := h.excl hc ho hok
    subst this
    have : (view (s.cpu c)).wv = 0 := by
      unfold view; simp only [sqWin, utWin, unlMid, unlDone, unlAt, pending, transit, sqiLag, hp]
      simp
    omega

/-! ## Local steps that change their CPU's view -/

/-- The clause groups other than the threads' over a local view change
that touches only thread fields. -/
theorem cross_lview {g : Store} {L : Nat → List Nat} {V : Fin n → View} {k : Fin n} {v' : View}
    (hc : Cross g L V) (hm : CM g L (upd V k v'))
    (e_tl : v'.tl = (V k).tl) (e_pv : v'.pv = (V k).pv) (e_h1q : v'.h1q = (V k).h1q) (e_h1t : v'.h1t = (V k).h1t)
    (e_h2q : v'.h2q = (V k).h2q) (e_h2t : v'.h2t = (V k).h2t) : Cross g L (upd V k v') := by
  have f := fun (f : View → Nat) (hf : f v' = f (V k)) => fld_upd (V := V) (k := k) f hf
  exact ⟨hc.ls.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (f View.tl e_tl) (f View.pv e_pv), hm,
    hc.tx.congr (fun _ => rfl) (fun _ => rfl) (f View.h1q e_h1q) (f View.h1t e_h1t) (f View.h2q e_h2q) (f View.h2t e_h2t)⟩

/-- A view change of thread fields only, the thread clauses re-proved by
`hm`. -/
theorem Inv.step_lview' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) {L : Nat → List Nat}
    (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK s.g c') (hhold : HoldOK s.g L c')
    (hm : CM s.g L (upd (fun c => view (s.cpu c)) k (view c')))
    (e_tl : (view c').tl = (view (s.cpu k)).tl) (e_pv : (view c').pv = (view (s.cpu k)).pv)
    (e_h1q : (view c').h1q = (view (s.cpu k)).h1q) (e_h1t : (view c').h1t = (view (s.cpu k)).h1t)
    (e_h2q : (view c').h2q = (view (s.cpu k)).h2q) (e_h2t : (view c').h2t = (view (s.cpu k)).h2t) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } :=
  h.step_lview k c' hh hid hloc hglob hhold (cross_lview hc hm e_tl e_pv e_h1q e_h1t e_h2q e_h2t)

/-- The thread fields other than `ph`, `phQ` and `kk` unchanged. -/
structure SameT (v' v : View) : Prop where
  off : v'.off = v.off
  trn : v'.trn = v.trn
  lag : v'.lag = v.lag
  lagJ : v'.lagJ = v.lagJ
  wv : v'.wv = v.wv
  wq : v'.wq = v.wq

/-- A view change of the phase and the kick only: the thread clauses
other than `member`, `pendSt`, `asleep` and `kickOK` carry over. -/
theorem CM.phase {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n} {v' : View}
    (hs : SameT v' (V k))
    (hmem : ∀ q τ, τ ∈ L q → ∃ w : Fin n, w.val + 1 = τ ∧ 2 ≤ (upd V k v' w).ph ∧ (upd V k v' w).ph ≤ 4 ∧
      ((upd V k v' w).ph ≤ 3 → (upd V k v' w).phQ = q) ∧ (3 ≤ (upd V k v' w).ph → g "state" τ = BLOCKED))
    (hpend : ∀ c, (V c).off ≠ 0 → ∃ w : Fin n, w.val + 1 = (V c).off ∧ (upd V k v' w).ph = 4 ∧
      g "state" (V c).off = BLOCKED)
    (hasl : ∀ w : Fin n, ((upd V k v' w).ph = 3 ∨ (upd V k v' w).ph = 4) →
      (g "state" (w.val + 1) = BLOCKED ∧ ((∃ q, w.val + 1 ∈ L q) ∨ ∃ c, (V c).off = w.val + 1)) ∨
      ((upd V k v' w).ph = 4 ∧ g "state" (w.val + 1) = WAKING ∧ g "mark" (w.val + 1) ≠ 0 ∧
        g "sqi" (w.val + 1) = 0))
    (hkick : ∀ τ, τ ≠ 0 →
      ((∃ q, τ ∈ L q) ∨ (∃ c, (V c).trn = τ) ∨ ∃ w : Fin n, w.val + 1 = τ ∧ (upd V k v' w).ph = 1) →
      g "mark" τ ≠ 0 → ∃ c, (upd V k v' c).kk = τ) :
    CM g L (upd V k v') := by
  have f := fun (f : View → Nat) (hf : f v' = f (V k)) => fld_upd (V := V) (k := k) f hf
  have g_off := f View.off hs.off; have g_trn := f View.trn hs.trn; have g_lag := f View.lag hs.lag
  have g_lagJ := f View.lagJ hs.lagJ; have g_wv := f View.wv hs.wv; have g_wq := f View.wq hs.wq
  obtain ⟨_, a2, _, a4, a5, a6, a7, a8, a9, a10, a11, _, _⟩ := h
  exact ⟨hmem, by simpa only [g_off] using a2, by simpa only [g_off] using hpend, by simpa only [g_off] using a4,
    by simpa only [g_lag, g_lagJ] using a5, by simpa only [g_wv, g_wq] using a6, a7, by simpa only [g_trn] using a8,
    by simpa only [g_lag] using a9, by simpa only [g_lag, g_lagJ] using a10, by simpa only [g_off, g_wq] using a11,
    by simpa only [g_off] using hasl, by simpa only [g_trn] using hkick⟩

theorem upd_ph {V : Fin n → View} {k : Fin n} {v' : View} (w : Fin n) :
    (upd V k v' w).ph = if w = k then v'.ph else (V w).ph := by
  by_cases e : w = k
  · subst e; simp
  · simp [e]

/-- The waiter, its mark seen clear, commits to its sleep: phase 0 to 1. -/
theorem CM.ph01 {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n} {v' : View}
    (hs : SameT v' (V k)) (h0 : (V k).ph = 0) (h1 : v'.ph = 1) (hkk : v'.kk = (V k).kk)
    (hmark : g "mark" (k.val + 1) = 0) : CM g L (upd V k v') := by
  have g_kk := fld_upd (V := V) (k := k) View.kk hkk
  refine h.phase hs (fun q τ hm => ?_) (fun c hc => ?_) (fun w hw => ?_) (fun τ h0' hcm hmk => ?_)
  · obtain ⟨w, e1, e2, e3, e4, e5⟩ := h.member q τ hm
    have ew : w ≠ k := fun e => by subst e; omega
    have hq : (upd V k v' w).phQ = (V w).phQ := by simp [ew]
    refine ⟨w, e1, ?_⟩
    simp only [upd_ph, ew, ite_false, hq]
    exact ⟨e2, e3, e4, e5⟩
  · obtain ⟨w, e1, e2, e3⟩ := h.pendSt c hc
    have ew : w ≠ k := fun e => by subst e; omega
    exact ⟨w, e1, by simp only [upd_ph, ew, ite_false]; exact e2, e3⟩
  · have ew : w ≠ k := fun e => by subst e; simp only [upd_ph, ite_true] at hw; omega
    simp only [upd_ph, ew, ite_false] at hw ⊢
    exact h.asleep w hw
  · have hcm' : (∃ q, τ ∈ L q) ∨ (∃ c, (V c).trn = τ) ∨ ∃ w : Fin n, w.val + 1 = τ ∧ (V w).ph = 1 := by
      rcases hcm with h2 | h2 | ⟨w, e1, e2⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · by_cases ew : w = k
        · subst ew; exfalso; rw [e1] at hmark; exact hmk hmark
        · simp only [upd_ph, ew, ite_false] at e2; exact Or.inr (Or.inr ⟨w, e1, e2⟩)
    obtain ⟨c, hc⟩ := h.kickOK τ h0' hcm' hmk
    exact ⟨c, by rw [g_kk]; exact hc⟩

/-- A signal stops the waiter before it sleeps: phase 1 to 0. -/
theorem CM.ph10 {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n} {v' : View}
    (hs : SameT v' (V k)) (h1 : (V k).ph = 1) (h0 : v'.ph = 0) (hkk : v'.kk = (V k).kk) :
    CM g L (upd V k v') := by
  have g_kk := fld_upd (V := V) (k := k) View.kk hkk
  refine h.phase hs (fun q τ hm => ?_) (fun c hc => ?_) (fun w hw => ?_) (fun τ h0' hcm hmk => ?_)
  · obtain ⟨w, e1, e2, e3, e4, e5⟩ := h.member q τ hm
    have ew : w ≠ k := fun e => by subst e; omega
    have hq : (upd V k v' w).phQ = (V w).phQ := by simp [ew]
    refine ⟨w, e1, ?_⟩
    simp only [upd_ph, ew, ite_false, hq]
    exact ⟨e2, e3, e4, e5⟩
  · obtain ⟨w, e1, e2, e3⟩ := h.pendSt c hc
    have ew : w ≠ k := fun e => by subst e; omega
    exact ⟨w, e1, by simp only [upd_ph, ew, ite_false]; exact e2, e3⟩
  · have ew : w ≠ k := fun e => by subst e; simp only [upd_ph, ite_true] at hw; omega
    simp only [upd_ph, ew, ite_false] at hw ⊢
    exact h.asleep w hw
  · have hcm' : (∃ q, τ ∈ L q) ∨ (∃ c, (V c).trn = τ) ∨ ∃ w : Fin n, w.val + 1 = τ ∧ (V w).ph = 1 := by
      rcases hcm with h2 | h2 | ⟨w, e1, e2⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · by_cases ew : w = k
        · subst ew; simp only [upd_ph, ite_true] at e2; omega
        · simp only [upd_ph, ew, ite_false] at e2; exact Or.inr (Or.inr ⟨w, e1, e2⟩)
    obtain ⟨c, hc⟩ := h.kickOK τ h0' hcm' hmk
    exact ⟨c, by rw [g_kk]; exact hc⟩

/-- The waiter sees its state WAKING and runs: phase 4 to 0. -/
theorem CM.wakeup {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n} {v' : View}
    (hs : SameT v' (V k)) (h4 : (V k).ph = 4) (h0 : v'.ph = 0) (hkk : v'.kk = (V k).kk)
    (hst : g "state" (k.val + 1) = WAKING) : CM g L (upd V k v') := by
  have g_kk := fld_upd (V := V) (k := k) View.kk hkk
  refine h.phase hs (fun q τ hm => ?_) (fun c hc => ?_) (fun w hw => ?_) (fun τ h0' hcm hmk => ?_)
  · obtain ⟨w, e1, e2, e3, e4, e5⟩ := h.member q τ hm
    have ew : w ≠ k := fun e => by
      subst e; have := e5 (by omega); rw [← e1, hst] at this; exact absurd this (by decide)
    have hq : (upd V k v' w).phQ = (V w).phQ := by simp [ew]
    refine ⟨w, e1, ?_⟩
    simp only [upd_ph, ew, ite_false, hq]
    exact ⟨e2, e3, e4, e5⟩
  · obtain ⟨w, e1, e2, e3⟩ := h.pendSt c hc
    have ew : w ≠ k := fun e => by subst e; rw [← e1, hst] at e3; exact absurd e3 (by decide)
    exact ⟨w, e1, by simp only [upd_ph, ew, ite_false]; exact e2, e3⟩
  · have ew : w ≠ k := fun e => by subst e; simp only [upd_ph, ite_true] at hw; omega
    simp only [upd_ph, ew, ite_false] at hw ⊢
    exact h.asleep w hw
  · have hcm' : (∃ q, τ ∈ L q) ∨ (∃ c, (V c).trn = τ) ∨ ∃ w : Fin n, w.val + 1 = τ ∧ (V w).ph = 1 := by
      rcases hcm with h2 | h2 | ⟨w, e1, e2⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · by_cases ew : w = k
        · subst ew; simp only [upd_ph, ite_true] at e2; omega
        · simp only [upd_ph, ew, ite_false] at e2; exact Or.inr (Or.inr ⟨w, e1, e2⟩)
    obtain ⟨c, hc⟩ := h.kickOK τ h0' hcm' hmk
    exact ⟨c, by rw [g_kk]; exact hc⟩

/-- A kick leaves without its thread, which is not committed with a mark. -/
theorem CM.kdrop {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n} {v' : View}
    (hs : SameT v' (V k)) (hph : v'.ph = (V k).ph) (hphQ : v'.phQ = (V k).phQ)
    (hno : ((∃ q, (V k).kk ∈ L q) ∨ (∃ c, (V c).trn = (V k).kk) ∨
        ∃ w : Fin n, w.val + 1 = (V k).kk ∧ (V w).ph = 1) → g "mark" (V k).kk = 0) :
    CM g L (upd V k v') := by
  have g_ph := fld_upd (V := V) (k := k) View.ph hph
  have g_phQ := fld_upd (V := V) (k := k) View.phQ hphQ
  refine h.phase hs (by simpa only [g_ph, g_phQ] using h.member) (by simpa only [g_ph] using h.pendSt)
    (by simpa only [g_ph] using h.asleep) (fun τ h0' hcm hmk => ?_)
  simp only [g_ph] at hcm
  obtain ⟨c, hc⟩ := h.kickOK τ h0' hcm hmk
  have hck : c ≠ k := fun e => by subst e; rw [← hc] at hcm hmk; exact hmk (hno hcm)
  exact ⟨c, by rw [upd_ne _ _ hck]; exact hc⟩

theorem view_ph1 {c : Cpu} (h : (view c).ph = 1) : ph1 c := by
  unfold view at h
  by_cases e : ph1 c
  · exact e
  · simp only [e, ite_false] at h; split at h <;> (try split at h) <;> (try split at h) <;> omega

/-- A committed thread names a lock. -/
theorem committed_sqi {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    {τ : Nat} (h0 : τ ≠ 0)
    (hcm : (∃ q, τ ∈ L q) ∨ (∃ c, (view (s.cpu c)).trn = τ) ∨ ∃ w : Fin n, w.val + 1 = τ ∧ (view (s.cpu w)).ph = 1) :
    s.g "sqi" τ ≠ 0 := by
  rcases hcm with ⟨q, hq⟩ | ⟨c, e⟩ | ⟨w, e1, e2⟩
  · rcases hc.th.sqiOn q τ hq with e | ⟨c, e1, _⟩
    · rw [e]; intro e0; subst e0; rw [hc.ls.empty 0 (Or.inl rfl)] at hq; simp at hq
    · rw [← e1]; exact hc.th.lagSqi c (by rw [e1]; exact h0)
  · rw [← e]; exact hc.th.trnSqi c (by rw [e]; exact h0)
  · have hp := view_ph1 e2
    have hl := h.loc w
    unfold ph1 at hp
    have hw := (h.glob w).wSqi (Or.inl (by unfold sqWin; omega))
    rw [hl.wT (by omega), h.ids] at hw
    rw [← e1, hw, hl.wI (by omega)]; omega

/-- A woken sleeper's mark is its reason and its lock index is cleared. -/
theorem wake_facts {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) (hph : (view (s.cpu k)).ph = 4) (hst : s.g "state" ((s.cpu k).id + 1) = WAKING) :
    s.g "mark" ((s.cpu k).id + 1) ≠ 0 ∧ s.g "sqi" ((s.cpu k).id + 1) = 0 := by
  rw [h.ids] at hst ⊢
  rcases hc.th.asleep k (Or.inr hph) with ⟨e, _⟩ | ⟨_, _, e3, e4⟩
  · rw [hst] at e; exact absurd e (by decide)
  · exact ⟨e3, e4⟩

/-! ## A thread's lock index -/

theorem view_ph4 {c : Cpu} (h : (view c).ph = 4) : 82 ≤ c.pc ∧ c.pc ≤ 86 := by
  have e : (view c).ph = if ph1 c then 1 else if c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 80) then 2
      else if c.pc = 81 then 3 else if 82 ≤ c.pc ∧ c.pc ≤ 86 then 4 else 0 := rfl
  rw [e] at h
  split at h
  · omega
  split at h
  · omega
  split at h
  · omega
  split at h
  · assumption
  omega

/-- Who reads a thread's lock index: its own CPU outside its sleep, a
lock holder whose lock it names, or the dequeuer holding it. -/
theorem sqi_reader {s : Sys n} (h : Inv s) (c : Fin n) {τ : Nat} (hr : readsG (s.cpu c) "sqi" τ) :
    (τ = (s.cpu c).id + 1 ∧ (view (s.cpu c)).ph ≠ 4) ∨
    (s.g "sqi" τ ≠ 0 ∧ ownsQ (s.cpu c) (s.g "sqi" τ)) ∨ (view (s.cpu c)).off = τ := by
  have hl := h.loc c; have hg := h.glob c
  have ph_ne : ¬ (82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 86) → (view (s.cpu c)).ph ≠ 4 := fun hn e =>
    hn (view_ph4 e)
  unfold readsG at hr
  rcases hr with ⟨e, _⟩ | ⟨_, hr⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e | e, _⟩
  · exact absurd e (by decide)
  rotate_left
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  rcases hr with ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp, hi⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩
  · left; unfold sqWin at hp
    exact ⟨by rw [e]; exact hl.wT (by omega), ph_ne (by omega)⟩
  · left; refine ⟨e, ph_ne ?_⟩; omega
  · right; left
    have hs := hg.kChk hp hi
    rw [e, hs]
    refine ⟨hl.kNZ (by omega), Or.inl ⟨Or.inl (by unfold crit1; omega), ?_⟩⟩
    unfold lk1; split
    · omega
    · rfl
  · right; right
    rw [view_off_of (by unfold pending; omega), e]
    rcases hp with hp | hp | hp
    · have := hl.uD1b (by omega); have := hl.dD1b (by omega); omega
    · have := hl.uD2b (by omega); have := hl.dD2b (by omega); omega
    · have := hl.uD3b (by omega); have := hl.dD3b (by omega); omega
  · right; right
    rw [view_off_of (by unfold pending; omega), e, hl.uKb (by omega)]
  · right; left
    have hs := hg.mvSqi hp
    rw [e, hs]
    have := hl.rLoHi (by omega); have := hl.rI (by omega); have := hl.chanA (by omega)
    refine ⟨by omega, ?_⟩
    by_cases el : (s.cpu c).l "i" = (s.cpu c).l "lo"
    · exact Or.inl ⟨Or.inl (by unfold crit1; omega), by unfold lk1; simp only [show 163 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 318 by omega, and_self, ite_true]; exact el.symm⟩
    · exact Or.inr ⟨Or.inl ⟨by omega, by omega⟩, by omega⟩

/-- No other CPU reads `τ`'s lock index, when its own CPU, if other, is
asleep, no other CPU holds the lock it names, and no other holds `τ`
off its list. -/
theorem sqi_noreader {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) {τ : Nat}
    (hA : ∀ c, c ≠ k → τ = (s.cpu c).id + 1 → (view (s.cpu c)).ph ≠ 4 → False)
    (hB : s.g "sqi" τ ≠ 0 → ownsQ (s.cpu k) (s.g "sqi" τ))
    (hC : ∀ c, c ≠ k → (view (s.cpu c)).off = τ → False) :
    ∀ c, c ≠ k → ¬ readsG (s.cpu c) "sqi" τ := by
  intro c hck hr
  rcases sqi_reader h c hr with ⟨e, hph⟩ | ⟨h0, ho⟩ | e
  · exact hA c hck e hph
  · exact hck (h.excl hc ho (hB h0))
  · exact hC c hck e

theorem hold_sqi {g : Store} {L : Nat → List Nat} {c : Cpu} (hk : HoldOK g L c) (τ v : Nat) :
    HoldOK (g.set "sqi" τ v) L c :=
  hk.frame (fun w' j hr => by
    unfold readsH at hr
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> subst e <;> exact set_ne (by decide) j)

/-- A store to a thread's lock index that no other CPU reads. -/
theorem Inv.step_sqi {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ v : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hfr : ∀ c, c ≠ k → ¬ readsG (s.cpu c) "sqi" τ)
    (hcm : CM (s.g.set "sqi" τ v) L (upd (fun c => view (s.cpu c)) k (view c')))
    (e_tl : (view c').tl = (view (s.cpu k)).tl) (e_pv : (view c').pv = (view (s.cpu k)).pv)
    (e_h1q : (view c').h1q = (view (s.cpu k)).h1q) (e_h1t : (view c').h1t = (view (s.cpu k)).h1t)
    (e_h2q : (view c').h2q = (view (s.cpu k)).h2q) (e_h2t : (view c').h2t = (view (s.cpu k)).h2t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "sqi" τ v) c')
    (hhold : HoldOK s.g L c') :
    Inv { s with g := s.g.set "sqi" τ v, cpu := upd s.cpu k c' } := by
  have hother : ∀ c, c ≠ k → GlobOK (s.g.set "sqi" τ v) (s.cpu c) := fun c hck =>
    (h.glob c).frame (fun w' j hr => by
      by_cases ew : w' = "sqi" ∧ j = τ
      · obtain ⟨e1, e2⟩ := ew; subst e1 e2; exact absurd hr (hfr c hck)
      · simp only [Store.set_def]; rw [ite_eq_right (fun e => ew ⟨e.1, e.2⟩)])
  refine h.step_gen k c' _ L hid hloc hglob hother ?_ (hold_sqi hhold _ _) (fun c _ => hold_sqi (hh c) _ _)
  have f := fun (f : View → Nat) (hf : f (view c') = f (view (s.cpu k))) =>
    fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := view c') f hf
  exact ⟨hc.ls.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide))
      (f View.tl e_tl) (f View.pv e_pv), hcm,
    hc.tx.congr (set_ne (by decide)) (set_ne (by decide)) (f View.h1q e_h1q) (f View.h1t e_h1t) (f View.h2q e_h2q)
      (f View.h2t e_h2t)⟩

/-- A waiter in phase 2 or 3 holds the lock of its phase. -/
theorem ph23_owns {c : Cpu} (h : (view c).ph = 2 ∨ (view c).ph = 3) : ownsQ c (view c).phQ := by
  have e : (view c).ph = if ph1 c then 1 else if c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 80) then 2
      else if c.pc = 81 then 3 else if 82 ≤ c.pc ∧ c.pc ≤ 86 then 4 else 0 := rfl
  have hpc : c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 81) := by
    rw [e] at h
    split at h
    · omega
    split at h
    · omega
    split at h
    · omega
    split at h <;> omega
  have eq : (view c).phQ = c.l "i" := by
    show (if ph1 c ∨ c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 81) then c.l "i" else 0) = c.l "i"
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hpc))]
  rw [eq]
  exact Or.inl ⟨Or.inl (by unfold crit1; omega), by unfold lk1; simp only [show ¬ (163 ≤ c.pc ∧ c.pc ≤ 318) by omega, ite_false]⟩

/-- The fields a lock index store's view change leaves. -/
structure SameP (v' v : View) : Prop where
  ph : v'.ph = v.ph
  phQ : v'.phQ = v.phQ
  off : v'.off = v.off
  trn : v'.trn = v.trn
  kk : v'.kk = v.kk

theorem set_sqi_ne {g : Store} {τ τ' v : Nat} (h : τ' ≠ τ) : g.set "sqi" τ v "sqi" τ' = g "sqi" τ' := by
  simp [Store.set_def, h]
theorem set_sqi_eq {g : Store} {τ v : Nat} : g.set "sqi" τ v "sqi" τ = v := by simp [Store.set_def]
theorem set_sqi_other {g : Store} {τ v : Nat} {w : String} (h : w ≠ "sqi") (j : Nat) : g.set "sqi" τ v w j = g w j :=
  set_ne h j

/-- The thread clauses over a store `v` to `τ`'s lock index, `k`'s view
changing only in `lag`, `lagJ`, `wv` and `wq`, given the new index
clauses. -/
theorem CM.set_sqi {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n} {v' : View}
    (τ v : Nat) (hp : SameP v' (V k))
    (hon : ∀ q τ', τ' ∈ L q → (g.set "sqi" τ v) "sqi" τ' = q ∨ ∃ c, (upd V k v' c).lag = τ' ∧ (upd V k v' c).lagJ = q)
    (hoff : ∀ τ', (g.set "sqi" τ v) "sqi" τ' ≠ 0 → τ' ∈ L ((g.set "sqi" τ v) "sqi" τ') ∨
      ∃ c, (upd V k v' c).wv = τ' ∧ (upd V k v' c).wq = (g.set "sqi" τ v) "sqi" τ')
    (hle : v ≤ NQ)
    (htrn : ∀ c, (V c).trn ≠ 0 → (g.set "sqi" τ v) "sqi" (V c).trn ≠ 0)
    (hlag : ∀ c, (upd V k v' c).lag ≠ 0 → (g.set "sqi" τ v) "sqi" (upd V k v' c).lag ≠ 0)
    (hlon : ∀ c, (upd V k v' c).lag ≠ 0 → (upd V k v' c).lag ∈ L (upd V k v' c).lagJ)
    (hos : ∀ c, (V c).off ≠ 0 → (g.set "sqi" τ v) "sqi" (V c).off = 0 ∨
      (g.set "sqi" τ v) "sqi" (V c).off = (upd V k v' c).wq)
    (hasl : ∀ w : Fin n, w.val + 1 = τ → ((V w).ph = 3 ∨ (V w).ph = 4) → (V w).ph = 4 →
      g "state" (w.val + 1) = WAKING → v = 0) :
    CM (g.set "sqi" τ v) L (upd V k v') := by
  have f := fun (f : View → Nat) (hf : f v' = f (V k)) => fld_upd (V := V) (k := k) f hf
  have g_ph := f View.ph hp.ph; have g_phQ := f View.phQ hp.phQ; have g_off := f View.off hp.off
  have g_trn := f View.trn hp.trn; have g_kk := f View.kk hp.kk
  obtain ⟨a1, a2, a3, a4, _, _, a7, _, _, _, _, a12, a13⟩ := h
  have hle' : ∀ τ', (g.set "sqi" τ v) "sqi" τ' ≤ NQ := fun τ' => by
    by_cases e : τ' = τ
    · subst e; rw [set_sqi_eq]; exact hle
    · rw [set_sqi_ne e]; exact a7 τ'
  refine ⟨by simpa only [g_ph, g_phQ, set_sqi_other (show "state" ≠ "sqi" by decide)] using a1,
    by simpa only [g_off] using a2, by simpa only [g_off, g_ph, set_sqi_other (show "state" ≠ "sqi" by decide)] using a3,
    by simpa only [g_off] using a4, hon, hoff, hle',
    by simpa only [g_trn] using htrn, hlag, hlon, by simpa only [g_off] using hos, fun w hw => ?_, ?_⟩
  · rw [g_ph] at hw
    rcases a12 w hw with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
    · exact Or.inl ⟨by simpa only [set_sqi_other (show "state" ≠ "sqi" by decide)] using b1, by simpa only [g_off] using b2⟩
    · refine Or.inr ⟨by rw [g_ph]; exact b1, by simpa only [set_sqi_other (show "state" ≠ "sqi" by decide)] using b2,
        by simpa only [set_sqi_other (show "mark" ≠ "sqi" by decide)] using b3, ?_⟩
      by_cases e : w.val + 1 = τ
      · rw [e, set_sqi_eq]; exact hasl w e hw b1 b2
      · rw [set_sqi_ne e]; exact b4
  · simpa only [g_trn, g_ph, g_kk, set_sqi_other (show "mark" ≠ "sqi" by decide)] using a13

/-- The thread of a CPU outside its sleep is on no list, held off by no
one, and in no move. -/
theorem CM.free {g : Store} {L : Nat → List Nat} {V : Fin n → View} (h : CM g L V) {k : Fin n}
    (hph : (V k).ph = 0) (htrnoff : ∀ c, (V c).trn ≠ 0 → (V c).off = (V c).trn) :
    (∀ q, k.val + 1 ∉ L q) ∧ (∀ c, (V c).off ≠ k.val + 1) ∧ (∀ c, (V c).trn ≠ k.val + 1) ∧
      (∀ c, (V c).lag ≠ k.val + 1) := by
  have h1 := fun q => h.not_mem (k := k) (by omega) q
  have h2 := fun c => h.not_off (k := k) (by omega) c
  refine ⟨h1, h2, fun c e => ?_, fun c e => ?_⟩
  · exact h2 c (by rw [← e]; exact (htrnoff c (by omega)))
  · exact h1 _ (e ▸ h.lagOn c (by omega))

/-- The waiter's exchange of its lock index into its section of the lock. -/
theorem Inv.step_sqiW {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ q : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hτ : τ = (s.cpu k).id + 1) (hqN : q ≤ NQ) (hsq : s.g "sqi" τ = 0)
    (hph : (view (s.cpu k)).ph = 0) (hoff : (view (s.cpu k)).off = 0) (hwq : (view (s.cpu k)).wq = 0)
    (hp : SameP (view c') (view (s.cpu k))) (e_lag : (view c').lag = (view (s.cpu k)).lag)
    (e_lagJ : (view c').lagJ = (view (s.cpu k)).lagJ) (e_wv : (view c').wv = τ) (e_wq : (view c').wq = q)
    (e_tl : (view c').tl = (view (s.cpu k)).tl) (e_pv : (view c').pv = (view (s.cpu k)).pv)
    (e_h1q : (view c').h1q = (view (s.cpu k)).h1q) (e_h1t : (view c').h1t = (view (s.cpu k)).h1t)
    (e_h2q : (view c').h2q = (view (s.cpu k)).h2q) (e_h2t : (view c').h2t = (view (s.cpu k)).h2t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "sqi" τ q) c')
    (hhold : HoldOK s.g L c') :
    Inv { s with g := s.g.set "sqi" τ q, cpu := upd s.cpu k c' } := by
  have hk : τ = k.val + 1 := by rw [hτ, h.ids]
  have hm := hc.th
  obtain ⟨fl, fo, ft, fg⟩ := hm.free (k := k) hph (fun c hc0 => view_trn_off _ hc0)
  rw [← hk] at fl fo ft fg
  have g_lag := fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := view c') View.lag e_lag
  have g_lagJ := fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := view c') View.lagJ e_lagJ
  have uwv : ∀ c, c ≠ k → (upd (fun c => view (s.cpu c)) k (view c') c).wv = (view (s.cpu c)).wv :=
    fun c e => by rw [upd_ne _ _ e]
  have uwq : ∀ c, c ≠ k → (upd (fun c => view (s.cpu c)) k (view c') c).wq = (view (s.cpu c)).wq :=
    fun c e => by rw [upd_ne _ _ e]
  refine h.step_sqi k c' τ q hc hh ?_ ?_ e_tl e_pv e_h1q e_h1t e_h2q e_h2t hid hloc hglob hhold
  · refine sqi_noreader h hc k (fun c hck e _ => hck (Fin.ext ?_)) (fun h0 => absurd hsq h0) (fun c _ e => fo c e)
    have e1 := h.ids c; omega
  refine hm.set_sqi τ q hp (fun q' τ' hm' => ?_) (fun τ' hq' => ?_) hqN (fun c ht => ?_) (fun c hl => ?_)
    (fun c hl => ?_) (fun c ho => ?_) (fun w e hw _ _ => ?_)
  · have hne : τ' ≠ τ := fun e => fl q' (e ▸ hm')
    rw [set_sqi_ne hne]; simpa only [g_lag, g_lagJ] using hm.sqiOn q' τ' hm'
  · by_cases e : τ' = τ
    · subst e; rw [set_sqi_eq]; exact Or.inr ⟨k, by rw [upd_eq, e_wv], by rw [upd_eq, e_wq]⟩
    · rw [set_sqi_ne e] at hq' ⊢
      rcases hm.sqiOff τ' hq' with h1 | ⟨c, e1, e2⟩
      · exact Or.inl h1
      · have hck : c ≠ k := fun e' => by subst e'; rw [hwq] at e2; exact hq' e2.symm
        exact Or.inr ⟨c, by rw [uwv c hck]; exact e1, by rw [uwq c hck]; exact e2⟩
  · rw [set_sqi_ne (fun e => ft c e)]; exact hm.trnSqi c ht
  · rw [g_lag] at hl ⊢; rw [set_sqi_ne (fun e => fg c e)]; exact hm.lagSqi c hl
  · rw [g_lag, g_lagJ] at *; exact hm.lagOn c hl
  · have hck : c ≠ k := fun e => by subst e; exact ho hoff
    rw [set_sqi_ne (fun e => fo c e), uwq c hck]; exact hm.offSqi c ho
  · have : w = k := Fin.ext (by omega)
    subst this; omega

/-- The waiter's exchange of its lock index back to 0, stopped before it
sleeps; it leaves its section's account of it. -/
theorem Inv.step_sqiWc {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hτ : τ = (s.cpu k).id + 1) (hown : ownsQ (s.cpu k) (s.g "sqi" τ))
    (hph : (view (s.cpu k)).ph = 0) (hoff : (view (s.cpu k)).off = 0) (hwv : (view (s.cpu k)).wv = τ)
    (hp : SameP (view c') (view (s.cpu k))) (e_lag : (view c').lag = (view (s.cpu k)).lag)
    (e_lagJ : (view c').lagJ = (view (s.cpu k)).lagJ)
    (e_tl : (view c').tl = (view (s.cpu k)).tl) (e_pv : (view c').pv = (view (s.cpu k)).pv)
    (e_h1q : (view c').h1q = (view (s.cpu k)).h1q) (e_h1t : (view c').h1t = (view (s.cpu k)).h1t)
    (e_h2q : (view c').h2q = (view (s.cpu k)).h2q) (e_h2t : (view c').h2t = (view (s.cpu k)).h2t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "sqi" τ 0) c')
    (hhold : HoldOK s.g L c') :
    Inv { s with g := s.g.set "sqi" τ 0, cpu := upd s.cpu k c' } := by
  have hk : τ = k.val + 1 := by rw [hτ, h.ids]
  have hm := hc.th
  obtain ⟨fl, fo, ft, fg⟩ := hm.free (k := k) hph (fun c hc0 => view_trn_off _ hc0)
  rw [← hk] at fl fo ft fg
  have g_lag := fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := view c') View.lag e_lag
  have g_lagJ := fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := view c') View.lagJ e_lagJ
  have uwv : ∀ c, c ≠ k → (upd (fun c => view (s.cpu c)) k (view c') c).wv = (view (s.cpu c)).wv :=
    fun c e => by rw [upd_ne _ _ e]
  have uwq : ∀ c, c ≠ k → (upd (fun c => view (s.cpu c)) k (view c') c).wq = (view (s.cpu c)).wq :=
    fun c e => by rw [upd_ne _ _ e]
  refine h.step_sqi k c' τ 0 hc hh ?_ ?_ e_tl e_pv e_h1q e_h1t e_h2q e_h2t hid hloc hglob hhold
  · refine sqi_noreader h hc k (fun c hck e _ => hck (Fin.ext ?_)) (fun _ => hown) (fun c _ e => fo c e)
    have e1 := h.ids c; omega
  refine hm.set_sqi τ 0 hp (fun q' τ' hm' => ?_) (fun τ' hq' => ?_) (Nat.zero_le _) (fun c ht => ?_)
    (fun c hl => ?_) (fun c hl => ?_) (fun c ho => ?_) (fun _ _ _ _ _ => rfl)
  · have hne : τ' ≠ τ := fun e => fl q' (e ▸ hm')
    rw [set_sqi_ne hne]; simpa only [g_lag, g_lagJ] using hm.sqiOn q' τ' hm'
  · by_cases e : τ' = τ
    · subst e; rw [set_sqi_eq] at hq'; exact absurd rfl hq'
    · rw [set_sqi_ne e] at hq' ⊢
      rcases hm.sqiOff τ' hq' with h1 | ⟨c, e1, e2⟩
      · exact Or.inl h1
      · have hck : c ≠ k := fun e' => by subst e'; rw [hwv] at e1; exact e e1.symm
        exact Or.inr ⟨c, by rw [uwv c hck]; exact e1, by rw [uwq c hck]; exact e2⟩
  · rw [set_sqi_ne (fun e => ft c e)]; exact hm.trnSqi c ht
  · rw [g_lag] at hl ⊢; rw [set_sqi_ne (fun e => fg c e)]; exact hm.lagSqi c hl
  · rw [g_lag, g_lagJ] at *; exact hm.lagOn c hl
  · have hck : c ≠ k := fun e => by subst e; exact ho hoff
    rw [set_sqi_ne (fun e => fo c e), uwq c hck]; exact hm.offSqi c ho

/-- A dequeuer's exchange of its held thread's lock index to 0. -/
theorem Inv.step_sqiOff {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hoff : (view (s.cpu k)).off = τ) (hτ : τ ≠ 0) (htrn : (view (s.cpu k)).trn = 0)
    (hwv : (view (s.cpu k)).wv = τ)
    (hv : view c' = view (s.cpu k))
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "sqi" τ 0) c')
    (hhold : HoldOK s.g L c') :
    Inv { s with g := s.g.set "sqi" τ 0, cpu := upd s.cpu k c' } := by
  have hm := hc.th
  have hoffk : (view (s.cpu k)).off ≠ 0 := by rw [hoff]; exact hτ
  have hnot : ∀ q, τ ∉ L q := fun q => by rw [← hoff]; exact hm.offNot k q hoffk
  have offne : ∀ c, c ≠ k → (view (s.cpu c)).off ≠ τ := fun c hck e => by
    rw [← hoff] at e; exact hck (hm.off_unique hoffk e)
  obtain ⟨w0, ew0, hw04, _⟩ := hm.pendSt k hoffk
  rw [hoff] at ew0
  refine h.step_sqi k c' τ 0 hc hh ?_ ?_ (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hv])
    hid hloc hglob hhold
  · refine sqi_noreader h hc k (fun c _ e hph => ?_) (fun h0 => ?_) (fun c hck e => offne c hck e)
    · have : c = w0 := Fin.ext (by have := h.ids c; omega)
      subst this; exact hph hw04
    · rcases hm.offSqi k hoffk with e | e
      · rw [hoff] at e; exact absurd e h0
      · rw [hoff] at e; rw [e]; exact wv_owns (h.loc k) (by rw [hwv]; exact hτ)
  rw [view_same hv]
  refine hm.set_sqi (k := k) (v' := view (s.cpu k)) τ 0 ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun q' τ' hm' => ?_)
    (fun τ' hq' => ?_) (Nat.zero_le _) (fun c ht => ?_) (fun c hl => ?_) (fun c hl => ?_) (fun c ho => ?_)
    (fun _ _ _ _ _ => rfl) |> fun this => by rwa [view_same rfl] at this
  · rw [view_same rfl, set_sqi_ne (fun e => hnot q' (by rw [← e]; exact hm'))]; exact hm.sqiOn q' τ' hm'
  · rw [view_same rfl]
    by_cases e : τ' = τ
    · subst e; rw [set_sqi_eq] at hq'; exact absurd rfl hq'
    · rw [set_sqi_ne e] at hq' ⊢; exact hm.sqiOff τ' hq'
  · have hne : (view (s.cpu c)).trn ≠ τ := fun e => by
      have e3 := view_trn_off _ ht
      have hck : c = k := hm.off_unique hoffk (by rw [e3, e, hoff])
      subst hck; rw [htrn] at ht; exact ht rfl
    rw [set_sqi_ne hne]; exact hm.trnSqi c ht
  · rw [view_same rfl] at hl ⊢
    have hne : (view (s.cpu c)).lag ≠ τ := fun e => hnot _ (e ▸ hm.lagOn c hl)
    rw [set_sqi_ne hne]; exact hm.lagSqi c hl
  · rw [view_same rfl] at *; exact hm.lagOn c hl
  · rw [view_same rfl]
    by_cases hck : c = k
    · subst hck; rw [hoff, set_sqi_eq]; exact Or.inl rfl
    · rw [set_sqi_ne (offne c hck)]; exact hm.offSqi c ho

/-- A requeue in its section holds both its locks. -/
theorem mover_owns {c : Cpu} (hl : LocOK c) (hp : 178 ≤ c.pc ∧ c.pc ≤ 313) {x : Nat}
    (hx : x = c.l "i" ∨ x = c.l "j") : ownsQ c x := by
  have := hl.rLoHi (by omega)
  by_cases e : x = c.l "lo"
  · exact Or.inl ⟨Or.inl (by unfold crit1; omega), by
      unfold lk1; simp only [show 163 ≤ c.pc ∧ c.pc ≤ 318 by omega, and_self, ite_true]; exact e.symm⟩
  · exact Or.inr ⟨Or.inl ⟨by omega, by omega⟩, by omega⟩

/-- The requeue's exchange of the moved thread's lock index to its new
lock: the lag is over. -/
theorem Inv.step_sqiMv {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (τ j : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hlag : (view (s.cpu k)).lag = τ) (hτ : τ ≠ 0) (hlagJ : (view (s.cpu k)).lagJ = j)
    (hownj : ownsQ (s.cpu k) j) (hownq : ownsQ (s.cpu k) (s.g "sqi" τ))
    (hoff : (view (s.cpu k)).off = 0) (hwv : (view (s.cpu k)).wv = τ)
    (hp : SameP (view c') (view (s.cpu k))) (e_lag : (view c').lag = 0)
    (e_tl : (view c').tl = (view (s.cpu k)).tl) (e_pv : (view c').pv = (view (s.cpu k)).pv)
    (e_h1q : (view c').h1q = (view (s.cpu k)).h1q) (e_h1t : (view c').h1t = (view (s.cpu k)).h1t)
    (e_h2q : (view c').h2q = (view (s.cpu k)).h2q) (e_h2t : (view c').h2t = (view (s.cpu k)).h2t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "sqi" τ j) c')
    (hhold : HoldOK s.g L c') :
    Inv { s with g := s.g.set "sqi" τ j, cpu := upd s.cpu k c' } := by
  have hm := hc.th
  have hlk : (view (s.cpu k)).lag ≠ 0 := by rw [hlag]; exact hτ
  have hon : τ ∈ L j := by rw [← hlag, ← hlagJ]; exact hm.lagOn k hlk
  have hj0 : j ≠ 0 := fun e => by subst e; rw [hc.ls.empty 0 (Or.inl rfl)] at hon; simp at hon
  have hjN : j ≤ NQ := Nat.le_of_not_lt fun hlt => by rw [hc.ls.empty j (Or.inr hlt)] at hon; simp at hon
  have offne : ∀ c, (view (s.cpu c)).off ≠ τ := fun c e => by
    by_cases h0 : (view (s.cpu c)).off = 0
    · rw [h0] at e; exact hτ e.symm
    · exact hm.offNot c j h0 (by rw [e]; exact hon)
  have upd_ne' : ∀ (f : View → Nat) c, c ≠ k → f (upd (fun c => view (s.cpu c)) k (view c') c) = f (view (s.cpu c)) :=
    fun f c e => by rw [upd_ne _ _ e]
  refine h.step_sqi k c' τ j hc hh ?_ ?_ e_tl e_pv e_h1q e_h1t e_h2q e_h2t hid hloc hglob hhold
  · refine sqi_noreader h hc k (fun c hck e hph => ?_) (fun _ => hownq) (fun c _ e => offne c e)
    obtain ⟨w, e1, e2, e3, e4, _⟩ := hm.member j τ hon
    have hcw : c = w := Fin.ext (by have := h.ids c; omega)
    subst hcw
    have h23 : (view (s.cpu c)).ph = 2 ∨ (view (s.cpu c)).ph = 3 := by omega
    have ho := ph23_owns h23
    rw [e4 (by omega)] at ho
    exact hck (h.excl hc ho hownj)
  refine hm.set_sqi τ j hp (fun q' τ' hm' => ?_) (fun τ' hq' => ?_) hjN (fun c ht => ?_) (fun c hl => ?_)
    (fun c hl => ?_) (fun c ho => ?_) (fun w e hw h4 hst => ?_)
  · by_cases e : τ' = τ
    · subst e; rw [set_sqi_eq]; exact Or.inl (hc.ls.disj _ _ _ hon hm')
    · rw [set_sqi_ne e]
      rcases hm.sqiOn q' τ' hm' with h1 | ⟨c, e1, e2⟩
      · exact Or.inl h1
      · have hck : c ≠ k := fun e' => by subst e'; rw [hlag] at e1; exact e e1.symm
        exact Or.inr ⟨c, by rw [upd_ne' View.lag c hck]; exact e1, by rw [upd_ne' View.lagJ c hck]; exact e2⟩
  · by_cases e : τ' = τ
    · subst e; rw [set_sqi_eq]; exact Or.inl hon
    · rw [set_sqi_ne e] at hq' ⊢
      rcases hm.sqiOff τ' hq' with h1 | ⟨c, e1, e2⟩
      · exact Or.inl h1
      · have hck : c ≠ k := fun e' => by subst e'; rw [hwv] at e1; exact e e1.symm
        exact Or.inr ⟨c, by rw [upd_ne' View.wv c hck]; exact e1, by rw [upd_ne' View.wq c hck]; exact e2⟩
  · have hne : (view (s.cpu c)).trn ≠ τ := fun e => offne c (by rw [view_trn_off _ ht, e])
    rw [set_sqi_ne hne]; exact hm.trnSqi c ht
  · by_cases hck : c = k
    · subst hck; rw [upd_eq, e_lag] at hl; exact absurd rfl hl
    · rw [upd_ne' View.lag c hck] at hl ⊢
      by_cases e : (view (s.cpu c)).lag = τ
      · rw [e, set_sqi_eq]; exact hj0
      · rw [set_sqi_ne e]; exact hm.lagSqi c hl
  · by_cases hck : c = k
    · subst hck; rw [upd_eq, e_lag] at hl; exact absurd rfl hl
    · rw [upd_ne' View.lag c hck, upd_ne' View.lagJ c hck] at *; exact hm.lagOn c hl
  · have hck : c ≠ k := fun e => by subst e; exact ho hoff
    rw [set_sqi_ne (offne c), upd_ne' View.wq c hck]; exact hm.offSqi c ho
  · exfalso
    obtain ⟨w', e1, _, _, _, e5⟩ := hm.member j τ hon
    have : w' = w := Fin.ext (by omega)
    subst this
    have := e5 (by omega); rw [e1] at hst; rw [hst] at this; exact absurd this (by decide)

/-- A moved thread is on a list, so not the mover's own. -/
theorem lag_ne_self {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) {τ : Nat} (hlag : (view (s.cpu k)).lag = τ) (hτ : τ ≠ 0) (hph : (view (s.cpu k)).ph = 0) :
    τ ≠ (s.cpu k).id + 1 := by
  intro e
  have hon := hc.th.lagOn k (by rw [hlag]; exact hτ)
  rw [hlag, e, h.ids] at hon
  exact hc.th.not_mem (k := k) (by omega) _ hon

end Scheduler.Sleepq
