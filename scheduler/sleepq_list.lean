-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq_frame

/-!
# scheduler/sleepq_list.lean

The steps of scheduler/sleepq.lean's invariant that write the list words
(`head`, `tail`, `nxt`, `prv`): an unlink's relink and its tail and back
link, an enqueue's link and its tail, and the stores to a node that is on
no list. First the chains themselves.
-/

set_option warningAsError true

namespace Scheduler.Sleepq
open Model

variable {n : Nat}

/-! ## Chains through `nxt` -/

theorem chain_congr {g g' : Store} {h : Nat} {L : List Nat} (hc : Chain (Nxt g) h L)
    (he : ∀ a, a ∈ L → g' "nxt" a = g "nxt" a) : Chain (Nxt g') h L :=
  hc.congr_on fun a ha b => by unfold Nxt; rw [he a ha]

theorem chain_cons {g : Store} {h a : Nat} {L : List Nat} (hc : Chain (Nxt g) h (a :: L)) :
    h = a ∧ a ≠ 0 ∧ Chain (Nxt g) (g "nxt" a) L := by
  cases hc with
  | cons h0 hr hc' => unfold Nxt at hr; subst hr; exact ⟨rfl, h0, hc'⟩

theorem chain_nil {R : Nat → Nat → Prop} {h : Nat} (hc : Chain R h []) : h = 0 := by
  cases hc; rfl

/-- The successor of a node in the middle of a chain is the next node,
or 0 at the end. -/
theorem chain_next_of {g : Store} {h u : Nat} {pre post : List Nat} (hc : Chain (Nxt g) h (pre ++ u :: post)) :
    g "nxt" u = post.headD 0 ∧ Chain (Nxt g) (g "nxt" u) post := by
  induction pre generalizing h with
  | nil =>
    obtain ⟨_, _, hc'⟩ := chain_cons hc
    refine ⟨?_, hc'⟩
    cases post with
    | nil => exact chain_nil hc'
    | cons a _ => exact (chain_cons hc').1
  | cons x xs ih => exact ih (chain_cons hc).2.2

/-- Unlinking the node after `p`: `p`'s successor becomes the node's. -/
theorem chain_unlink_mid {g : Store} {h p u : Nat} {pre post : List Nat}
    (hc : Chain (Nxt g) h (pre ++ p :: u :: post)) (hnd : (pre ++ p :: u :: post).Nodup) :
    Chain (Nxt (g.set "nxt" p (g "nxt" u))) h (pre ++ p :: post) := by
  induction pre generalizing h with
  | nil =>
    obtain ⟨e, hp0, hc1⟩ := chain_cons hc
    subst e
    obtain ⟨e2, _, hc2⟩ := chain_cons hc1
    have hnd' := List.nodup_cons.1 hnd
    refine .cons hp0 (by unfold Nxt; simp [Store.set_def]) (chain_congr hc2 fun a ha => ?_)
    have : a ≠ h := fun e => hnd'.1 (by rw [← e]; exact List.mem_cons_of_mem _ ha)
    simp [Store.set_def, this]
  | cons x xs ih =>
    obtain ⟨e, hx0, hc1⟩ := chain_cons hc
    subst e
    have hnd' := List.nodup_cons.1 hnd
    have hxp : h ≠ p := fun e => hnd'.1 (by rw [e]; simp)
    exact Chain.cons (h' := g "nxt" h) hx0 (by unfold Nxt; simp [Store.set_def, hxp]) (ih hc1 hnd'.2)

theorem nodup_mid_not_mem {pre post : List Nat} {u : Nat} (hnd : (pre ++ u :: post).Nodup) :
    u ∉ pre ∧ u ∉ post := by
  rw [List.nodup_append] at hnd
  obtain ⟨_, h2, h3⟩ := hnd
  refine ⟨fun hm => h3 _ hm _ List.mem_cons_self rfl, (List.nodup_cons.1 h2).1⟩

/-! ## The holders' views of their own lists -/

/-- Where a CPU's `HoldOK` reads the lists. -/
def readsL (c : Cpu) (q : Nat) : Prop :=
  (enqPost c ∧ q = c.l "eq") ∨ ((unlPre c ∨ unlMid c) ∧ q = c.l "uq") ∨ (scanning c ∧ q = c.l "i") ∨
  ((322 ≤ c.pc ∧ c.pc ≤ 325) ∧ q = c.l "i") ∨ ((c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 81)) ∧ q = c.l "i") ∨
  ((291 ≤ c.pc ∧ c.pc ≤ 293) ∧ q = c.l "j")

theorem HoldOK.frameL {g : Store} {L L' : Nat → List Nat} {c : Cpu} (h : HoldOK g L c)
    (hf : ∀ q, readsL c q → L' q = L q) : HoldOK g L' c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
  refine ⟨a1, a2, a3, fun hp => ?_, fun hp => ?_, a6, a7, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_,
    fun h1 h2 => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rw [hf _ (Or.inl ⟨hp, rfl⟩)]; exact a4 hp
  · rw [hf _ (Or.inr (Or.inl ⟨Or.inl hp, rfl⟩))]; exact a5 hp
  · rw [hf _ (Or.inr (Or.inl ⟨Or.inr h1, rfl⟩))]; exact a8 h1 h2
  · rw [hf _ (Or.inr (Or.inl ⟨Or.inr h1, rfl⟩))]; exact a9 h1 h2
  · rw [hf _ (Or.inr (Or.inl ⟨Or.inr h1, rfl⟩))]; exact a10 h1 h2
  · rw [hf _ (Or.inr (Or.inl ⟨Or.inr h1, rfl⟩))]; exact a11 h1 h2
  · rw [hf _ (Or.inr (Or.inr (Or.inl ⟨hp, rfl⟩)))]; exact a12 hp
  · rw [hf _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, rfl⟩))))]; exact a13 hp
  · rw [hf _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, rfl⟩)))))]; exact a14 hp
  · rw [hf _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, rfl⟩)))))]; exact a15 hp

/-- A CPU reads only the list of a lock it holds. -/
theorem readsL_owns {c : Cpu} (hl : LocOK c) {q : Nat} (hr : readsL c q) : ownsQ c q := by
  have own_i : ¬ (163 ≤ c.pc ∧ c.pc ≤ 305) → crit1 c → ownsQ c (c.l "i") := fun hn hc =>
    Or.inl ⟨Or.inl hc, by unfold lk1; simp only [hn, ite_false]⟩
  unfold readsL enqPost enqAt unlPre unlMid unlAt scanning at hr
  rcases hr with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e
  · by_cases hw : c.pc ≤ 81
    · rw [hl.eW1 (by omega)]; exact own_i (by omega) (by unfold crit1; omega)
    · rw [hl.eM1 (by omega)]; exact mover_owns hl (by omega) (Or.inr rfl)
  · by_cases r1 : c.pc ≤ 141
    · rw [hl.uD1a (by omega)]; exact own_i (by omega) (by unfold crit1; omega)
    · by_cases r2 : c.pc ≤ 218
      · rw [hl.uD2a (by omega)]; exact mover_owns hl (by omega) (Or.inl rfl)
      · by_cases r3 : c.pc ≤ 263
        · rw [hl.uD3a (by omega)]; exact mover_owns hl (by omega) (Or.inl rfl)
        · by_cases r4 : c.pc ≤ 290
          · rw [hl.uMa (by omega)]; exact mover_owns hl (by omega) (Or.inl rfl)
          · rw [hl.uKa (by omega)]; exact own_i (by omega) (by unfold crit1; omega)
  · by_cases r1 : c.pc ≤ 126
    · exact own_i (by omega) (by unfold crit1; omega)
    · exact mover_owns hl (by omega) (Or.inl rfl)
  · exact own_i (by omega) (by unfold crit1; omega)
  · exact own_i (by omega) (by unfold crit1; omega)
  · exact mover_owns hl (by omega) (Or.inr rfl)

/-- A back link lagging names a node on its holder's list. -/
theorem pv_on {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hh : ∀ c, HoldOK s.g L (s.cpu c)) (c : Fin n)
    (hv : (view (s.cpu c)).pv ≠ 0) :
    (view (s.cpu c)).pv ∈ L ((s.cpu c).l "uq") ∧ ownsQ (s.cpu c) ((s.cpu c).l "uq") := by
  have hm : unlMid (s.cpu c) := Classical.byContradiction fun hn => by unfold view at hv; simp [hn] at hv
  have e : (view (s.cpu c)).pv = (s.cpu c).l "nx" := by unfold view; simp [hm]
  rw [e] at hv ⊢
  refine ⟨?_, readsL_owns (h.loc c) (Or.inr (Or.inl ⟨Or.inr hm, rfl⟩))⟩
  by_cases hp : (s.cpu c).l "p" = 0
  · have := (hh c).unlE hm hp
    simp only [hv, ite_false] at this
    exact List.mem_of_mem_head? this
  · obtain ⟨hadj, _⟩ := (hh c).unlH hm hv
    obtain ⟨pre, post, e2⟩ := hadj hp
    rw [e2]; simp

theorem nil_or_snoc : ∀ (l : List Nat), l = [] ∨ ∃ L b, l = L ++ [b]
  | [] => Or.inl rfl
  | a :: l => Or.inr (match nil_or_snoc l with
      | Or.inl e => ⟨[], a, by simp [e]⟩
      | Or.inr ⟨L, b, e⟩ => ⟨a :: L, b, by simp [e]⟩)

/-- A lock's list is on a lock. -/
theorem list_range {s : Sys n} {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) {q x : Nat}
    (hx : x ∈ L q) : 1 ≤ q ∧ q ≤ NQ := by
  refine ⟨Nat.pos_of_ne_zero fun e => ?_, Nat.le_of_not_lt fun hlt => ?_⟩
  · subst e; rw [hc.ls.empty 0 (Or.inl rfl)] at hx; simp at hx
  · rw [hc.ls.empty q (Or.inr hlt)] at hx; simp at hx

/-- No CPU's back link lags at a node of a list another CPU holds. -/
theorem pv_ne_of_held {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (hh : ∀ c, HoldOK s.g L (s.cpu c)) (k : Fin n) {q x : Nat} (hown : ownsQ (s.cpu k) q) (hx : x ∈ L q)
    (hk : (view (s.cpu k)).pv = 0) : ∀ c, (view (s.cpu c)).pv ≠ x := by
  intro c e
  have hx0 : x ≠ 0 := (hc.ls.chain q (list_range hc hx).1 (list_range hc hx).2).mem_ne_zero hx
  have h0 : (view (s.cpu c)).pv ≠ 0 := by rw [e]; exact hx0
  obtain ⟨hon, ho⟩ := pv_on h hh c h0
  rw [e] at hon
  have := hc.ls.disj _ _ _ hon hx
  rw [this] at ho
  have hck := h.excl hc ho hown
  subst hck; rw [hk] at e; exact hx0 e.symm

/-- An unlink's view of its list at its relink: `ut` between its back
link `p` (0 at the head) and its successor `nx` (0 at the end). -/
theorem unl_shape {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (hh : ∀ c, HoldOK s.g L (s.cpu c)) (k : Fin n) (hpre : unlAt (s.cpu k) 3 ∨ unlAt (s.cpu k) 5) :
    ∃ pre post, L ((s.cpu k).l "uq") = pre ++ (s.cpu k).l "ut" :: post ∧ (s.cpu k).l "nx" = post.headD 0 ∧
      (pre = [] ↔ (s.cpu k).l "p" = 0) ∧ (∀ a, pre.getLast? = some a → a = (s.cpu k).l "p") := by
  have hk := hh k
  have hup : unlPre (s.cpu k) := by unfold unlPre; unfold unlAt at hpre ⊢; omega
  have hon := hk.unlA hup
  have hown := readsL_owns (h.loc k) (Or.inr (Or.inl ⟨Or.inl hup, rfl⟩))
  have hnm : ¬ unlMid (s.cpu k) := by unfold unlMid; unfold unlAt at hpre ⊢; omega
  have hpv : (view (s.cpu k)).pv = 0 := by unfold view; simp [hnm]
  have hr := list_range hc hon
  have hch := hc.ls.chain _ hr.1 hr.2
  obtain ⟨pre, post, e⟩ := List.append_of_mem hon
  rw [e] at hch
  have hnx : (s.cpu k).l "nx" = post.headD 0 := by
    rw [hk.unlC (by unfold unlAt at hpre ⊢; omega)]; exact (chain_next_of hch).1
  have hpq : (s.cpu k).l "p" = s.g "prv" ((s.cpu k).l "ut") := hk.unlB hup (by unfold unlAt at hpre ⊢; omega)
  have hns := pv_ne_of_held h hc hh k hown hon hpv
  refine ⟨pre, post, e, hnx, ?_, fun a ha => ?_⟩
  · constructor
    · intro e0; subst e0
      rw [hpq]; exact hc.ls.prvHead _ _ (by rw [e]; rfl) hns
    · intro hp0
      rcases nil_or_snoc pre with e0 | ⟨pre', a, e0⟩
      · exact e0
      · exfalso
        have hadj : Adj (L ((s.cpu k).l "uq")) a ((s.cpu k).l "ut") := ⟨pre', post, by rw [e, e0]; simp⟩
        have := hc.ls.prv _ _ _ hadj hns
        rw [← hpq] at this
        have ha0 : a ≠ 0 := hch.mem_ne_zero (by rw [e0]; simp)
        exact ha0 (this.symm.trans hp0)
  · rcases nil_or_snoc pre with e0 | ⟨pre', b, e0⟩
    · subst e0; simp at ha
    · subst e0
      simp at ha; subst ha
      have hadj : Adj (L ((s.cpu k).l "uq")) b ((s.cpu k).l "ut") := ⟨pre', post, by rw [e]; simp⟩
      have := hc.ls.prv _ _ _ hadj hns
      rw [hpq, this]

/-- A moved thread whose index lags is its mover's, on the mover's new
lock. -/
theorem lag_owns {c : Cpu} (hl : LocOK c) (hv : (view c).lag ≠ 0) : ownsQ c (view c).lagJ := by
  have hs : sqiLag c := Classical.byContradiction fun hn => by unfold view at hv; simp [hn] at hv
  have e : (view c).lagJ = c.l "j" := by unfold view; simp [hs]
  rw [e]; unfold sqiLag at hs; exact mover_owns hl (by omega) (Or.inr rfl)

/-- A thread an enqueue has not yet linked is on no list. -/
theorem enq_not_mem {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (c : Fin n) (he : enqPre (s.cpu c)) : ∀ q, (s.cpu c).l "et" ∉ L q := by
  have hl := h.loc c
  unfold enqPre enqAt at he
  by_cases hw : (s.cpu c).pc ≤ 81
  · have e : (s.cpu c).l "et" = c.val + 1 := by rw [hl.eW2 (by omega), hl.wT (by omega), h.ids]
    have hph : (view (s.cpu c)).ph = 1 := by
      unfold view; simp only [ph1, show (69 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 75) ∨ (s.cpu c).pc = 77 by omega, or_true,
        ite_true]
    rw [e]; exact hc.th.not_mem (k := c) (by omega)
  · have e : (view (s.cpu c)).off = (s.cpu c).l "et" := by
      rw [view_off_of (by unfold transit; omega), hl.uMb (by omega), hl.eM2 (by omega)]
    have h0 : (view (s.cpu c)).off ≠ 0 := by rw [e, hl.eM2 (by omega)]; exact hl.ncNZ (by omega)
    intro q hq; rw [← e] at hq; exact hc.th.offNot c q h0 hq

/-! ## The unlink's relink -/

/-- The list after `ut` is taken off lock `uq`'s. -/
def eraseAt (L : Nat → List Nat) (uq : Nat) (l : List Nat) : Nat → List Nat := fun q => if q = uq then l else L q

/-- The thread clauses over an unlink's relink: `ut` off lock `uq`'s
list and held by `k`, its lock index still `uq`. -/
theorem CM.unlink {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) {v' : View} {uq ut : Nat} {pre post : List Nat}
    (hL : L uq = pre ++ ut :: post) (hown : ownsQ (s.cpu k) uq)
    (hph : (view (s.cpu k)).ph = 0) (hoff0 : (view (s.cpu k)).off = 0) (htrn0 : (view (s.cpu k)).trn = 0)
    (hwq0 : (view (s.cpu k)).wq = 0) (hlag0 : (view (s.cpu k)).lag = 0)
    (e_ph : v'.ph = 0) (e_phQ : v'.phQ = (view (s.cpu k)).phQ) (e_off : v'.off = ut)
    (e_trn : v'.trn = 0 ∨ v'.trn = ut) (e_lag : v'.lag = 0) (e_lagJ : v'.lagJ = (view (s.cpu k)).lagJ)
    (e_wv : v'.wv = ut) (e_wq : v'.wq = uq) (e_kk : v'.kk = (view (s.cpu k)).kk) :
    CM s.g (eraseAt L uq (pre ++ post)) (upd (fun c => view (s.cpu c)) k v') := by
  have hm := hc.th
  have hut : ut ∈ L uq := by rw [hL]; simp
  have hr := list_range hc hut
  have hnd := hc.ls.nodup uq
  rw [hL] at hnd
  obtain ⟨hnp, hnq⟩ := nodup_mid_not_mem hnd
  have hut0 : ut ≠ 0 := (hc.ls.chain uq hr.1 hr.2).mem_ne_zero hut
  have hsub : ∀ q x, x ∈ eraseAt L uq (pre ++ post) q → x ∈ L q ∧ x ≠ ut := fun q x hx => by
    unfold eraseAt at hx
    split at hx
    · subst_vars; rw [hL]
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      refine ⟨by rcases hx with hx | hx
                 · exact Or.inl hx
                 · exact Or.inr (Or.inr hx), fun e => ?_⟩
      subst e; rcases hx with hx | hx
      · exact hnp hx
      · exact hnq hx
    · exact ⟨hx, fun e => by subst e; exact ‹¬ q = uq› (hc.ls.disj _ _ _ hx hut)⟩
  have hsup : ∀ q x, x ∈ L q → x ≠ ut → x ∈ eraseAt L uq (pre ++ post) q := fun q x hx hne => by
    unfold eraseAt; split
    · subst_vars; rw [hL] at hx
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with hx | hx | hx
      · exact Or.inl hx
      · exact absurd hx hne
      · exact Or.inr hx
    · exact hx
  have hsq : s.g "sqi" ut = uq := by
    rcases hm.sqiOn uq ut hut with e | ⟨c, e1, e2⟩
    · exact e
    · exfalso
      have ho := lag_owns (h.loc c) (by rw [e1]; exact hut0)
      rw [e2] at ho
      have := h.excl hc ho hown
      subst this; rw [hlag0] at e1; exact hut0 e1.symm
  obtain ⟨w0, ew0, hw2, hw4, hwq, hwst⟩ := hm.member uq ut hut
  have hw04 : (view (s.cpu w0)).ph = 4 := Classical.byContradiction fun hn => by
    have h23 : (view (s.cpu w0)).ph = 2 ∨ (view (s.cpu w0)).ph = 3 := by omega
    have ho := ph23_owns h23
    rw [hwq (by omega)] at ho
    have := h.excl hc ho hown
    subst this; omega
  have f := fun (f : View → Nat) (hf : f v' = f (view (s.cpu k))) =>
    fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := v') f hf
  have g_ph := f View.ph (by rw [e_ph, hph]); have g_phQ := f View.phQ e_phQ
  have g_lag := f View.lag (by rw [e_lag, hlag0]); have g_lagJ := f View.lagJ e_lagJ
  have g_kk := f View.kk e_kk
  have uo : ∀ c, (upd (fun c => view (s.cpu c)) k v' c).off = if c = k then ut else (view (s.cpu c)).off := by
    intro c; by_cases e : c = k
    · subst e; simp [e_off]
    · simp [e]
  have offne : ∀ c, (view (s.cpu c)).off ≠ ut := fun c e => by
    by_cases h0 : (view (s.cpu c)).off = 0
    · rw [h0] at e; exact hut0 e.symm
    · exact hm.offNot c uq h0 (by rw [e]; exact hut)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hm
  refine ⟨fun q τ hx => ?_, fun c q hc0 => ?_, fun c hc0 => ?_, fun c c₂ hcc hc0 => ?_, fun q τ hx => ?_,
    fun τ hq => ?_, a7, fun c ht => ?_, by simpa only [g_lag] using a9, fun c hl => ?_, fun c ho => ?_,
    fun w hw => ?_, fun τ h0 hcm hmk => ?_⟩
  · simpa only [g_ph, g_phQ] using a1 q τ (hsub q τ hx).1
  · rw [uo] at hc0 ⊢
    intro hx
    by_cases e : c = k
    · simp only [e, ite_true] at hx; exact (hsub q ut hx).2 rfl
    · simp only [e, ite_false] at hc0 hx; exact a2 c q hc0 (hsub q _ hx).1
  · rw [uo] at hc0 ⊢
    by_cases e : c = k
    · simp only [e, ite_true]; exact ⟨w0, ew0, by rw [g_ph]; exact hw04, hwst (by omega)⟩
    · simp only [e, ite_false] at hc0 ⊢
      obtain ⟨w, e1, e2, e3⟩ := a3 c hc0
      exact ⟨w, e1, by rw [g_ph]; exact e2, e3⟩
  · rw [uo, uo] at *
    by_cases e1 : c = k <;> by_cases e2 : c₂ = k
    · exact absurd (e1.trans e2.symm) hcc
    · simp only [e1, e2, ite_true, ite_false]; exact fun e => offne c₂ e.symm
    · simp only [e1, e2, ite_true, ite_false] at hc0 ⊢; exact offne c
    · simp only [e1, e2, ite_false] at hc0 ⊢; exact a4 c c₂ hcc hc0
  · simpa only [g_lag, g_lagJ] using a5 q τ (hsub q τ hx).1
  · by_cases e : τ = ut
    · subst e; rw [hsq]; exact Or.inr ⟨k, by rw [upd_eq, e_wv], by rw [upd_eq, e_wq]⟩
    · rcases a6 τ hq with h1 | ⟨c, e1, e2⟩
      · exact Or.inl (hsup _ _ h1 e)
      · have hck : c ≠ k := fun e' => by subst e'; rw [hwq0] at e2; exact hq e2.symm
        exact Or.inr ⟨c, by rw [upd_ne _ _ hck]; exact e1, by rw [upd_ne _ _ hck]; exact e2⟩
  · by_cases e : c = k
    · subst e; rw [upd_eq] at ht ⊢
      rcases e_trn with e' | e' <;> rw [e'] at ht ⊢
      · exact absurd rfl ht
      · rw [hsq]; omega
    · rw [upd_ne _ _ e] at ht ⊢; exact a8 c ht
  · by_cases e : c = k
    · subst e; rw [upd_eq, e_lag] at hl; exact absurd rfl hl
    · rw [upd_ne _ _ e] at hl ⊢
      have hne : (view (s.cpu c)).lagJ ≠ uq := fun e' => by
        have ho := lag_owns (h.loc c) hl
        rw [e'] at ho
        exact e (h.excl hc ho hown)
      unfold eraseAt; simp only [hne, ite_false]; exact a10 c hl
  · rw [uo] at ho ⊢
    by_cases e : c = k
    · subst e; simp only [ite_true]; rw [upd_eq, e_wq]; exact Or.inr hsq
    · simp only [e, ite_false] at ho ⊢; rw [upd_ne _ _ e]; exact a11 c ho
  · rw [g_ph] at hw
    rcases a12 w hw with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
    · refine Or.inl ⟨b1, ?_⟩
      by_cases e : w.val + 1 = ut
      · exact Or.inr ⟨k, by rw [uo]; simp [e]⟩
      · rcases b2 with ⟨q, hq⟩ | ⟨c, hc'⟩
        · exact Or.inl ⟨q, hsup _ _ hq e⟩
        · have hck : c ≠ k := fun e' => by subst e'; rw [hoff0] at hc'; omega
          exact Or.inr ⟨c, by rw [uo]; simp only [hck, ite_false]; exact hc'⟩
    · exact Or.inr ⟨by rw [g_ph]; exact b1, b2, b3, b4⟩
  · have hcm' : (∃ q, τ ∈ L q) ∨ (∃ c, (view (s.cpu c)).trn = τ) ∨
        ∃ w : Fin n, w.val + 1 = τ ∧ (view (s.cpu w)).ph = 1 := by
      rcases hcm with ⟨q, hq⟩ | ⟨c, hc'⟩ | ⟨w, e1, e2⟩
      · exact Or.inl ⟨q, (hsub q τ hq).1⟩
      · by_cases e : c = k
        · subst e; rw [upd_eq] at hc'
          rcases e_trn with e' | e' <;> rw [e'] at hc'
          · exact absurd hc'.symm h0
          · exact Or.inl ⟨uq, by rw [← hc']; exact hut⟩
        · exact Or.inr (Or.inl ⟨c, by rw [upd_ne _ _ e] at hc'; exact hc'⟩)
      · exact Or.inr (Or.inr ⟨w, e1, by rw [g_ph] at e2; exact e2⟩)
    obtain ⟨c, hc'⟩ := a13 τ h0 hcm' hmk
    exact ⟨c, by rw [g_kk]; exact hc'⟩

/-! ## Adjacency -/

theorem adj_cons_iff {x a b : Nat} {L : List Nat} : Adj (x :: L) a b ↔ (a = x ∧ L.head? = some b) ∨ Adj L a b := by
  constructor
  · rintro ⟨P, Q, e⟩
    cases P with
    | nil => simp at e; obtain ⟨e1, e2⟩ := e; subst e1 e2; exact Or.inl ⟨rfl, rfl⟩
    | cons y P' => simp at e; obtain ⟨_, e2⟩ := e; exact Or.inr ⟨P', Q, e2⟩
  · rintro (⟨e1, e2⟩ | ⟨P, Q, e⟩)
    · subst e1
      cases L with
      | nil => simp at e2
      | cons y L' => simp at e2; subst e2; exact ⟨[], L', rfl⟩
    · exact ⟨x :: P, Q, by rw [e]; rfl⟩

theorem adj_mem {L : List Nat} {a b : Nat} (h : Adj L a b) : a ∈ L ∧ b ∈ L := by
  obtain ⟨P, Q, e⟩ := h; subst e; simp

/-- A pair adjacent once `u` is gone was adjacent around it, or is the
pair it separated. -/
theorem adj_erase {pre post : List Nat} {u a b : Nat} (h : Adj (pre ++ post) a b) :
    Adj (pre ++ u :: post) a b ∨ (pre.getLast? = some a ∧ post.head? = some b) := by
  induction pre with
  | nil => exact Or.inl ((adj_cons_iff).2 (Or.inr h))
  | cons x xs ih =>
    rcases (adj_cons_iff).1 h with ⟨e1, e2⟩ | h'
    · subst e1
      cases xs with
      | nil => exact Or.inr ⟨rfl, by simpa using e2⟩
      | cons y ys =>
        left; exact (adj_cons_iff).2 (Or.inl ⟨rfl, by simpa using e2⟩)
    · rcases ih h' with h1 | ⟨e1, e2⟩
      · exact Or.inl ((adj_cons_iff).2 (Or.inr h1))
      · right; refine ⟨?_, e2⟩
        cases xs with
        | nil => simp at e1
        | cons y ys => rw [List.getLast?_cons_cons]; exact e1

theorem nodup_erase {pre post : List Nat} {u : Nat} (h : (pre ++ u :: post).Nodup) : (pre ++ post).Nodup := by
  rw [List.nodup_append] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, (List.nodup_cons.1 h2).2, fun a ha b hb => h3 a ha b (List.mem_cons_of_mem _ hb)⟩

theorem getLastD_ne {L : List Nat} (h : L ≠ []) (x d : Nat) : L.getLastD x = L.getLastD d := by
  cases L with
  | nil => exact absurd rfl h
  | cons y L' => simp only [List.getLastD_cons]

theorem getLastD_append_ne {A post : List Nat} (h : post ≠ []) (d : Nat) :
    (A ++ post).getLastD d = post.getLastD d := by
  induction A with
  | nil => rfl
  | cons x A' ih =>
    rw [List.cons_append, List.getLastD_cons, getLastD_ne (by simp [h]) x d, ih]

theorem eraseAt_self {L : Nat → List Nat} {uq : Nat} {l : List Nat} : eraseAt L uq l uq = l := by
  unfold eraseAt; simp
theorem eraseAt_ne {L : Nat → List Nat} {uq q : Nat} {l : List Nat} (h : q ≠ uq) : eraseAt L uq l q = L q := by
  unfold eraseAt; simp [h]

theorem mem_mid_of {pre post : List Nat} {u x : Nat} (h : x ∈ pre ++ post) : x ∈ pre ++ u :: post := by
  simp only [List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem upd_f {V : Fin n → View} {k : Fin n} {v' : View} (f : View → Nat) (c : Fin n) :
    f (upd V k v' c) = if c = k then f v' else f (V c) := by
  by_cases e : c = k
  · subst e; simp
  · simp [e]

/-- The list clauses over an unlink's relink, at the head (`p = 0`) or
after `p`. -/
theorem CL.unlink {s : Sys n} {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) {v' : View} {g' : Store} {uq ut p nx : Nat} {pre post : List Nat}
    (hL : L uq = pre ++ ut :: post) (hnx : nx = post.headD 0) (hpre : pre = [] ↔ p = 0)
    (hlast : ∀ a, pre.getLast? = some a → a = p)
    (hk_tl : (view (s.cpu k)).tl = 0) (hk_pv : (view (s.cpu k)).pv = 0)
    (e_tl : v'.tl = if nx = 0 then uq else 0) (e_pv : v'.pv = nx)
    (hg : (p = 0 ∧ g' = s.g.set "head" uq nx) ∨ (p ≠ 0 ∧ g' = s.g.set "nxt" p nx)) :
    CL g' (eraseAt L uq (pre ++ post)) (upd (fun c => view (s.cpu c)) k v') := by
  have hut : ut ∈ L uq := by rw [hL]; simp
  have hr := list_range hc hut
  have hnd := hc.ls.nodup uq
  rw [hL] at hnd
  have hch := hc.ls.chain uq hr.1 hr.2
  rw [hL] at hch
  obtain ⟨hnxt, hchp⟩ := chain_next_of hch
  have hg_tail : ∀ i, g' "tail" i = s.g "tail" i := fun i => by
    rcases hg with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e <;> exact set_ne (by decide) i
  have hg_prv : ∀ i, g' "prv" i = s.g "prv" i := fun i => by
    rcases hg with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e <;> exact set_ne (by decide) i
  have hp_mem : p ≠ 0 → p ∈ pre := fun hp => by
    rcases nil_or_snoc pre with e | ⟨P, b, e⟩
    · exact absurd (hpre.1 e) hp
    · rw [e, hlast b (by rw [e]; simp)]; simp
  have sub : ∀ q x, x ∈ eraseAt L uq (pre ++ post) q → x ∈ L q := fun q x hx => by
    by_cases e : q = uq
    · subst e; rw [eraseAt_self] at hx; rw [hL]; exact mem_mid_of hx
    · rw [eraseAt_ne e] at hx; exact hx
  have node0 : ∀ q x, x ∈ eraseAt L uq (pre ++ post) q → x ≠ 0 := fun q x hx => by
    have hm := sub q x hx
    have hr2 := list_range hc hm
    exact (hc.ls.chain q hr2.1 hr2.2).mem_ne_zero hm
  have tlk : ∀ c, (upd (fun c => view (s.cpu c)) k v' c).tl = if c = k then v'.tl else (view (s.cpu c)).tl :=
    upd_f View.tl
  have pvk : ∀ c, (upd (fun c => view (s.cpu c)) k v' c).pv = if c = k then v'.pv else (view (s.cpu c)).pv :=
    upd_f View.pv
  have pv_old : ∀ x, x ≠ 0 → (∀ c, (upd (fun c => view (s.cpu c)) k v' c).pv ≠ x) → ∀ c, (view (s.cpu c)).pv ≠ x :=
    fun x hx0 hns c => by
      by_cases e2 : c = k
      · subst e2; rw [hk_pv]; exact fun e => hx0 e.symm
      · have := hns c; rw [pvk] at this; simpa [e2] using this
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hc.ls
  refine ⟨fun q h1 h2 => ?_, fun q => ?_, fun q hq => ?_, fun q q' τ hx hx' => a4 q q' τ (sub q τ hx) (sub q' τ hx'),
    fun q h1 h2 hns => ?_, fun q a b hadj hns => ?_, fun q x hx hns => ?_⟩
  · by_cases e : q = uq
    · subst e; rw [eraseAt_self]
      rcases hg with ⟨hp0, eg⟩ | ⟨hp0, eg⟩ <;> subst eg
      · have e0 := hpre.2 hp0; subst e0
        have : Nxt (s.g.set "head" q nx) = Nxt s.g := by funext a b; simp [Nxt, Store.set_def]
        rw [this]; simp only [Store.set_def, and_self, ite_true, List.nil_append]
        rw [hnx, ← hnxt]; exact hchp
      · rcases nil_or_snoc pre with e0 | ⟨P, b, e0⟩
        · exact absurd (hpre.1 e0) hp0
        · have hb := hlast b (by rw [e0]; simp)
          subst hb e0
          have := chain_unlink_mid (pre := P) (post := post) (by simpa using hch) (by simpa using hnd)
          rw [hnxt, ← hnx] at this
          simpa [Store.set_def] using this
    · rw [eraseAt_ne e]
      rcases hg with ⟨_, eg⟩ | ⟨hp0, eg⟩ <;> subst eg
      · have : Nxt (s.g.set "head" uq nx) = Nxt s.g := by funext a b; simp [Nxt, Store.set_def]
        rw [this]; simp only [Store.set_def, e, and_false, ite_false]; exact a1 q h1 h2
      · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
        refine chain_congr (a1 q h1 h2) fun a ha => ?_
        have hap : a ≠ p := fun e' => by
          subst e'; exact e (a4 _ _ _ ha (by rw [hL]; simp [hp_mem hp0]))
        simp [Store.set_def, hap]
  · by_cases e : q = uq
    · subst e; rw [eraseAt_self]; exact nodup_erase hnd
    · rw [eraseAt_ne e]; exact a2 q
  · have hne : q ≠ uq := by omega
    rw [eraseAt_ne hne]; exact a3 q hq
  · rw [hg_tail]
    have old_ns : (∀ c, (view (s.cpu c)).tl ≠ q) := fun c => by
      by_cases e2 : c = k
      · subst e2; rw [hk_tl]; omega
      · have := hns c; rw [tlk] at this; simpa [e2] using this
    by_cases e : q = uq
    · subst e; rw [eraseAt_self]
      have hnx0 : nx ≠ 0 := fun e0 => by
        have := hns k; rw [tlk] at this; simp [e_tl, e0] at this
      have hpost : post ≠ [] := fun e0 => by subst e0; exact hnx0 hnx
      rw [a5 q h1 h2 old_ns, hL, show pre ++ ut :: post = (pre ++ [ut]) ++ post by simp,
        getLastD_append_ne hpost, getLastD_append_ne hpost]
    · rw [eraseAt_ne e]; exact a5 q h1 h2 old_ns
  · rw [hg_prv]
    have hb0 : b ≠ 0 := node0 q b (adj_mem hadj).2
    have hns' := pv_old b hb0 hns
    by_cases e : q = uq
    · subst e; rw [eraseAt_self] at hadj
      rcases adj_erase (u := ut) hadj with h1 | ⟨_, e2⟩
      · exact a6 q a b (by rw [hL]; exact h1) hns'
      · exfalso; apply hns k; rw [pvk]; simp only [ite_true, e_pv, hnx]
        cases post with
        | nil => simp at e2
        | cons y ys => simp at e2 ⊢; exact e2
    · rw [eraseAt_ne e] at hadj; exact a6 q a b hadj hns'
  · rw [hg_prv]
    have hx0 : x ≠ 0 := node0 q x (List.mem_of_mem_head? hx)
    have hns' := pv_old x hx0 hns
    by_cases e : q = uq
    · subst e; rw [eraseAt_self] at hx
      cases pre with
      | nil =>
        exfalso; apply hns k; rw [pvk]; simp only [ite_true, e_pv, hnx]
        cases post with
        | nil => simp at hx
        | cons y ys => simp at hx ⊢; exact hx
      | cons y ys => exact a7 q x (by rw [hL]; simpa using hx) hns'
    · rw [eraseAt_ne e] at hx; exact a7 q x hx hns'

/-- A CPU whose tail word lags holds that lock. -/
theorem tl_owns {c : Cpu} (hl : LocOK c) (hv : (view c).tl ≠ 0) : ownsQ c (view c).tl := by
  have e : (view c).tl = if enqPost c then c.l "eq" else if unlMid c ∧ c.l "nx" = 0 then c.l "uq" else 0 := rfl
  rw [e] at hv ⊢
  by_cases h1 : enqPost c
  · simp only [h1, ite_true]; exact readsL_owns hl (Or.inl ⟨h1, rfl⟩)
  · simp only [h1, ite_false] at hv ⊢
    by_cases h2 : unlMid c ∧ c.l "nx" = 0
    · simp only [h2, and_self, ite_true]; exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inr h2.1, rfl⟩))
    · simp [h2] at hv

/-- No CPU's tail word lags at a lock another holds. -/
theorem tl_ne_of_held {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) {q : Nat} (hq : q ≠ 0) (hown : ownsQ (s.cpu k) q) (hk : (view (s.cpu k)).tl = 0) :
    ∀ c, (view (s.cpu c)).tl ≠ q := by
  intro c e
  have ho := tl_owns (h.loc c) (by rw [e]; exact hq)
  rw [e] at ho
  have := h.excl hc ho hown
  subst this; rw [hk] at e; exact hq e.symm

/-- The other CPUs' holder clauses over a list store by `k` on its lock
`uq`'s list `L'`, the words it writes read by none of them. -/
theorem hold_others {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (hh : ∀ c, HoldOK s.g L (s.cpu c)) (k : Fin n) {uq : Nat} {L' : Nat → List Nat} {g' : Store}
    (hown : ownsQ (s.cpu k) uq) (hL : ∀ q, q ≠ uq → L' q = L q)
    (hg : ∀ c, c ≠ k → ∀ w i, readsH (s.cpu c) w i → g' w i = s.g w i) :
    ∀ c, c ≠ k → HoldOK g' L' (s.cpu c) := fun c hck =>
  ((hh c).frame (hg c hck)).frameL fun q hr => hL q fun e => by
    subst e; exact hck (h.excl hc (readsL_owns (h.loc c) hr) hown)

/-- No other CPU's holder clauses read `nxt` or `prv` at a node of a list
`k` holds. -/
theorem node_unread {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (hh : ∀ c, HoldOK s.g L (s.cpu c)) (k : Fin n) {uq x : Nat} (hown : ownsQ (s.cpu k) uq) (hx : x ∈ L uq)
    (c : Fin n) (hck : c ≠ k) (w : String) (hw : w = "nxt" ∨ w = "prv") : ¬ readsH (s.cpu c) w x := by
  intro hr
  have held : ∀ q, readsL (s.cpu c) q → x ∈ L q → False := fun q hq hxq => by
    have := hc.ls.disj _ _ _ hxq hx
    subst this; exact hck (h.excl hc (readsL_owns (h.loc c) hq) hown)
  have hx0 : x ≠ 0 := by
    have hr2 := list_range hc hx
    exact (hc.ls.chain uq hr2.1 hr2.2).mem_ne_zero hx
  unfold readsH at hr
  rcases hw with rfl | rfl
  · rcases hr with ⟨_, ⟨e, hp | hp⟩ | ⟨e, hp⟩⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact enq_not_mem h hc c hp uq (by rw [← e]; exact hx)
    · exact held _ (Or.inl ⟨hp, rfl⟩) (by rw [e]; exact mem_of_getLast? ((hh c).enqE hp).1)
    · exact held _ (Or.inr (Or.inl ⟨Or.inl hp, rfl⟩)) (by rw [e]; exact (hh c).unlA hp)
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  · rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact enq_not_mem h hc c hp uq (by rw [← e]; exact hx)
    · exact held _ (Or.inr (Or.inl ⟨Or.inl hp, rfl⟩)) (by rw [e]; exact (hh c).unlA hp)
    · have hnx : (s.cpu c).l "nx" ≠ 0 := fun e0 => by rw [e0] at e; exact hx0 e
      have := pv_on h hh c (by unfold view; simp [hp, hnx])
      have e2 : (view (s.cpu c)).pv = (s.cpu c).l "nx" := by unfold view; simp [hp]
      rw [e2] at this
      exact held _ (Or.inr (Or.inl ⟨Or.inr hp, rfl⟩)) (by rw [e]; exact this.1)

/-- A thread on a list whose lock `k` holds names that lock, `k` moving
nothing. -/
theorem sqi_of_held {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) {q τ : Nat} (hown : ownsQ (s.cpu k) q) (hτ : τ ∈ L q) (hlag0 : (view (s.cpu k)).lag = 0) :
    s.g "sqi" τ = q := by
  have hr := list_range hc hτ
  have hτ0 : τ ≠ 0 := (hc.ls.chain q hr.1 hr.2).mem_ne_zero hτ
  rcases hc.th.sqiOn q τ hτ with e | ⟨c, e1, e2⟩
  · exact e
  · exfalso
    have ho := lag_owns (h.loc c) (by rw [e1]; exact hτ0)
    rw [e2] at ho
    have := h.excl hc ho hown
    subst this; rw [hlag0] at e1; exact hτ0 e1.symm

/-- The holder clauses a CPU in the middle of an unlink does not have. -/
theorem mid_vac {c : Cpu} (hpc : unlAt c 4 ∨ unlAt c 6) :
    ¬ enqPre c ∧ ¬ (enqAt c 2 ∨ enqAt c 3 ∨ enqAt c 4 ∨ enqAt c 6) ∧ ¬ (enqAt c 3 ∨ enqAt c 4 ∨ enqAt c 6) ∧
    ¬ enqPost c ∧ ¬ unlPre c ∧ ¬ (unlAt c 2 ∨ unlAt c 3 ∨ unlAt c 5) ∧ ¬ scanning c ∧
    ¬ (322 ≤ c.pc ∧ c.pc ≤ 325) ∧ ¬ (c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 81)) := by
  unfold enqPre enqPost enqAt unlPre unlAt scanning at *
  omega

/-- The unlink's relink: at the head, or after `p`. `ut` is off its list,
held by `k` until its wake (or, for a move, its link on the new list). -/
theorem Inv.step_relink {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hat : unlAt (s.cpu k) 3 ∨ unlAt (s.cpu k) 5)
    (hg : ((s.cpu k).l "p" = 0 ∧ g' = s.g.set "head" ((s.cpu k).l "uq") ((s.cpu k).l "nx")) ∨
          ((s.cpu k).l "p" ≠ 0 ∧ g' = s.g.set "nxt" ((s.cpu k).l "p") ((s.cpu k).l "nx")))
    (huq : c'.l "uq" = (s.cpu k).l "uq") (hut : c'.l "ut" = (s.cpu k).l "ut") (hpp : c'.l "p" = (s.cpu k).l "p")
    (hnx : c'.l "nx" = (s.cpu k).l "nx") (hpc : unlAt c' 4 ∨ unlAt c' 6)
    (hph : (view (s.cpu k)).ph = 0) (hoff0 : (view (s.cpu k)).off = 0) (htrn0 : (view (s.cpu k)).trn = 0)
    (hwq0 : (view (s.cpu k)).wq = 0) (hlag0 : (view (s.cpu k)).lag = 0) (htl0 : (view (s.cpu k)).tl = 0)
    (hpv0 : (view (s.cpu k)).pv = 0)
    (e_ph : (view c').ph = 0) (e_phQ : (view c').phQ = (view (s.cpu k)).phQ) (e_off : (view c').off = (s.cpu k).l "ut")
    (e_trn : (view c').trn = 0 ∨ (view c').trn = (s.cpu k).l "ut") (e_lag : (view c').lag = 0)
    (e_lagJ : (view c').lagJ = (view (s.cpu k)).lagJ) (e_wv : (view c').wv = (s.cpu k).l "ut")
    (e_wq : (view c').wq = (s.cpu k).l "uq") (e_kk : (view c').kk = (view (s.cpu k)).kk)
    (e_tl : (view c').tl = if (s.cpu k).l "nx" = 0 then (s.cpu k).l "uq" else 0) (e_pv : (view c').pv = (s.cpu k).l "nx")
    (e_h1q : (view c').h1q = (view (s.cpu k)).h1q) (e_h1t : (view c').h1t = (view (s.cpu k)).h1t)
    (e_h2q : (view c').h2q = (view (s.cpu k)).h2q) (e_h2t : (view c').h2t = (view (s.cpu k)).h2t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK g' c') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨pre, post, hL, hnx', hpre, hlast⟩ := unl_shape h hc hh k hat
  have hup : unlPre (s.cpu k) := by unfold unlPre; unfold unlAt at hat ⊢; omega
  have hown := readsL_owns (h.loc k) (Or.inr (Or.inl ⟨Or.inl hup, rfl⟩))
  have hutm : (s.cpu k).l "ut" ∈ L ((s.cpu k).l "uq") := by rw [hL]; simp
  have hr := list_range hc hutm
  have hnd := hc.ls.nodup ((s.cpu k).l "uq")
  rw [hL] at hnd
  have hch := hc.ls.chain _ hr.1 hr.2
  rw [hL] at hch
  -- the other CPUs
  have hgw : ∀ w i, g' w i ≠ s.g w i → (w = "head" ∧ i = (s.cpu k).l "uq") ∨
      (w = "nxt" ∧ i = (s.cpu k).l "p" ∧ (s.cpu k).l "p" ≠ 0) := fun w i hne => by
    rcases hg with ⟨_, e⟩ | ⟨hp0, e⟩ <;> subst e
    · left; refine Classical.byContradiction fun hn => ?_; apply hne; simp only [Store.set_def]; rw [ite_eq_right (fun e => hn ⟨e.1, e.2⟩)]
    · right; refine Classical.byContradiction fun hn => ?_; apply hne; simp only [Store.set_def]; rw [ite_eq_right (fun e => hn ⟨e.1, e.2, hp0⟩)]
  have hp_mem : (s.cpu k).l "p" ≠ 0 → (s.cpu k).l "p" ∈ L ((s.cpu k).l "uq") := fun hp => by
    rcases nil_or_snoc pre with e | ⟨P, b, e⟩
    · exact absurd (hpre.1 e) hp
    · rw [hL, e, hlast b (by rw [e]; simp)]; simp
  have hother : ∀ c, c ≠ k → GlobOK g' (s.cpu c) := fun c _ => (h.glob c).frame (fun w i hr => by
    refine Classical.byContradiction fun hne => ?_
    rcases hgw w i hne with ⟨e, _⟩ | ⟨e, _⟩ <;> subst e <;> unfold readsG at hr <;>
      rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e | e, _⟩ <;> exact absurd e (by decide))
  have hho := hold_others h hc hh k (L' := eraseAt L ((s.cpu k).l "uq") (pre ++ post)) (g' := g') hown
    (fun q hq => eraseAt_ne hq) (fun c hck w i hr => by
      refine Classical.byContradiction fun hne => ?_
      rcases hgw w i hne with ⟨e, _⟩ | ⟨e, ei, hp0⟩
      · subst e; unfold readsH at hr
        rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> exact absurd e (by decide)
      · subst ei; exact node_unread h hc hh k hown (hp_mem hp0) c hck w (Or.inl e) hr)
  refine h.step_gen k c' g' _ hid hloc hglob hother ⟨?_, ?_, ?_⟩ ?_ hho
  · exact CL.unlink hc k hL hnx' hpre hlast htl0 hpv0 e_tl e_pv hg
  · have hcm := CM.unlink h hc k (v' := view c') hL hown hph hoff0 htrn0 hwq0 hlag0 e_ph e_phQ e_off e_trn e_lag
      e_lagJ e_wv e_wq e_kk
    have hgs : ∀ w i, w ≠ "head" → w ≠ "nxt" → g' w i = s.g w i := fun w i h1 h2 => by
      refine Classical.byContradiction fun hne => ?_
      rcases hgw w i hne with ⟨e, _⟩ | ⟨e, _⟩
      · exact h1 e
      · exact h2 e
    exact hcm.congr (fun i => hgs _ i (by decide) (by decide)) (fun i => hgs _ i (by decide) (by decide))
      (fun i => hgs _ i (by decide) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · have f := fun (f : View → Nat) (hf : f (view c') = f (view (s.cpu k))) =>
      fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := view c') f hf
    have hgs : ∀ w i, w ≠ "head" → w ≠ "nxt" → g' w i = s.g w i := fun w i h1 h2 => by
      refine Classical.byContradiction fun hne => ?_
      rcases hgw w i hne with ⟨e, _⟩ | ⟨e, _⟩
      · exact h1 e
      · exact h2 e
    exact hc.tx.congr (fun i => hgs _ i (by decide) (by decide)) (fun i => hgs _ i (by decide) (by decide))
      (f View.h1q e_h1q) (f View.h1t e_h1t) (f View.h2q e_h2q) (f View.h2t e_h2t)
  · -- k's holder clauses in the middle of its unlink
    have hmid : unlMid c' := by unfold unlMid; unfold unlAt at hpc ⊢; omega
    have nx_iff : (s.cpu k).l "nx" = 0 ↔ post = [] := by
      constructor
      · intro e0; cases post with
        | nil => rfl
        | cons y ys =>
          exfalso; simp at hnx'; rw [e0] at hnx'
          exact hch.mem_ne_zero (show y ∈ pre ++ (s.cpu k).l "ut" :: y :: ys by simp) hnx'.symm
      · intro e0; subst e0; simp at hnx'; exact hnx'
    have hgt : ∀ i, g' "tail" i = s.g "tail" i := fun i => by
      rcases hg with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e <;> exact set_ne (by decide) i
    have hgp : ∀ i, g' "prv" i = s.g "prv" i := fun i => by
      rcases hg with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e <;> exact set_ne (by decide) i
    have mv := mid_vac hpc
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_,
      fun _ hp0 => ?_, fun _ hp0 => ?_, fun _ hn0 => ?_, fun _ hn0 => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_,
      fun hp => by unfold unlAt at hpc; omega⟩
    · exact absurd hp mv.1
    · exact absurd hp mv.2.1
    · exact absurd hp mv.2.2.1
    · exact absurd hp mv.2.2.2.1
    · exact absurd hp mv.2.2.2.2.1
    · exact absurd hp mv.2.2.2.2.1
    · exact absurd hp mv.2.2.2.2.2.1
    rotate_right 3
    · exact absurd hp mv.2.2.2.2.2.2.1
    · exact absurd hp mv.2.2.2.2.2.2.2.1
    · exact absurd hp mv.2.2.2.2.2.2.2.2
    · rw [huq, hpp] at *; rw [hnx, eraseAt_self]
      have e0 := hpre.2 hp0; subst e0
      cases post with
      | nil => simp at hnx' ⊢; exact hnx'
      | cons y ys =>
        simp at hnx' ⊢
        have hy : y ≠ 0 := hch.mem_ne_zero (by simp)
        rw [hnx']; simp [hy]
    · rw [huq, hpp, eraseAt_self]
      rw [hpp] at hp0
      rcases nil_or_snoc pre with e | ⟨P, b, e⟩
      · exact absurd (hpre.1 e) hp0
      · rw [e, hlast b (by rw [e]; simp)]; simp
    · rw [huq, hpp, hut, eraseAt_self]
      rw [hnx] at hn0
      have hpost := nx_iff.1 hn0
      subst hpost
      refine ⟨?_, ?_⟩
      · simp only [List.append_nil]
        rcases nil_or_snoc pre with e | ⟨P, b, e⟩
        · rw [e]; exact (hpre.1 e).symm
        · rw [e, hlast b (by rw [e]; simp)]; simp
      · rw [hgt]
        have := hc.ls.tail _ hr.1 hr.2 (tl_ne_of_held h hc k (by omega) hown htl0)
        rw [this, hL]; simp
    · rw [huq, hpp, hut, hnx, eraseAt_self]
      rw [hnx] at hn0
      obtain ⟨y, ys, epost⟩ : ∃ y ys, post = y :: ys := by
        cases post with
        | nil => exact absurd (nx_iff.2 rfl) hn0
        | cons y ys => exact ⟨y, ys, rfl⟩
      subst epost
      simp at hnx'
      refine ⟨fun hp0 => ?_, ?_⟩
      · rcases nil_or_snoc pre with e | ⟨P, b, e⟩
        · exact absurd (hpre.1 e) hp0
        · rw [hnx', e, ← hlast b (by rw [e]; simp)]; exact ⟨P, ys, by simp⟩
      · rw [hgp, hnx']
        have hym : y ∈ L ((s.cpu k).l "uq") := by rw [hL]; simp
        exact hc.ls.prv _ _ _ ⟨pre, ys, by rw [hL]⟩ (pv_ne_of_held h hc hh k hown hym hpv0)

/-! ## Stores to a node on no list -/

/-- An enqueue's node before its link: the waiter's own thread, or the
mover's thread in transit. -/
theorem et_pre {s : Sys n} (h : Inv s) (c : Fin n) (he : enqPre (s.cpu c)) :
    ((s.cpu c).l "et" = c.val + 1 ∧ (view (s.cpu c)).ph = 1) ∨
    ((s.cpu c).l "et" = (view (s.cpu c)).off ∧ (view (s.cpu c)).off ≠ 0) := by
  have hl := h.loc c
  unfold enqPre enqAt at he
  by_cases hw : (s.cpu c).pc ≤ 81
  · left
    refine ⟨by rw [hl.eW2 (by omega), hl.wT (by omega), h.ids], ?_⟩
    unfold view; simp only [ph1, show (69 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 75) ∨ (s.cpu c).pc = 77 by omega, or_true,
      ite_true]
  · right
    have e : (view (s.cpu c)).off = (s.cpu c).l "et" := by
      rw [view_off_of (by unfold transit; omega), hl.uMb (by omega), hl.eM2 (by omega)]
    exact ⟨e.symm, by rw [e, hl.eM2 (by omega)]; exact hl.ncNZ (by omega)⟩

/-- Two CPUs' unlinked working nodes differ. -/
theorem work_ne {s : Sys n} {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    {c k : Fin n} (hck : c ≠ k) {x y : Nat}
    (hx : (x = c.val + 1 ∧ (view (s.cpu c)).ph = 1) ∨ (x = (view (s.cpu c)).off ∧ (view (s.cpu c)).off ≠ 0))
    (hy : (y = k.val + 1 ∧ (view (s.cpu k)).ph = 1) ∨ (y = (view (s.cpu k)).off ∧ (view (s.cpu k)).off ≠ 0)) :
    x ≠ y := by
  intro e; subst e
  have asleep : ∀ d : Fin n, (view (s.cpu d)).off ≠ 0 → ∀ w : Fin n, (view (s.cpu d)).off = w.val + 1 →
      (view (s.cpu w)).ph = 4 := fun d hd w ew => by
    obtain ⟨w', e1, e2, _⟩ := hc.th.pendSt d hd
    have : w' = w := Fin.ext (by omega)
    subst this; exact e2
  rcases hx with ⟨e1, p1⟩ | ⟨e1, p1⟩ <;> rcases hy with ⟨e2, p2⟩ | ⟨e2, p2⟩
  · exact hck (Fin.ext (by omega))
  · have := asleep k p2 c (by omega); omega
  · have := asleep c p1 k (by omega); omega
  · exact hck (hc.th.off_unique p2 (by omega))

/-- No other CPU's holder clauses read `nxt` or `prv` at `k`'s working
node, on no list. -/
theorem offnode_unread {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (hh : ∀ c, HoldOK s.g L (s.cpu c)) (k : Fin n) {x : Nat} (hx : ∀ q, x ∉ L q)
    (hxk : (x = k.val + 1 ∧ (view (s.cpu k)).ph = 1) ∨ (x = (view (s.cpu k)).off ∧ (view (s.cpu k)).off ≠ 0))
    (c : Fin n) (hck : c ≠ k) (w : String) (hw : w = "nxt" ∨ w = "prv") : ¬ readsH (s.cpu c) w x := by
  intro hr
  have hx0 : x ≠ 0 := by
    rcases hxk with ⟨e, _⟩ | ⟨e, h0⟩ <;> omega
  unfold readsH at hr
  rcases hw with rfl | rfl
  · rcases hr with ⟨_, ⟨e, hp | hp⟩ | ⟨e, hp⟩⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact work_ne hc hck (et_pre h c hp) hxk e.symm
    · exact hx _ (by rw [e]; exact mem_of_getLast? ((hh c).enqE hp).1)
    · exact hx _ (by rw [e]; exact (hh c).unlA hp)
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  · rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact work_ne hc hck (et_pre h c hp) hxk e.symm
    · exact hx _ (by rw [e]; exact (hh c).unlA hp)
    · have hnx : (s.cpu c).l "nx" ≠ 0 := fun e0 => by rw [e0] at e; exact hx0 e
      have := pv_on h hh c (by unfold view; simp [hp, hnx])
      have e2 : (view (s.cpu c)).pv = (s.cpu c).l "nx" := by unfold view; simp [hp]
      rw [e2] at this
      exact hx _ (by rw [e]; exact this.1)

/-- A store to `nxt` or `prv` of a node on no list, `k`'s view as it was. -/
theorem Inv.step_offnode {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (x v : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hw : w = "nxt" ∨ w = "prv") (hx : ∀ q, x ∉ L q)
    (hxk : (x = k.val + 1 ∧ (view (s.cpu k)).ph = 1) ∨ (x = (view (s.cpu k)).off ∧ (view (s.cpu k)).off ≠ 0))
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set w x v) c')
    (hhold : HoldOK (s.g.set w x v) L c') (hv : view c' = view (s.cpu k)) :
    Inv { s with g := s.g.set w x v, cpu := upd s.cpu k c' } := by
  have hother : ∀ c, c ≠ k → GlobOK (s.g.set w x v) (s.cpu c) := fun c _ => (h.glob c).frame (fun w' i hr => by
    rcases hw with rfl | rfl <;> unfold readsG at hr <;>
      rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e | e, _⟩ <;> subst e <;> exact set_ne (by decide) i)
  refine h.step_gen k c' _ L hid hloc hglob hother ?_ hhold (fun c hck => (hh c).frame (fun w' i hr => ?_))
  · rw [view_same hv]
    have hne : ∀ q a, a ∈ L q → a ≠ x := fun q a ha e => hx q (e ▸ ha)
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hm, ht⟩ := hc
    refine ⟨⟨fun q h1 h2 => ?_, a2, a3, a4, fun q h1 h2 hns => ?_, fun q a b hadj hns => ?_, fun q y hy hns => ?_⟩,
      ?_, ?_⟩
    · rw [set_ne (show "head" ≠ w by rcases hw with rfl | rfl <;> decide)]
      exact chain_congr (a1 q h1 h2) fun a ha => by
        rcases hw with rfl | rfl
        · simp [Store.set_def, hne q a ha]
        · exact set_ne (by decide) a
    · rw [set_ne (show "tail" ≠ w by rcases hw with rfl | rfl <;> decide)]; exact a5 q h1 h2 hns
    · have hb := hne q b (adj_mem hadj).2
      rcases hw with rfl | rfl
      · rw [set_ne (by decide)]; exact a6 q a b hadj hns
      · simp only [Store.set_def, true_and, hb, ite_false]; exact a6 q a b hadj hns
    · have hb := hne q y (List.mem_of_mem_head? hy)
      rcases hw with rfl | rfl
      · rw [set_ne (by decide)]; exact a7 q y hy hns
      · simp only [Store.set_def, true_and, hb, ite_false]; exact a7 q y hy hns
    · rcases hw with rfl | rfl <;>
        exact hm.congr (set_ne (by decide)) (set_ne (by decide)) (set_ne (by decide)) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · rcases hw with rfl | rfl <;>
        exact ht.congr (set_ne (by decide)) (set_ne (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl)
  · by_cases ew : w' = w ∧ i = x
    · obtain ⟨e1, e2⟩ := ew; subst e1 e2
      exact absurd hr (offnode_unread h hc hh k hx hxk c hck w' hw)
    · simp only [Store.set_def]; rw [ite_eq_right (fun e => ew ⟨e.1, e.2⟩)]

/-! ## The tail word and the back link -/

/-- The clause groups other than the lists' over a step that changes
only the list words and `k`'s `tl`/`pv`. -/
theorem cross_list_view {g g' : Store} {L : Nat → List Nat} {V : Fin n → View} {k : Fin n} {v' : View}
    (hm : CM g L V) (ht : CT g V)
    (hg : ∀ w i, w ≠ "head" → w ≠ "nxt" → w ≠ "tail" → w ≠ "prv" → g' w i = g w i)
    (e : v' = { V k with tl := v'.tl, pv := v'.pv }) :
    CM g' L (upd V k v') ∧ CT g' (upd V k v') := by
  have f := fun (f : View → Nat) (hf : f v' = f (V k)) => fld_upd (V := V) (k := k) f hf
  have hv : ∀ (f : View → Nat), (∀ x : View, f { x with tl := v'.tl, pv := v'.pv } = f x) → f v' = f (V k) :=
    fun f hf => by rw [e]; exact hf _
  exact ⟨hm.congr (hg _ · (by decide) (by decide) (by decide) (by decide))
      (hg _ · (by decide) (by decide) (by decide) (by decide)) (hg _ · (by decide) (by decide) (by decide) (by decide))
      (f View.ph (hv _ fun _ => rfl)) (f View.phQ (hv _ fun _ => rfl)) (f View.off (hv _ fun _ => rfl))
      (f View.trn (hv _ fun _ => rfl)) (f View.lag (hv _ fun _ => rfl)) (f View.lagJ (hv _ fun _ => rfl))
      (f View.wv (hv _ fun _ => rfl)) (f View.wq (hv _ fun _ => rfl)) (f View.kk (hv _ fun _ => rfl)),
    ht.congr (hg _ · (by decide) (by decide) (by decide) (by decide)) (hg _ · (by decide) (by decide) (by decide) (by decide))
      (f View.h1q (hv _ fun _ => rfl)) (f View.h1t (hv _ fun _ => rfl)) (f View.h2q (hv _ fun _ => rfl))
      (f View.h2t (hv _ fun _ => rfl))⟩

/-- The tail word of a lock whose tail `k` has let lag, stored with the
list's last node. -/
theorem Inv.step_tail {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (q v : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (htl : (view (s.cpu k)).tl = q) (hq : q ≠ 0) (hlast : (L q).getLastD 0 = v)
    (hv : view c' = { view (s.cpu k) with tl := 0 })
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "tail" q v) c')
    (hhold : HoldOK (s.g.set "tail" q v) L c') :
    Inv { s with g := s.g.set "tail" q v, cpu := upd s.cpu k c' } := by
  have hown := tl_owns (h.loc k) (by rw [htl]; exact hq)
  rw [htl] at hown
  have hother : ∀ c, c ≠ k → GlobOK (s.g.set "tail" q v) (s.cpu c) := fun c _ => (h.glob c).frame (fun w' i hr => by
    unfold readsG at hr
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e | e, _⟩ <;> subst e <;> exact set_ne (by decide) i)
  have hho : ∀ c, c ≠ k → HoldOK (s.g.set "tail" q v) L (s.cpu c) := fun c hck => (hh c).frame (fun w' i hr => by
    by_cases ew : w' = "tail" ∧ i = q
    · obtain ⟨e1, e2⟩ := ew; subst e1 e2
      exfalso
      unfold readsH at hr
      rcases hr with ⟨e, _⟩ | ⟨_, ⟨e, hp⟩ | ⟨e, hp⟩⟩ | ⟨e, _⟩
      · exact absurd e (by decide)
      · rcases hp with hp' | hp'
        rotate_left
        · exact hck (h.excl hc (by rw [e]; exact readsL_owns (h.loc c) (Or.inl ⟨hp', rfl⟩)) hown)
        · -- an enqueue before its link reads the tail of the lock it holds
          have ho : ownsQ (s.cpu c) ((s.cpu c).l "eq") := by
            have hl := h.loc c
            unfold enqPre enqAt at hp'
            by_cases hw : (s.cpu c).pc ≤ 81
            · rw [hl.eW1 (by omega)]
              exact Or.inl ⟨Or.inl (by unfold crit1; omega), by unfold lk1; simp only [show ¬ (163 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 305) by omega, ite_false]⟩
            · rw [hl.eM1 (by omega)]; exact mover_owns hl (by omega) (Or.inr rfl)
          exact hck (h.excl hc (by rw [e]; exact ho) hown)
      · exact hck (h.excl hc (by rw [e]; exact readsL_owns (h.loc c) (Or.inr (Or.inl ⟨Or.inr hp, rfl⟩))) hown)
      · exact absurd e (by decide)
    · simp only [Store.set_def]; rw [ite_eq_right (fun e => ew ⟨e.1, e.2⟩)])
  refine h.step_gen k c' _ L hid hloc hglob hother ?_ hhold hho
  obtain ⟨cm, ct⟩ := cross_list_view (g' := s.g.set "tail" q v) (k := k) (v' := view c') hc.th hc.tx
    (fun w i _ _ h3 _ => set_ne h3 i) (by rw [hv])
  refine ⟨?_, cm, ct⟩
  have tlk := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := view c') View.tl
  have pvk := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := view c') View.pv
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hc.ls
  have hN : Nxt (s.g.set "tail" q v) = Nxt s.g := by funext a b; simp [Nxt, Store.set_def]
  refine ⟨fun q' h1 h2 => by rw [set_ne (show "head" ≠ "tail" by decide), hN]; exact a1 q' h1 h2,
    a2, a3, a4, fun q' h1 h2 hns => ?_, fun q' a b hadj hns => ?_, fun q' x hx hns => ?_⟩
  · by_cases e : q' = q
    · subst e; simp only [Store.set_def, and_self, ite_true]; exact hlast.symm
    · simp only [Store.set_def, true_and, e, ite_false]
      refine a5 q' h1 h2 fun c => ?_
      by_cases e2 : c = k
      · subst e2; rw [htl]; exact fun e' => e e'.symm
      · have := hns c; rw [tlk] at this; simpa [e2] using this
  · rw [set_ne (by decide)]
    refine a6 q' a b hadj fun c => ?_
    have := hns c; rw [pvk] at this
    by_cases e2 : c = k
    · subst e2; simp only [ite_true] at this; rw [hv] at this; exact this
    · simpa [e2] using this
  · rw [set_ne (by decide)]
    refine a7 q' x hx fun c => ?_
    have := hns c; rw [pvk] at this
    by_cases e2 : c = k
    · subst e2; simp only [ite_true] at this; rw [hv] at this; exact this
    · simpa [e2] using this

theorem adj_not_head {L : List Nat} {a b : Nat} (hnd : L.Nodup) (hh : L.head? = some b) : ¬ Adj L a b := by
  intro h
  cases L with
  | nil => simp at hh
  | cons x L' =>
    simp at hh; subst hh
    have hn := (List.nodup_cons.1 hnd).1
    rcases (adj_cons_iff).1 h with ⟨_, e⟩ | h'
    · exact hn (List.mem_of_mem_head? e)
    · exact hn (adj_mem h').2

theorem adj_unique_left {L : List Nat} {a a' b : Nat} (hnd : L.Nodup) (h1 : Adj L a b) (h2 : Adj L a' b) :
    a = a' := by
  induction L with
  | nil => obtain ⟨P, Q, e⟩ := h1; simp at e
  | cons x L' ih =>
    have hnd' := (List.nodup_cons.1 hnd).2
    rcases (adj_cons_iff).1 h1 with ⟨e1, e2⟩ | h1' <;> rcases (adj_cons_iff).1 h2 with ⟨e3, e4⟩ | h2'
    · rw [e1, e3]
    · exact absurd h2' (adj_not_head hnd' e2)
    · exact absurd h1' (adj_not_head hnd' e4)
    · exact ih hnd' h1' h2'

/-- The back link of the node after an unlinked one, stored with its new
predecessor. -/
theorem Inv.step_prvfix {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (b a uq : Nat)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hpv : (view (s.cpu k)).pv = b) (hown : ownsQ (s.cpu k) uq) (hbm : b ∈ L uq)
    (hpos : (a ≠ 0 → Adj (L uq) a b) ∧ (a = 0 → (L uq).head? = some b))
    (hv : view c' = { view (s.cpu k) with pv := 0 })
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "prv" b a) c')
    (hhold : HoldOK (s.g.set "prv" b a) L c') :
    Inv { s with g := s.g.set "prv" b a, cpu := upd s.cpu k c' } := by
  have hother : ∀ c, c ≠ k → GlobOK (s.g.set "prv" b a) (s.cpu c) := fun c _ => (h.glob c).frame (fun w' i hr => by
    unfold readsG at hr
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e | e, _⟩ <;> subst e <;> exact set_ne (by decide) i)
  have hho : ∀ c, c ≠ k → HoldOK (s.g.set "prv" b a) L (s.cpu c) := fun c hck => (hh c).frame (fun w' i hr => by
    by_cases ew : w' = "prv" ∧ i = b
    · obtain ⟨e1, e2⟩ := ew; subst e1 e2
      exact absurd hr (node_unread h hc hh k hown hbm c hck _ (Or.inr rfl))
    · simp only [Store.set_def]; rw [ite_eq_right (fun e => ew ⟨e.1, e.2⟩)])
  refine h.step_gen k c' _ L hid hloc hglob hother ?_ hhold hho
  obtain ⟨cm, ct⟩ := cross_list_view (g' := s.g.set "prv" b a) (k := k) (v' := view c') hc.th hc.tx
    (fun w i _ _ _ h4 => set_ne h4 i) (by rw [hv])
  refine ⟨?_, cm, ct⟩
  have tlk := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := view c') View.tl
  have pvk := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := view c') View.pv
  have hnd := hc.ls.nodup uq
  have old_ns : ∀ x, x ≠ b → (∀ c, (upd (fun c => view (s.cpu c)) k (view c') c).pv ≠ x) →
      ∀ c, (view (s.cpu c)).pv ≠ x := fun x hx hns c => by
    by_cases e2 : c = k
    · subst e2; rw [hpv]; exact fun e => hx e.symm
    · have := hns c; rw [pvk] at this; simpa [e2] using this
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hc.ls
  have hN : Nxt (s.g.set "prv" b a) = Nxt s.g := by funext x y; simp [Nxt, Store.set_def]
  refine ⟨fun q h1 h2 => by rw [set_ne (show "head" ≠ "prv" by decide), hN]; exact a1 q h1 h2, a2, a3, a4,
    fun q h1 h2 hns => ?_, fun q a' b' hadj hns => ?_, fun q x hx hns => ?_⟩
  · rw [set_ne (by decide)]
    exact a5 q h1 h2 fun c => by
      have := hns c; rw [tlk] at this
      by_cases e2 : c = k
      · subst e2; simp only [ite_true] at this; rw [hv] at this; exact this
      · simpa [e2] using this
  · by_cases e : b' = b
    · subst e
      have hq : q = uq := a4 _ _ _ (adj_mem hadj).2 hbm
      subst hq
      simp only [Store.set_def, and_self, ite_true]
      by_cases ha : a = 0
      · exact absurd hadj (adj_not_head hnd (hpos.2 ha))
      · exact adj_unique_left hnd (hpos.1 ha) hadj
    · simp only [Store.set_def, true_and, e, ite_false]
      exact a6 q a' b' hadj (old_ns b' e hns)
  · by_cases e : x = b
    · subst e
      have hq : q = uq := a4 _ _ _ (List.mem_of_mem_head? hx) hbm
      subst hq
      simp only [Store.set_def, and_self, ite_true]
      by_cases ha : a = 0
      · exact ha
      · exact absurd (hpos.1 ha) (adj_not_head hnd hx)
    · simp only [Store.set_def, true_and, e, ite_false]
      exact a7 q x hx (old_ns x e hns)

/-! ## The enqueue's link -/

theorem adj_snoc {L : List Nat} {x a b : Nat} (h : Adj (L ++ [x]) a b) :
    Adj L a b ∨ (L.getLast? = some a ∧ b = x) := by
  induction L with
  | nil => obtain ⟨P, Q, e⟩ := h; cases P with
    | nil => simp at e
    | cons _ P' => cases P' <;> simp at e
  | cons y L' ih =>
    rcases (adj_cons_iff).1 h with ⟨e1, e2⟩ | h'
    · subst e1
      cases L' with
      | nil => simp at e2; exact Or.inr ⟨rfl, e2.symm⟩
      | cons z zs => simp at e2; subst e2; exact Or.inl ⟨[], zs, rfl⟩
    · rcases ih h' with h1 | ⟨e1, e2⟩
      · exact Or.inl ((adj_cons_iff).2 (Or.inr h1))
      · right; refine ⟨?_, e2⟩
        cases L' with
        | nil => simp at e1
        | cons z zs => rw [List.getLast?_cons_cons]; exact e1

/-- The list clauses over an enqueue's link of `et` at the end of lock
`eq`'s list, whose last node is `tl` (0: the list is empty). -/
theorem CL.link {s : Sys n} {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) {v' : View} {g' : Store} {eq et tl : Nat}
    (hq : 1 ≤ eq ∧ eq ≤ NQ) (het : ∀ q, et ∉ L q) (het0 : et ≠ 0) (hnxt : s.g "nxt" et = 0)
    (hprv : s.g "prv" et = tl) (htl : (L eq).getLastD 0 = tl)
    (hk_tl : (view (s.cpu k)).tl = 0) (hk_pv : (view (s.cpu k)).pv = 0)
    (e_tl : v'.tl = eq)
    (hg : (tl = 0 ∧ g' = s.g.set "head" eq et) ∨ (tl ≠ 0 ∧ g' = s.g.set "nxt" tl et)) :
    CL g' (eraseAt L eq (L eq ++ [et])) (upd (fun c => view (s.cpu c)) k v') := by
  have hch := hc.ls.chain eq hq.1 hq.2
  have hnd := hc.ls.nodup eq
  have hg_tail : ∀ i, g' "tail" i = s.g "tail" i := fun i => by
    rcases hg with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e <;> exact set_ne (by decide) i
  have hg_prv : ∀ i, g' "prv" i = s.g "prv" i := fun i => by
    rcases hg with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e <;> exact set_ne (by decide) i
  have hlast : tl ≠ 0 → (L eq).getLast? = some tl := fun h0 => by
    rw [List.getLastD_eq_getLast?] at htl
    cases e : (L eq).getLast? with
    | none => rw [e] at htl; exact absurd htl.symm h0
    | some a => rw [e] at htl; simp at htl; rw [htl]
  have hempty : tl = 0 → L eq = [] := fun h0 => by
    rcases nil_or_snoc (L eq) with e | ⟨P, b, e⟩
    · exact e
    · exfalso
      have hb : b ∈ L eq := by rw [e]; simp
      rw [e, List.getLastD_eq_getLast?] at htl; simp at htl
      exact hch.mem_ne_zero hb (htl.trans h0)
  have tlk := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.tl
  have pvk := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.pv
  have pv_old : ∀ x, x ≠ 0 → (∀ c, (upd (fun c => view (s.cpu c)) k v' c).pv ≠ x) → ∀ c, (view (s.cpu c)).pv ≠ x :=
    fun x hx0 hns c => by
      by_cases e2 : c = k
      · subst e2; rw [hk_pv]; exact fun e => hx0 e.symm
      · have := hns c; rw [pvk] at this; simpa [e2] using this
  have sub : ∀ q x, x ∈ eraseAt L eq (L eq ++ [et]) q → x ∈ L q ∨ (q = eq ∧ x = et) := fun q x hx => by
    by_cases e : q = eq
    · subst e; rw [eraseAt_self] at hx; simp at hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨rfl, hx⟩
    · rw [eraseAt_ne e] at hx; exact Or.inl hx
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hc.ls
  refine ⟨fun q h1 h2 => ?_, fun q => ?_, fun q hq' => ?_, fun q q' τ hx hx' => ?_, fun q h1 h2 hns => ?_,
    fun q a b hadj hns => ?_, fun q x hx hns => ?_⟩
  · by_cases e : q = eq
    · subst e; rw [eraseAt_self]
      rcases hg with ⟨h0, eg⟩ | ⟨h0, eg⟩ <;> subst eg
      · rw [hempty h0]
        have : Nxt (s.g.set "head" q et) = Nxt s.g := by funext a b; simp [Nxt, Store.set_def]
        rw [this]; simp only [Store.set_def, and_self, ite_true, List.nil_append]
        exact .cons het0 hnxt .nil
      · simp only [set_ne (show "head" ≠ "nxt" by decide)]
        refine hch.append_last hnd (hlast h0) (fun x hx hxt b => ?_) (by unfold Nxt; simp [Store.set_def])
          het0 (by unfold Nxt; simp [Store.set_def, show et ≠ tl from fun e' => het q (e' ▸ mem_of_getLast? (hlast h0))]; exact hnxt)
        unfold Nxt; simp [Store.set_def, hxt]
    · rw [eraseAt_ne e]
      rcases hg with ⟨_, eg⟩ | ⟨h0, eg⟩ <;> subst eg
      · have : Nxt (s.g.set "head" eq et) = Nxt s.g := by funext a b; simp [Nxt, Store.set_def]
        rw [this]; simp only [Store.set_def, e, and_false, ite_false]; exact a1 q h1 h2
      · simp only [set_ne (show "head" ≠ "nxt" by decide)]
        refine chain_congr (a1 q h1 h2) fun a ha => ?_
        have hat : a ≠ tl := fun e' => by
          subst e'; exact e (a4 _ _ _ ha (mem_of_getLast? (hlast h0)))
        simp [Store.set_def, hat]
  · by_cases e : q = eq
    · subst e; rw [eraseAt_self, List.nodup_append]
      exact ⟨hnd, by simp, fun a ha b hb e' => by simp at hb; subst hb e'; exact het q ha⟩
    · rw [eraseAt_ne e]; exact a2 q
  · have hne : q ≠ eq := by omega
    rw [eraseAt_ne hne]; exact a3 q hq'
  · rcases sub q τ hx with h1 | ⟨e1, e2⟩ <;> rcases sub q' τ hx' with h2 | ⟨e3, e4⟩
    · exact a4 q q' τ h1 h2
    · subst e4; exact absurd h1 (het q)
    · subst e2; exact absurd h2 (het q')
    · rw [e1, e3]
  · rw [hg_tail]
    by_cases e : q = eq
    · subst e; exfalso; apply hns k; rw [tlk]; simp [e_tl]
    · rw [eraseAt_ne e]
      exact a5 q h1 h2 fun c => by
        by_cases e2 : c = k
        · subst e2; rw [hk_tl]; omega
        · have := hns c; rw [tlk] at this; simpa [e2] using this
  · rw [hg_prv]
    by_cases e : q = eq
    · subst e; rw [eraseAt_self] at hadj
      rcases adj_snoc hadj with h1 | ⟨e1, e2⟩
      · have hb0 : b ≠ 0 := hch.mem_ne_zero (adj_mem h1).2
        exact a6 q a b h1 (pv_old b hb0 hns)
      · subst e2; rw [hprv]
        rw [List.getLastD_eq_getLast?, e1] at htl; simp at htl; exact htl.symm
    · rw [eraseAt_ne e] at hadj
      have hm := (adj_mem hadj).2
      have hr2 := list_range hc hm
      exact a6 q a b hadj (pv_old b ((hc.ls.chain q hr2.1 hr2.2).mem_ne_zero hm) hns)
  · rw [hg_prv]
    by_cases e : q = eq
    · subst e; rw [eraseAt_self] at hx
      cases hle : L q with
      | nil =>
        rw [hle] at hx; simp at hx; subst hx; rw [hprv]
        rw [hle] at htl; simp at htl; exact htl.symm
      | cons y ys =>
        rw [hle] at hx; simp at hx
        have hy : (L q).head? = some x := by rw [hle, hx]; rfl
        exact a7 q x hy (pv_old x (hch.mem_ne_zero (by rw [hle, ← hx]; simp)) hns)
    · rw [eraseAt_ne e] at hx
      have hm := List.mem_of_mem_head? hx
      have hr2 := list_range hc hm
      exact a7 q x hx (pv_old x ((hc.ls.chain q hr2.1 hr2.2).mem_ne_zero hm) hns)

theorem mem_link {L : Nat → List Nat} {eq et q x : Nat} (hx : x ∈ eraseAt L eq (L eq ++ [et]) q) :
    x ∈ L q ∨ (q = eq ∧ x = et) := by
  by_cases e : q = eq
  · subst e; rw [eraseAt_self] at hx; simp at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨rfl, hx⟩
  · rw [eraseAt_ne e] at hx; exact Or.inl hx

theorem link_mem {L : Nat → List Nat} {eq et q x : Nat} (hx : x ∈ L q) : x ∈ eraseAt L eq (L eq ++ [et]) q := by
  by_cases e : q = eq
  · subst e; rw [eraseAt_self]; simp [hx]
  · rw [eraseAt_ne e]; exact hx

theorem link_self {L : Nat → List Nat} {eq et : Nat} : et ∈ eraseAt L eq (L eq ++ [et]) eq := by
  rw [eraseAt_self]; simp

/-- The thread clauses over the waiter's link of itself: phase 1 to 2,
on the list its lock index names. -/
theorem CM.link_wait {s : Sys n} {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) {v' : View} {eq : Nat}
    (hph : (view (s.cpu k)).ph = 1) (hsq : s.g "sqi" (k.val + 1) = eq) (hoff0 : (view (s.cpu k)).off = 0)
    (hwv : (view (s.cpu k)).wv = k.val + 1)
    (e_ph : v'.ph = 2) (e_phQ : v'.phQ = eq) (e_off : v'.off = 0) (e_trn : v'.trn = (view (s.cpu k)).trn)
    (e_lag : v'.lag = (view (s.cpu k)).lag) (e_lagJ : v'.lagJ = (view (s.cpu k)).lagJ)
    (e_kk : v'.kk = (view (s.cpu k)).kk) :
    CM s.g (eraseAt L eq (L eq ++ [k.val + 1])) (upd (fun c => view (s.cpu c)) k v') := by
  have hm := hc.th
  have hl0 := fun q => hm.not_mem (k := k) (by omega) q
  have ho0 := fun c => hm.not_off (k := k) (by omega) c
  have f := fun (f : View → Nat) (hf : f v' = f (view (s.cpu k))) =>
    fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := v') f hf
  have g_off := f View.off (by rw [e_off, hoff0]); have g_trn := f View.trn e_trn
  have g_lag := f View.lag e_lag; have g_lagJ := f View.lagJ e_lagJ; have g_kk := f View.kk e_kk
  have uph := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.ph
  have uphQ := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.phQ
  have uwv := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.wv
  have uwq := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.wq
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hm
  refine ⟨fun q τ hx => ?_, fun c q hc0 hx => ?_, fun c hc0 => ?_, by simpa only [g_off] using a4, fun q τ hx => ?_,
    fun τ hq => ?_, a7, by simpa only [g_trn] using a8, by simpa only [g_lag] using a9, fun c hl => ?_,
    fun c ho => ?_, fun w hw => ?_, fun τ h0 hcm hmk => ?_⟩
  · rcases mem_link hx with hx | ⟨e1, e2⟩
    · obtain ⟨w, e1, e2, e3, e4, e5⟩ := a1 q τ hx
      have ew : w ≠ k := fun e => by subst e; omega
      refine ⟨w, e1, ?_⟩
      simp only [uph, uphQ, ew, ite_false]; exact ⟨e2, e3, e4, e5⟩
    · subst e2
      refine ⟨k, rfl, ?_⟩
      rw [uph, uphQ]; simp only [ite_true]; rw [e_ph, e_phQ, e1]
      exact ⟨by decide, by decide, fun _ => rfl, fun h => absurd h (by decide)⟩
  · rw [g_off] at hc0 hx
    rcases mem_link hx with hx | ⟨_, e2⟩
    · exact a2 c q hc0 hx
    · exact ho0 c e2
  · rw [g_off] at hc0 ⊢
    obtain ⟨w, e1, e2, e3⟩ := a3 c hc0
    have ew : w ≠ k := fun e => by subst e; omega
    exact ⟨w, e1, by simp only [uph, ew, ite_false]; exact e2, e3⟩
  · rcases mem_link hx with hx | ⟨e1, e2⟩
    · simpa only [g_lag, g_lagJ] using a5 q τ hx
    · subst e1 e2; exact Or.inl hsq
  · by_cases e : τ = k.val + 1
    · subst e; rw [hsq]; exact Or.inl link_self
    · rcases a6 τ hq with h1 | ⟨c, e1, e2⟩
      · exact Or.inl (link_mem h1)
      · have hck : c ≠ k := fun e' => by subst e'; rw [hwv] at e1; exact e e1.symm
        exact Or.inr ⟨c, by simp only [uwv, hck, ite_false]; exact e1, by simp only [uwq, hck, ite_false]; exact e2⟩
  · rw [g_lag, g_lagJ] at *; exact link_mem (a10 c hl)
  · rw [g_off] at ho ⊢
    have hck : c ≠ k := fun e => by subst e; exact ho hoff0
    simp only [uwq, hck, ite_false]; exact a11 c ho
  · have ew : w ≠ k := fun e => by subst e; simp only [uph, ite_true, e_ph] at hw; omega
    simp only [uph, ew, ite_false] at hw ⊢
    rcases a12 w hw with ⟨b1, b2⟩ | b
    · refine Or.inl ⟨b1, ?_⟩
      rcases b2 with ⟨q, hq⟩ | ⟨c, hc'⟩
      · exact Or.inl ⟨q, link_mem hq⟩
      · exact Or.inr ⟨c, by rw [g_off]; exact hc'⟩
    · exact Or.inr b
  · have hcm' : (∃ q, τ ∈ L q) ∨ (∃ c, (view (s.cpu c)).trn = τ) ∨
        ∃ w : Fin n, w.val + 1 = τ ∧ (view (s.cpu w)).ph = 1 := by
      rcases hcm with ⟨q, hq⟩ | ⟨c, hc'⟩ | ⟨w, e1, e2⟩
      · rcases mem_link hq with hq | ⟨_, e2⟩
        · exact Or.inl ⟨q, hq⟩
        · exact Or.inr (Or.inr ⟨k, e2.symm, hph⟩)
      · exact Or.inr (Or.inl ⟨c, by rw [← g_trn c]; exact hc'⟩)
      · have ew : w ≠ k := fun e => by subst e; simp only [uph, ite_true, e_ph] at e2; omega
        exact Or.inr (Or.inr ⟨w, e1, by simp only [uph, ew, ite_false] at e2; exact e2⟩)
    obtain ⟨c, hc'⟩ := a13 τ h0 hcm' hmk
    exact ⟨c, by rw [g_kk]; exact hc'⟩

/-- The thread clauses over the mover's link of the thread it carries:
transit to lag, the thread on its new list, its index still the old
lock. -/
theorem CM.link_move {s : Sys n} {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (k : Fin n) {v' : View} {eq τ : Nat}
    (hoff : (view (s.cpu k)).off = τ) (htrn : (view (s.cpu k)).trn = τ) (hτ : τ ≠ 0)
    (hwv : (view (s.cpu k)).wv = τ) (hsq : s.g "sqi" τ = (view (s.cpu k)).wq) (hlag0 : (view (s.cpu k)).lag = 0)
    (e_ph : v'.ph = (view (s.cpu k)).ph) (e_phQ : v'.phQ = (view (s.cpu k)).phQ) (e_off : v'.off = 0)
    (e_trn : v'.trn = 0) (e_lag : v'.lag = τ) (e_lagJ : v'.lagJ = eq) (e_wv : v'.wv = τ)
    (e_wq : v'.wq = (view (s.cpu k)).wq) (e_kk : v'.kk = (view (s.cpu k)).kk) :
    CM s.g (eraseAt L eq (L eq ++ [τ])) (upd (fun c => view (s.cpu c)) k v') := by
  have hm := hc.th
  have hoffk : (view (s.cpu k)).off ≠ 0 := by rw [hoff]; exact hτ
  have hnot : ∀ q, τ ∉ L q := fun q => by rw [← hoff]; exact hm.offNot k q hoffk
  have offne : ∀ c, c ≠ k → (view (s.cpu c)).off ≠ τ := fun c hck e => by
    rw [← hoff] at e; exact hck (hm.off_unique hoffk e)
  obtain ⟨w0, ew0, hw04, hwst⟩ := hm.pendSt k hoffk
  rw [hoff] at ew0 hwst
  have f := fun (f : View → Nat) (hf : f v' = f (view (s.cpu k))) =>
    fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := v') f hf
  have g_ph := f View.ph e_ph; have g_phQ := f View.phQ e_phQ; have g_wv := f View.wv (by rw [e_wv, hwv])
  have g_wq := f View.wq e_wq; have g_kk := f View.kk e_kk
  have uoff := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.off
  have utrn := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.trn
  have ulag := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.lag
  have ulagJ := upd_f (V := fun c => view (s.cpu c)) (k := k) (v' := v') View.lagJ
  have hwq0 : (view (s.cpu k)).wq ≠ 0 := by
    intro e; rw [e] at hsq
    exact hm.trnSqi k (by rw [htrn]; exact hτ) (by rw [htrn]; exact hsq)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hm
  refine ⟨fun q τ' hx => ?_, fun c q hc0 hx => ?_, fun c hc0 => ?_, fun c c₂ hcc hc0 => ?_, fun q τ' hx => ?_,
    fun τ' hq => ?_, a7, fun c ht => ?_, fun c hl => ?_, fun c hl => ?_, fun c ho => ?_, fun w hw => ?_,
    fun τ' h0 hcm hmk => ?_⟩
  · simp only [g_ph, g_phQ]
    rcases mem_link hx with hx | ⟨e1, e2⟩
    · exact a1 q τ' hx
    · subst e2; exact ⟨w0, ew0, by omega, by omega, fun h' => by omega, fun _ => hwst⟩
  · rw [uoff] at hc0 hx
    by_cases e : c = k
    · simp [e, e_off] at hc0
    · simp only [e, ite_false] at hc0 hx
      rcases mem_link hx with hx | ⟨_, e2⟩
      · exact a2 c q hc0 hx
      · exact offne c e e2
  · rw [uoff] at hc0 ⊢
    by_cases e : c = k
    · simp [e, e_off] at hc0
    · simp only [e, ite_false] at hc0 ⊢
      obtain ⟨w, e1, e2, e3⟩ := a3 c hc0
      exact ⟨w, e1, by rw [g_ph]; exact e2, e3⟩
  · rw [uoff, uoff] at *
    by_cases e1 : c = k
    · simp [e1, e_off] at hc0
    · simp only [e1, ite_false] at hc0 ⊢
      by_cases e2 : c₂ = k
      · simp only [e2, ite_true, e_off]; exact hc0
      · simp only [e2, ite_false]; exact a4 c c₂ hcc hc0
  · rcases mem_link hx with hx | ⟨e1, e2⟩
    · rcases a5 q τ' hx with h1 | ⟨c, e3, e4⟩
      · exact Or.inl h1
      · have hck : c ≠ k := fun e => by subst e; rw [hlag0] at e3; exact (hc.ls.chain q (list_range hc hx).1 (list_range hc hx).2).mem_ne_zero hx e3.symm
        exact Or.inr ⟨c, by rw [ulag]; simp only [hck, ite_false]; exact e3, by rw [ulagJ]; simp only [hck, ite_false]; exact e4⟩
    · subst e1 e2; exact Or.inr ⟨k, by rw [ulag]; simp [e_lag], by rw [ulagJ]; simp [e_lagJ]⟩
  · rcases a6 τ' hq with h1 | ⟨c, e1, e2⟩
    · exact Or.inl (link_mem h1)
    · exact Or.inr ⟨c, by rw [g_wv]; exact e1, by rw [g_wq]; exact e2⟩
  · rw [utrn] at ht ⊢
    by_cases e : c = k
    · simp [e, e_trn] at ht
    · simp only [e, ite_false] at ht ⊢; exact a8 c ht
  · rw [ulag] at hl ⊢
    by_cases e : c = k
    · simp only [e, ite_true, e_lag] at hl ⊢; rw [hsq]; exact hwq0
    · simp only [e, ite_false] at hl ⊢; exact a9 c hl
  · rw [ulag, ulagJ] at *
    by_cases e : c = k
    · simp only [e, ite_true, e_lag, e_lagJ]; exact link_self
    · simp only [e, ite_false] at hl ⊢; exact link_mem (a10 c hl)
  · rw [uoff] at ho ⊢
    by_cases e : c = k
    · simp [e, e_off] at ho
    · simp only [e, ite_false] at ho ⊢; rw [g_wq]; exact a11 c ho
  · rw [g_ph] at hw
    rcases a12 w hw with ⟨b1, b2⟩ | b
    · refine Or.inl ⟨b1, ?_⟩
      by_cases ew : w.val + 1 = τ
      · exact Or.inl ⟨eq, by rw [ew]; exact link_self⟩
      · rcases b2 with ⟨q, hq⟩ | ⟨c, hc'⟩
        · exact Or.inl ⟨q, link_mem hq⟩
        · have hck : c ≠ k := fun e => by subst e; rw [hoff] at hc'; exact ew hc'.symm
          exact Or.inr ⟨c, by rw [uoff]; simp only [hck, ite_false]; exact hc'⟩
    · exact Or.inr ⟨by rw [g_ph]; exact b.1, b.2⟩
  · have hcm' : (∃ q, τ' ∈ L q) ∨ (∃ c, (view (s.cpu c)).trn = τ') ∨
        ∃ w : Fin n, w.val + 1 = τ' ∧ (view (s.cpu w)).ph = 1 := by
      rcases hcm with ⟨q, hq⟩ | ⟨c, hc'⟩ | ⟨w, e1, e2⟩
      · rcases mem_link hq with hq | ⟨_, e2⟩
        · exact Or.inl ⟨q, hq⟩
        · exact Or.inr (Or.inl ⟨k, by rw [htrn, e2]⟩)
      · rw [utrn] at hc'
        by_cases e : c = k
        · simp [e, e_trn] at hc'; exact absurd hc'.symm h0
        · simp only [e, ite_false] at hc'; exact Or.inr (Or.inl ⟨c, hc'⟩)
      · exact Or.inr (Or.inr ⟨w, e1, by rw [g_ph] at e2; exact e2⟩)
    obtain ⟨c, hc'⟩ := a13 τ' h0 hcm' hmk
    exact ⟨c, by rw [g_kk]; exact hc'⟩

/-- An enqueue holds the lock of the list it links onto. -/
theorem enq_owns {c : Cpu} (hl : LocOK c) (he : enqPre c ∨ enqPost c) : ownsQ c (c.l "eq") := by
  unfold enqPre enqPost enqAt at he
  by_cases hw : c.pc ≤ 81
  · rw [hl.eW1 (by omega)]
    exact Or.inl ⟨Or.inl (by unfold crit1; omega), by
      unfold lk1; simp only [show ¬ (163 ≤ c.pc ∧ c.pc ≤ 305) by omega, ite_false]⟩
  · rw [hl.eM1 (by omega)]; exact mover_owns hl (by omega) (Or.inr rfl)

theorem owns_range {c : Cpu} (hl : LocOK c) {q : Nat} (h : ownsQ c q) : 1 ≤ q ∧ q ≤ NQ := by
  rcases h with ⟨h1, e⟩ | ⟨h2, e⟩
  · rw [← e]; exact lk1_range hl (own1_held h1)
  · rw [← e]; exact hi_range hl (own2_held hl h2)

/-- The holder clauses a CPU just past its link does not have. -/
theorem post_vac {c : Cpu} (hpc : enqAt c 5 ∨ enqAt c 7) :
    ¬ enqPre c ∧ ¬ (enqAt c 2 ∨ enqAt c 3 ∨ enqAt c 4 ∨ enqAt c 6) ∧ ¬ (enqAt c 3 ∨ enqAt c 4 ∨ enqAt c 6) ∧
    ¬ unlPre c ∧ ¬ (unlAt c 2 ∨ unlAt c 3 ∨ unlAt c 5) ∧ ¬ unlMid c ∧ ¬ scanning c ∧
    ¬ (322 ≤ c.pc ∧ c.pc ≤ 325) := by
  unfold enqPre enqAt unlPre unlMid unlAt scanning at *
  omega

/-- The enqueue's link: `et` onto the end of lock `eq`'s list, at the head
of an empty list or after its last node `tl`. -/
theorem Inv.step_link {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c))
    (hat : enqAt (s.cpu k) 4 ∨ enqAt (s.cpu k) 6)
    (hg : ((s.cpu k).l "tl" = 0 ∧ g' = s.g.set "head" ((s.cpu k).l "eq") ((s.cpu k).l "et")) ∨
          ((s.cpu k).l "tl" ≠ 0 ∧ g' = s.g.set "nxt" ((s.cpu k).l "tl") ((s.cpu k).l "et")))
    (heq : c'.l "eq" = (s.cpu k).l "eq") (het : c'.l "et" = (s.cpu k).l "et") (htlv : c'.l "tl" = (s.cpu k).l "tl")
    (hpc : enqAt c' 5 ∨ enqAt c' 7)
    (hwl : c'.pc = 76 ∨ (78 ≤ c'.pc ∧ c'.pc ≤ 81) → c'.l "t" = c'.l "et" ∧ c'.l "i" = c'.l "eq")
    (hcm : CM s.g (eraseAt L ((s.cpu k).l "eq") (L ((s.cpu k).l "eq") ++ [(s.cpu k).l "et"]))
      (upd (fun c => view (s.cpu c)) k (view c')))
    (hk_tl : (view (s.cpu k)).tl = 0) (hk_pv : (view (s.cpu k)).pv = 0)
    (e_tl : (view c').tl = (s.cpu k).l "eq")
    (e_h1q : (view c').h1q = (view (s.cpu k)).h1q) (e_h1t : (view c').h1t = (view (s.cpu k)).h1t)
    (e_h2q : (view c').h2q = (view (s.cpu k)).h2q) (e_h2t : (view c').h2t = (view (s.cpu k)).h2t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK g' c') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hk := hh k
  have hpre : enqPre (s.cpu k) := by unfold enqPre; unfold enqAt at hat ⊢; omega
  have hown := enq_owns (h.loc k) (Or.inl hpre)
  have hq := owns_range (h.loc k) hown
  have hetn := enq_not_mem h hc k hpre
  have het0 : (s.cpu k).l "et" ≠ 0 := by
    rcases et_pre h k hpre with ⟨e, _⟩ | ⟨e, h0⟩ <;> omega
  have hnxt : s.g "nxt" ((s.cpu k).l "et") = 0 := hk.enqB hpre (by unfold enqAt at hat ⊢; omega)
  have hprv : s.g "prv" ((s.cpu k).l "et") = (s.cpu k).l "tl" := hk.enqD (by unfold enqAt at hat ⊢; omega)
  have htl : (L ((s.cpu k).l "eq")).getLastD 0 = (s.cpu k).l "tl" := by
    rw [hk.enqC (by unfold enqAt at hat ⊢; omega)]
    exact (hc.ls.tail _ hq.1 hq.2 (tl_ne_of_held h hc k (by omega) hown hk_tl)).symm
  have hlast : (s.cpu k).l "tl" ≠ 0 → (s.cpu k).l "tl" ∈ L ((s.cpu k).l "eq") := fun h0 => by
    rw [List.getLastD_eq_getLast?] at htl
    cases e : (L ((s.cpu k).l "eq")).getLast? with
    | none => rw [e] at htl; exact absurd htl.symm h0
    | some a => rw [e] at htl; simp at htl; rw [← htl]; exact mem_of_getLast? e
  have hgw : ∀ w i, g' w i ≠ s.g w i → (w = "head" ∧ i = (s.cpu k).l "eq") ∨
      (w = "nxt" ∧ i = (s.cpu k).l "tl" ∧ (s.cpu k).l "tl" ≠ 0) := fun w i hne => by
    rcases hg with ⟨_, e⟩ | ⟨h0, e⟩ <;> subst e
    · left; refine Classical.byContradiction fun hn => ?_; apply hne; simp only [Store.set_def]
      rw [ite_eq_right (fun e => hn ⟨e.1, e.2⟩)]
    · right; refine Classical.byContradiction fun hn => ?_; apply hne; simp only [Store.set_def]
      rw [ite_eq_right (fun e => hn ⟨e.1, e.2, h0⟩)]
  have hgs : ∀ w i, w ≠ "head" → w ≠ "nxt" → g' w i = s.g w i := fun w i h1 h2 =>
    Classical.byContradiction fun hne => by
      rcases hgw w i hne with ⟨e, _⟩ | ⟨e, _⟩
      · exact h1 e
      · exact h2 e
  have hother : ∀ c, c ≠ k → GlobOK g' (s.cpu c) := fun c _ => (h.glob c).frame (fun w i hr =>
    Classical.byContradiction fun hne => by
      rcases hgw w i hne with ⟨e, _⟩ | ⟨e, _⟩ <;> subst e <;> unfold readsG at hr <;>
        rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e | e, _⟩ <;> exact absurd e (by decide))
  have hho := hold_others h hc hh k (L' := eraseAt L ((s.cpu k).l "eq") (L ((s.cpu k).l "eq") ++ [(s.cpu k).l "et"]))
    (g' := g') hown (fun q hq' => eraseAt_ne hq') (fun c hck w i hr => Classical.byContradiction fun hne => by
      rcases hgw w i hne with ⟨e, _⟩ | ⟨e, ei, h0⟩
      · subst e; unfold readsH at hr
        rcases hr with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> exact absurd e (by decide)
      · subst ei; exact node_unread h hc hh k hown (hlast h0) c hck w (Or.inl e) hr)
  have f := fun (f : View → Nat) (hf : f (view c') = f (view (s.cpu k))) =>
    fld_upd (V := fun c => view (s.cpu c)) (k := k) (v' := view c') f hf
  refine h.step_gen k c' g' _ hid hloc hglob hother ⟨?_, ?_, ?_⟩ ?_ hho
  · exact CL.link hc k hq hetn het0 hnxt hprv htl hk_tl hk_pv e_tl hg
  · exact hcm.congr (fun i => hgs _ i (by decide) (by decide)) (fun i => hgs _ i (by decide) (by decide))
      (fun i => hgs _ i (by decide) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · exact hc.tx.congr (fun i => hgs _ i (by decide) (by decide)) (fun i => hgs _ i (by decide) (by decide))
      (f View.h1q e_h1q) (f View.h1t e_h1t) (f View.h2q e_h2q) (f View.h2t e_h2t)
  · have pv := post_vac hpc
    refine ⟨fun hp => absurd hp pv.1, fun hp => absurd hp pv.2.1, fun hp => absurd hp pv.2.2.1, fun _ => ?_,
      fun hp => absurd hp pv.2.2.2.1, fun hp => absurd hp pv.2.2.2.1, fun hp => absurd hp pv.2.2.2.2.1,
      fun hp => absurd hp pv.2.2.2.2.2.1, fun hp => absurd hp pv.2.2.2.2.2.1, fun hp => absurd hp pv.2.2.2.2.2.1,
      fun hp => absurd hp pv.2.2.2.2.2.1, fun hp => absurd hp pv.2.2.2.2.2.2.1, fun hp => absurd hp pv.2.2.2.2.2.2.2,
      fun hp => ?_, fun hp => by unfold enqAt at hpc; omega⟩
    · rw [heq, het, htlv, eraseAt_self]
      refine ⟨by simp, ?_, ?_⟩
      · rw [hgs _ _ (by decide) (by decide)]; exact (hk.enqC (by unfold enqAt at hat ⊢; omega)).symm
      · rcases hg with ⟨_, e⟩ | ⟨h0, e⟩ <;> subst e
        · rw [set_ne (by decide)]; exact hnxt
        · have : (s.cpu k).l "et" ≠ (s.cpu k).l "tl" := fun e' => hetn _ (e' ▸ hlast h0)
          simp [Store.set_def, this, hnxt]
    · obtain ⟨e1, e2⟩ := hwl hp
      rw [e1, e2, heq, het]; exact link_self

end Scheduler.Sleepq
