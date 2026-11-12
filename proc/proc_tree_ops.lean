-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.proc_tree_inv

/-!
# proc/proc_tree_ops.lean

What each body of the parentage tree does to the invariant of
proc/proc_tree_inv.lean: the memory a body ends with
(proc/proc_tree_run.lean) and the view its CPU has after the section,
against `TreeOK` before it. No program here, and no CPU but through
the views.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model
open VM.KvaRegion (Seg)
open Proc.Table (Nal seg_nil_inv seg_cons_inv)

/-! ## Lists through a link word -/

theorem lnk_seg_frame {g g' : Store} {link : String} {h m : Nat} {A : List Nat}
    (hs : Seg (Lnk g link) h A m) (he : ∀ a, a ∈ A → g' link a = g link a) :
    Seg (Lnk g' link) h A m :=
  hs.congr_on fun a ha b => by simp [Lnk, he a ha]

/-- The memory `unlink_ev` ends with takes `Z` out of the list. -/
theorem lnk_unlink {g : Store} {hd link : String} {H Z : Nat} {A B : List Nat} (hne : hd ≠ link)
    (hc : Chain (Lnk g link) (g hd H) (A ++ Z :: B)) (hnd : (A ++ Z :: B).Nodup) :
    Chain (Lnk (match A.getLast? with
        | none => g.set hd H (g link Z)
        | some P => g.set link P (g link Z)) link)
      ((match A.getLast? with
        | none => g.set hd H (g link Z)
        | some P => g.set link P (g link Z)) hd H) (A ++ B) := by
  obtain ⟨mid, hs, hz⟩ := hc.split
  obtain ⟨e, -, h', hr, hB⟩ := hz.cons_inv
  subst e
  have hr' : g link mid = h' := hr
  rcases List.eq_nil_or_concat A with rfl | ⟨A', P, rfl⟩
  · show Chain (Lnk (g.set hd H (g link mid)) link) ((g.set hd H (g link mid)) hd H) B
    have e1 : (g.set hd H (g link mid)) hd H = h' := by simp [hr']
    rw [e1]
    exact lnk_chain_frame hB fun a _ => by simp [hne.symm]
  · simp only [List.concat_eq_append] at hs hnd ⊢
    have hl : (A' ++ [P]).getLast? = some P := by simp
    simp only [hl]
    obtain ⟨hsA, hP0, hPZ⟩ := hs.unsnoc
    have hnd' : (A' ++ P :: mid :: B).Nodup := by simpa using hnd
    have hPA : ∀ a, a ∈ A' → a ≠ P := fun a ha e => by
      have := (List.nodup_append.1 hnd').2.2 a ha P List.mem_cons_self
      exact this e
    have hPB : ∀ a, a ∈ B → a ≠ P := fun a ha e => by
      have h2 := (List.nodup_append.1 hnd').2.1
      have := (List.nodup_cons.1 h2).1
      exact this (e ▸ List.mem_cons_of_mem _ ha)
    have e1 : (g.set link P (g link mid)) hd H = g hd H := by simp [hne]
    rw [e1]
    have s1 : Seg (Lnk (g.set link P (g link mid)) link) (g hd H) A' P :=
      lnk_seg_frame hsA fun a ha => by simp [hPA a ha]
    have s2 := s1.snoc hP0 (show Lnk (g.set link P (g link mid)) link P h' by simp [Lnk, hr'])
    exact s2.chain (lnk_chain_frame hB fun a ha => by simp [hPB a ha])

/-- A member of a list splits it. -/
theorem mem_split_seg {R : Nat → Nat → Prop} {h : Nat} {L : List Nat} (hc : Chain R h L)
    (hnd : L.Nodup) {z : Nat} (hz : z ∈ L) :
    ∃ A B, L = A ++ z :: B ∧ Seg R h A z ∧ (∀ a, a ∈ A → a ≠ z) ∧ (∀ a, a ∈ A → a ≠ 0) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hz
  obtain ⟨mid, hs, hm⟩ := hc.split
  obtain ⟨e, -, -⟩ := hm.cons_inv
  subst e
  refine ⟨A, B, rfl, hs, fun a ha e => ?_, fun a ha => hc.mem_ne_zero (List.mem_append_left _ ha)⟩
  exact (List.nodup_append.1 hnd).2.2 a ha mid List.mem_cons_self e

/-! ## Who owes -/

theorem owing_upd {n : Nat} (V : Fin n → View) (k : Fin n) (w : View) (p : Nat) :
    owing (upd V k w) p + (if (V k).owes = p then 1 else 0) =
      owing V p + (if w.owes = p then 1 else 0) :=
  vsum_upd V k w _

theorem owing_pos {n : Nat} (V : Fin n → View) (c : Fin n) : 1 ≤ owing V (V c).owes := by
  have := owing_upd V c { V c with owes := (V c).owes + 1 } (V c).owes
  simp only [ite_true] at this
  have e : ¬ ((V c).owes + 1 = (V c).owes) := by omega
  simp only [e, ite_false] at this
  omega

/-! ## The caller's group -/

/-- A CPU that runs a thread and has read its group: the thread is on
the group's list, and the group is live. -/
theorem TreeOK.run_group {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : TreeOK g V T)
    (k : Fin n) (hr : (V k).run ≠ 0) (hk : (V k).gk = true) :
    (V k).grp ∈ T ∧ (V k).grp ≠ 0 ∧ g "st" (V k).grp = 1 ∧ g "tgrp" (V k).run = (V k).grp ∧
      Alive g V (V k).run := by
  obtain ⟨a, b, d⟩ := h.tha.run k hr
  have hal : Alive g V (V k).run := ⟨hr, by omega, b⟩
  have hT := h.thr.home _ hal
  rw [d hk] at hT
  obtain ⟨L, -, -, hm, hn⟩ := h.thr.thr _ hT
  have hin : (V k).run ∈ L := (hm _).2 ⟨hal, d hk⟩
  have hlen : 1 ≤ L.length := List.length_pos_of_mem hin
  exact ⟨hT, h.tab.ch.mem_ne_zero hT, (h.thr.live _ hT).2 (by omega), d hk, hal⟩

/-! ## A thread counted: `proc_tree_thread_in` -/

theorem TreeOK.threadIn {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : TreeOK g V T)
    (k : Fin n) {p : Nat} (hp : p ∈ T) (hst : g "st" p = 1) (ho : (V k).owes = 0) :
    TreeOK ((g.set "nthr" p (g "nthr" p + 1)).set "npid" 0 (g "npid" 0 + 1))
      (upd V k { V k with owes := p }) T := by
  have hp0 : p ≠ 0 := h.tab.ch.mem_ne_zero hp
  have v2 := updV_keep V k { V k with owes := p } (·.tdead) rfl
  simp only at v2
  have hal : ∀ m, Alive ((g.set "nthr" p (g "nthr" p + 1)).set "npid" 0 (g "npid" 0 + 1))
      (upd V k { V k with owes := p }) m ↔ Alive g V m := fun m => Alive.congr (by simp) v2
  refine ⟨⟨?_, h.tab.nd, h.tab.rng, ?_, ?_⟩,
    h.fam.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ⟨?_, ?_, ?_, ?_⟩,
    h.hand.congr (by simp) (updV_keep V k _ (·.hand) rfl),
    h.tha.congr (by simp) (by simp) (by simp) (updV_keep V k _ (·.thand) rfl) v2
      (updV_keep V k _ (·.run) rfl) (fun c hk => by
        have a := updV_keep V k { V k with owes := p } (·.gk) rfl c
        have b := updV_keep V k { V k with owes := p } (·.grp) rfl c
        simp only at a b
        exact ⟨a ▸ hk, b⟩)⟩
  · have e : ((g.set "nthr" p (g "nthr" p + 1)).set "npid" 0 (g "npid" 0 + 1)) "all" 0 = g "all" 0 := by
      simp
    rw [e]; exact Table.chain_frame h.tab.ch fun a _ => by simp
  · intro q hq
    have := h.tab.pidle q hq
    simp only [Store.set_def]; simp; omega
  · intro q r hq hr; simpa using h.tab.pidinj q r hq hr
  · intro q hq
    obtain ⟨L, hc, hnd, hm, hn⟩ := h.thr.thr q hq
    refine ⟨L, ?_, hnd, fun m => ?_, ?_⟩
    · have e : ((g.set "nthr" p (g "nthr" p + 1)).set "npid" 0 (g "npid" 0 + 1)) "thr" q = g "thr" q := by
        simp
      rw [e]; exact lnk_chain_frame hc fun a _ => by simp
    · rw [hal]; simpa using hm m
    · have ow := owing_upd V k { V k with owes := p } q
      have hq0 : q ≠ 0 := h.tab.ch.mem_ne_zero hq
      have e0 : ¬ ((V k).owes = q) := by rw [ho]; exact fun e => hq0 e.symm
      simp only [e0, ite_false, Nat.add_zero] at ow
      by_cases e : q = p
      · subst e; simp only [ite_true] at ow; simp; omega
      · have e' : ¬ (p = q) := fun x => e x.symm
        simp only [e', ite_false, Nat.add_zero] at ow
        simp [e]; omega
  · intro q hq
    have := h.thr.live q hq
    by_cases e : q = p
    · subst e; simp [hst]
    · simpa [e] using this
  · intro m hm
    simpa using h.thr.home m ((hal m).1 hm)
  · intro c hc
    by_cases hck : c = k
    · subst hck; simpa using hp
    · rw [upd_ne _ _ _ _ hck] at hc ⊢; exact h.thr.owes c hc

/-! ## A thread listed: thread creation and `proc_tree_thread_join` -/

theorem TreeOK.join {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : TreeOK g V T)
    (k : Fin n) {p tj : Nat} (ho : (V k).owes = p) (hp0 : p ≠ 0) (ht : (V k).thand = tj)
    (ht0 : tj ≠ 0) (htn : tj ≤ NTHR) :
    TreeOK ((((g.set "tgrp" tj p).set "trun" tj 1).set "gnext" tj (g "thr" p)).set "thr" p tj)
      (upd V k { V k with owes := 0, thand := 0 }) T := by
  have hp : p ∈ T := ho ▸ h.thr.owes k (ho ▸ hp0)
  obtain ⟨t0, tu⟩ := h.tha.th0 k (ht ▸ ht0)
  rw [ht] at t0 tu
  have htd : ∀ c, (V c).tdead ≠ tj := fun c e => by
    have := h.tha.td2 c (e ▸ ht0); rw [e, t0] at this; cases this
  have hrun : ∀ c, (V c).run ≠ 0 → (V c).run ≠ tj := fun c hc e => by
    have := (h.tha.run c hc).1; rw [e, t0] at this; cases this
  have hnal : ∀ m, Alive g V m → m ≠ tj := fun m hm e => hm.2.1 (e ▸ t0)
  have v2 := updV_keep V k { V k with owes := 0, thand := 0 } (·.tdead) rfl
  have v3 := updV_keep V k { V k with owes := 0, thand := 0 } (·.run) rfl
  have v4 := updV_keep V k { V k with owes := 0, thand := 0 } (·.gk) rfl
  have v5 := updV_keep V k { V k with owes := 0, thand := 0 } (·.grp) rfl
  simp only at v2 v3 v4 v5
  have hal : ∀ m, Alive ((((g.set "tgrp" tj p).set "trun" tj 1).set "gnext" tj (g "thr" p)).set "thr" p tj)
      (upd V k { V k with owes := 0, thand := 0 }) m ↔ (m = tj ∨ Alive g V m) := by
    intro m
    constructor
    · rintro ⟨a, b, c⟩
      by_cases e : m = tj
      · exact Or.inl e
      · exact Or.inr ⟨a, by simpa [e] using b, fun c' => by have := c c'; rwa [v2] at this⟩
    · rintro (e | ⟨a, b, c⟩)
      · subst e; exact ⟨ht0, by simp, fun c' => by rw [v2]; exact htd c'⟩
      · have e : m ≠ tj := fun e => b (e ▸ t0)
        exact ⟨a, by simpa [e] using b, fun c' => by rw [v2]; exact c c'⟩
  refine ⟨h.tab.congr (by simp) (by simp) (by simp) (by simp),
    h.fam.congr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ⟨?_, ?_, ?_, ?_⟩,
    h.hand.congr (by simp) (updV_keep V k _ (·.hand) rfl), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q hq
    obtain ⟨L, hc, hnd, hm, hn⟩ := h.thr.thr q hq
    have hq0 : q ≠ 0 := h.tab.ch.mem_ne_zero hq
    have hLt : ∀ a, a ∈ L → a ≠ tj := fun a ha => hnal a ((hm a).1 ha).1
    have ow := owing_upd V k { V k with owes := 0, thand := 0 } q
    have e0 : ¬ (0 = q) := fun e => hq0 e.symm
    simp only [e0, ite_false, Nat.add_zero] at ow
    by_cases e : q = p
    · subst e
      simp only [ho, ite_true] at ow
      refine ⟨tj :: L, ?_, List.nodup_cons.2 ⟨fun hin => hLt tj hin rfl, hnd⟩, fun m => ?_, ?_⟩
      · have e1 : ((((g.set "tgrp" tj q).set "trun" tj 1).set "gnext" tj (g "thr" q)).set "thr" q tj)
            "thr" q = tj := by simp
        rw [e1]
        exact .cons ht0 (by simp [Lnk]) (lnk_chain_frame hc fun a ha => by simp [hLt a ha])
      · rw [hal]
        by_cases em : m = tj
        · simp [em]
        · simp [em, hm m]
      · simp; omega
    · have e' : ¬ (p = q) := fun x => e x.symm
      simp only [ho, e', ite_false, Nat.add_zero] at ow
      refine ⟨L, ?_, hnd, fun m => ?_, ?_⟩
      · have e1 : ((((g.set "tgrp" tj p).set "trun" tj 1).set "gnext" tj (g "thr" p)).set "thr" p tj)
            "thr" q = g "thr" q := by simp [e]
        rw [e1]
        exact lnk_chain_frame hc fun a ha => by simp [hLt a ha]
      · rw [hal]
        by_cases em : m = tj
        · subst em
          simp only [true_or, true_and]
          constructor
          · intro hin; exact absurd rfl (hLt m hin)
          · intro hx; simp at hx; exact absurd hx e'
        · simp [em, hm m]
      · simp; omega
  · intro q hq; simpa using h.thr.live q hq
  · intro m hm
    rcases (hal m).1 hm with e | ha
    · subst e; simpa using hp
    · have e : m ≠ tj := hnal m ha
      simpa [e] using h.thr.home m ha
  · intro c hc
    by_cases hck : c = k
    · subst hck; simp at hc
    · rw [upd_ne _ _ _ _ hck] at hc ⊢; exact h.thr.owes c hc
  · intro m hm
    by_cases e : m = tj
    · subst e; simpa using tu
    · simpa using h.tha.tused m (by simpa [e] using hm)
  · intro c hc
    by_cases hck : c = k
    · subst hck; simp at hc
    · rw [upd_ne _ _ _ _ hck] at hc ⊢
      have := h.tha.th0 c hc
      have e : (V c).thand ≠ tj := fun e => hck (h.tha.thinj c k (e.trans ht.symm) hc)
      exact ⟨by simpa [e] using this.1, by simpa using this.2⟩
  · intro c c' hcc hc
    by_cases hck : c = k
    · subst hck; simp at hc
    · by_cases hck' : c' = k
      · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc; exact absurd hcc hc
      · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
        exact h.tha.thinj c c' hcc hc
  · intro c; rw [v2]; intro hc
    simpa [htd c] using h.tha.td2 c hc
  · intro c c'; rw [v2, v2]; exact h.tha.tdinj c c'
  · intro c; rw [v3]; intro hc
    obtain ⟨x, y, z⟩ := h.tha.run c hc
    have e := hrun c hc
    exact ⟨by simpa [e] using x, fun c' => by rw [v2]; exact y c', by rw [v4, v5]; simpa [e] using z⟩
  · intro c c'; rw [v3, v3]; exact h.tha.rinj c c'
  · intro m hm
    by_cases e : m = tj
    · rw [e]; exact htn
    · exact h.tha.rng m (by simpa [e] using hm)

/-! ## A thread off its list: `proc_tree_thread_out` and `proc_tree_thread_leave` -/

/-- The memory `leave_ev` ends with. -/
def leaveMem (g : Store) (p th : Nat) (A : List Nat) : Store :=
  (match A.getLast? with
    | none => g.set "thr" p (g "gnext" th)
    | some P => g.set "gnext" P (g "gnext" th)).set "gnext" th 0

theorem leaveMem_other (g : Store) (p th : Nat) (A : List Nat) (x : String) (i : Nat)
    (h1 : x ≠ "thr") (h2 : x ≠ "gnext") : leaveMem g p th A x i = g x i := by
  unfold leaveMem
  cases A.getLast? <;> simp [h1, h2]

theorem leaveMem_thr (g : Store) (p th : Nat) (A : List Nat) (q : Nat) (hq : q ≠ p) :
    leaveMem g p th A "thr" q = g "thr" q := by
  unfold leaveMem
  cases A.getLast? <;> simp [hq]

theorem leaveMem_gnext (g : Store) (p th : Nat) (A : List Nat) (a : Nat) (ha : a ≠ th)
    (hA : a ∉ A) : leaveMem g p th A "gnext" a = g "gnext" a := by
  unfold leaveMem
  rcases List.eq_nil_or_concat A with rfl | ⟨A', P, rfl⟩
  · simp [ha]
  · simp only [List.concat_eq_append] at hA ⊢
    have hl : (A' ++ [P]).getLast? = some P := by simp
    have e : a ≠ P := fun e => hA (by simp [e])
    simp [hl, ha, e]

theorem mem_drop_mid {A B : List Nat} {z : Nat} (hnd : (A ++ z :: B).Nodup) (m : Nat) :
    m ∈ A ++ B ↔ (m ∈ A ++ z :: B ∧ m ≠ z) := by
  have hzA : z ∉ A := fun hz => (List.nodup_append.1 hnd).2.2 z hz z List.mem_cons_self rfl
  have hzB : z ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (hm | hm)
    · exact ⟨Or.inl hm, fun e => hzA (e ▸ hm)⟩
    · exact ⟨Or.inr (Or.inr hm), fun e => hzB (e ▸ hm)⟩
  · rintro ⟨hm | hm | hm, hne⟩
    · exact Or.inl hm
    · exact absurd hm hne
    · exact Or.inr hm

/-- The thread a CPU runs comes off its group's list and the count:
every part but the group's state against its count, which the exit
that follows settles when the count is 0. -/
theorem TreeOK.leave {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : TreeOK g V T)
    (k : Fin n) {th p : Nat} (hr : (V k).run = th) (h0 : th ≠ 0) (hk : (V k).gk = true)
    (hg : (V k).grp = p) (htd0 : (V k).tdead = 0) :
    ∃ A B, Seg (Lnk g "gnext") (g "thr" p) A th ∧ (∀ a, a ∈ A → a ≠ th) ∧ (∀ a, a ∈ A → a ≠ 0) ∧
      A.length ≤ NTHR ∧ g "nthr" p = (A ++ B).length + 1 + owing V p ∧ p ∈ T ∧ g "st" p = 1 ∧
      TabOK (leaveMem (g.set "nthr" p (g "nthr" p - 1)) p th A) T ∧
      FamOK (leaveMem (g.set "nthr" p (g "nthr" p - 1)) p th A) T ∧
      RecOK (leaveMem (g.set "nthr" p (g "nthr" p - 1)) p th A)
        (upd V k { V k with run := 0, tdead := th }) T ∧
      ThandOK (leaveMem (g.set "nthr" p (g "nthr" p - 1)) p th A)
        (upd V k { V k with run := 0, tdead := th }) ∧
      ∀ gx : Store,
        (∀ x i, x ≠ "st" → gx x i = leaveMem (g.set "nthr" p (g "nthr" p - 1)) p th A x i) →
        (∀ q, q ≠ p → gx "st" q = g "st" q) → (gx "st" p = 1 ↔ g "nthr" p - 1 ≠ 0) →
        ThrOK gx (upd V k { V k with run := 0, tdead := th }) T := by
  obtain ⟨hpT, hp0, hst, htg, hal⟩ := h.run_group k (hr ▸ h0) hk
  rw [hg] at hpT hp0 hst htg
  rw [hr] at htg hal
  obtain ⟨t2, tnd, -⟩ := h.tha.run k (hr ▸ h0)
  rw [hr] at t2 tnd
  obtain ⟨L, hc, hnd, hm, hn⟩ := h.thr.thr p hpT
  have hin : th ∈ L := (hm th).2 ⟨hal, htg⟩
  obtain ⟨A, B, rfl, hseg, hAne, hA0⟩ := mem_split_seg hc hnd hin
  have hlen : (A ++ th :: B).length = (A ++ B).length + 1 := by simp; omega
  have hLn : (A ++ th :: B).length ≤ NTHR :=
    VM.KvaRegion.nodup_length_le NTHR _ hnd fun e he =>
      have ha := ((hm e).1 he).1
      ⟨Nat.pos_of_ne_zero ha.1, h.tha.rng e ha.2.1⟩
  have hAn : A.length ≤ NTHR := by simp at hLn; omega
  refine ⟨A, B, hseg, hAne, hA0, hAn, by omega, hpT, hst, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.tab.congr (by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
  · exact h.fam.congr (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
  · exact h.hand.congr (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (updV_keep V k _ (·.hand) rfl)
  · have v1 := updV_keep V k { V k with run := 0, tdead := th } (·.thand) rfl
    have v4 := updV_keep V k { V k with run := 0, tdead := th } (·.gk) rfl
    have v5 := updV_keep V k { V k with run := 0, tdead := th } (·.grp) rfl
    simp only at v1 v4 v5
    have hx : ThandOK g (upd V k { V k with run := 0, tdead := th }) := by
      refine ⟨h.tha.tused, ?_, ?_, ?_, ?_, ?_, ?_, h.tha.rng⟩
      · intro c; rw [v1]; exact h.tha.th0 c
      · intro c c'; rw [v1, v1]; exact h.tha.thinj c c'
      · intro c hc
        by_cases hck : c = k
        · subst hck; simpa using t2
        · rw [upd_ne _ _ _ _ hck] at hc ⊢; exact h.tha.td2 c hc
      · intro c c' hcc hc
        by_cases hck : c = k
        · by_cases hck' : c' = k
          · rw [hck, hck']
          · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hcc
            exact absurd hcc.symm (tnd c')
        · by_cases hck' : c' = k
          · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc
            exact absurd hcc (tnd c)
          · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
            exact h.tha.tdinj c c' hcc hc
      · intro c hc
        by_cases hck : c = k
        · subst hck; simp at hc
        · rw [upd_ne _ _ _ _ hck] at hc ⊢
          obtain ⟨x, y, z⟩ := h.tha.run c hc
          refine ⟨x, fun c' => ?_, z⟩
          by_cases hck' : c' = k
          · subst hck'; simp only [upd_same]
            exact fun e => hck (h.tha.rinj c c' (e.symm.trans hr.symm) hc)
          · rw [upd_ne _ _ _ _ hck']; exact y c'
      · intro c c' hcc hc
        by_cases hck : c = k
        · subst hck; simp at hc
        · by_cases hck' : c' = k
          · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc; exact absurd hcc hc
          · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
            exact h.tha.rinj c c' hcc hc
    exact hx.congr (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (fun a => by rw [leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]; simp)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ hk => ⟨hk, rfl⟩)
  · intro gx hgx hstq hstp
    have gm : ∀ x i, x ≠ "st" → x ≠ "thr" → x ≠ "gnext" → x ≠ "nthr" → gx x i = g x i :=
      fun x i a b c d => by
        rw [hgx x i a, leaveMem_other _ _ _ _ _ _ b c]; simp [d]
    have hal' : ∀ m, Alive gx (upd V k { V k with run := 0, tdead := th }) m ↔
        (Alive g V m ∧ m ≠ th) := by
      intro m
      unfold Alive
      rw [gm "trun" m (by decide) (by decide) (by decide) (by decide)]
      constructor
      · rintro ⟨a, b, c⟩
        have e : m ≠ th := fun e => by have := c k; simp at this; exact this e.symm
        refine ⟨⟨a, b, fun c' => ?_⟩, e⟩
        by_cases hck : c' = k
        · rw [hck, htd0]; exact fun e' => a e'.symm
        · have := c c'; rwa [upd_ne _ _ _ _ hck] at this
      · rintro ⟨⟨a, b, c⟩, e⟩
        refine ⟨a, b, fun c' => ?_⟩
        by_cases hck : c' = k
        · rw [hck]; simpa using fun e' : th = m => e e'.symm
        · rw [upd_ne _ _ _ _ hck]; exact c c'
    have eo := updV_keep V k { V k with run := 0, tdead := th } (·.owes) rfl
    simp only at eo
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      by_cases e : q = p
      · subst e
        refine ⟨A ++ B, ?_, ?_, fun m => ?_, ?_⟩
        · have c1 : Chain (Lnk (g.set "nthr" q (g "nthr" q - 1)) "gnext")
              ((g.set "nthr" q (g "nthr" q - 1)) "thr" q) (A ++ th :: B) := by
            have e1 : (g.set "nthr" q (g "nthr" q - 1)) "thr" q = g "thr" q := by simp
            rw [e1]; exact lnk_chain_frame hc fun a _ => by simp
          have c2 := lnk_unlink (hd := "thr") (link := "gnext") (by decide) c1 hnd
          have hthn : th ∉ A ++ B := fun hx => ((mem_drop_mid hnd th).1 hx).2 rfl
          have c3 : Chain (Lnk (leaveMem (g.set "nthr" q (g "nthr" q - 1)) q th A) "gnext")
              (leaveMem (g.set "nthr" q (g "nthr" q - 1)) q th A "thr" q) (A ++ B) := by
            unfold leaveMem
            have e2 : ∀ M : Store, (M.set "gnext" th 0) "thr" q = M "thr" q := fun M => by simp
            rw [e2]
            exact lnk_chain_frame c2 fun a ha => by
              have : a ≠ th := fun e => hthn (e ▸ ha)
              simp [this]
          rw [hgx "thr" q (by decide)]
          exact lnk_chain_frame c3 fun a _ => hgx "gnext" a (by decide)
        · have := List.nodup_append.1 hnd
          exact List.nodup_append.2 ⟨this.1, (List.nodup_cons.1 this.2.1).2,
            fun a ha b hb => this.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
        · rw [hal', gm "tgrp" m (by decide) (by decide) (by decide) (by decide), mem_drop_mid hnd m,
            hm m]
          constructor
          · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, c⟩, b⟩
          · rintro ⟨⟨a, c⟩, b⟩; exact ⟨⟨a, b⟩, c⟩
        · rw [hgx "nthr" q (by decide), leaveMem_other _ _ _ _ _ _ (by decide) (by decide),
            owing_congr eo]
          have hn' := hn
          rw [hlen] at hn'
          simp only [List.length_append] at hn' ⊢
          simp; omega
      · obtain ⟨Lq, hcq, hndq, hmq, hnq⟩ := h.thr.thr q hq
        have hdis : ∀ a, a ∈ Lq → a ≠ th ∧ a ∉ A := fun a ha => by
          have ta := ((hmq a).1 ha).2
          refine ⟨fun e' => e (by rw [← ta, e', htg]), fun hA => e ?_⟩
          have := ((hm a).1 (List.mem_append_left _ hA)).2
          rw [← ta, this]
        refine ⟨Lq, ?_, hndq, fun m => ?_, ?_⟩
        · rw [hgx "thr" q (by decide), leaveMem_thr _ _ _ _ _ e]
          have e1 : (g.set "nthr" p (g "nthr" p - 1)) "thr" q = g "thr" q := by simp
          rw [e1]
          exact lnk_chain_frame hcq fun a ha => by
            rw [hgx "gnext" a (by decide), leaveMem_gnext _ _ _ _ _ (hdis a ha).1 (hdis a ha).2]
            simp
        · rw [hal', gm "tgrp" m (by decide) (by decide) (by decide) (by decide), hmq m]
          constructor
          · rintro ⟨a, b⟩; exact ⟨⟨a, fun e' => e (by rw [← b, e', htg])⟩, b⟩
          · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
        · rw [hgx "nthr" q (by decide), leaveMem_other _ _ _ _ _ _ (by decide) (by decide),
            owing_congr eo]
          simpa [e] using hnq
    · intro q hq
      by_cases e : q = p
      · subst e
        rw [hgx "nthr" q (by decide), leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]
        simpa using hstp
      · rw [hstq q e, hgx "nthr" q (by decide), leaveMem_other _ _ _ _ _ _ (by decide) (by decide)]
        simpa [e] using h.thr.live q hq
    · intro m hm'
      rw [gm "tgrp" m (by decide) (by decide) (by decide) (by decide)]
      exact h.thr.home m ((hal' m).1 hm').1
    · intro c; rw [eo]; exact h.thr.owes c

/-! ## A group entered: `proc_tree_enter` -/

theorem em_other (g : Store) (P par : Nat) (x : String) (i : Nat)
    (hx : x ≠ "npid" ∧ x ≠ "pid" ∧ x ≠ "nall" ∧ x ≠ "all" ∧ x ≠ "st" ∧ x ≠ "nthr" ∧ x ≠ "thr" ∧
      x ≠ "kids" ∧ x ≠ "par" ∧ x ≠ "sib" ∧ x ≠ "initp") : enterMem g P par x i = g x i := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hx
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;>
    simp [h1, h2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]

theorem em_kids (g : Store) (P par : Nat) (hne : par ≠ P) (a : Nat) :
    enterMem g P par "kids" a = if a = P then 0 else if par ≠ 0 ∧ a = par then P else g "kids" a := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> by_cases h3 : a = P <;>
    by_cases h4 : a = par <;> simp [h1, h2, h3, h4, hne] <;> simp_all

theorem em_sib (g : Store) (P par : Nat) (hne : par ≠ P) (a : Nat) :
    enterMem g P par "sib" a = if a = P then (if par ≠ 0 then g "kids" par else 0) else g "sib" a := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> by_cases h3 : a = P <;>
    simp [h1, h2, h3, hne]

theorem em_st (g : Store) (P par : Nat) (a : Nat) :
    enterMem g P par "st" a = if a = P then 1 else g "st" a := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> by_cases h3 : a = P <;>
    simp [h1, h2, h3]
theorem em_initp (g : Store) (P par : Nat) :
    enterMem g P par "initp" 0 = if g "npid" 0 = 0 then P else g "initp" 0 := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> simp [h1, h2]
theorem em_all (g : Store) (P par : Nat) : enterMem g P par "all" 0 = P := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> simp [h1, h2]
theorem em_nall (g : Store) (P par : Nat) (a : Nat) :
    enterMem g P par "nall" a = if a = P then g "all" 0 else g "nall" a := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> by_cases h3 : a = P <;>
    simp [h1, h2, h3]

theorem em_pid (g : Store) (P par : Nat) (a : Nat) :
    enterMem g P par "pid" a = if a = P then g "npid" 0 + 1 else g "pid" a := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> by_cases h3 : a = P <;>
    simp [h1, h2, h3]

theorem em_npid (g : Store) (P par : Nat) :
    enterMem g P par "npid" 0 = g "npid" 0 + 1 := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;>
    simp [h1, h2]

theorem em_nthr (g : Store) (P par : Nat) (a : Nat) :
    enterMem g P par "nthr" a = if a = P then 1 else g "nthr" a := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> by_cases h3 : a = P <;>
    simp [h1, h2, h3]

theorem em_thr (g : Store) (P par : Nat) (a : Nat) :
    enterMem g P par "thr" a = if a = P then 0 else g "thr" a := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> by_cases h3 : a = P <;>
    simp [h1, h2, h3]

theorem em_par (g : Store) (P par : Nat) (a : Nat) :
    enterMem g P par "par" a = if a = P then par else g "par" a := by
  unfold enterMem
  by_cases h1 : par ≠ 0 <;> by_cases h2 : g "npid" 0 = 0 <;> by_cases h3 : a = P <;>
    simp [h1, h2, h3]

theorem owing_zero {n : Nat} (V : Fin n → View) (p : Nat) (h : ∀ c, (V c).owes ≠ p) :
    owing V p = 0 := by
  unfold owing vsum
  have : ∀ L : List (Fin n), (L.map (fun c => if (V c).owes = p then 1 else 0)).sum = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih => simp [h a, ih]
  exact this _

/-- A group in a CPU's hand goes on the table, live, with one thread
counted and none listed, under `par`; with no parent it is init, and
nothing was there before it. -/
theorem TreeOK.enter {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : TreeOK g V T)
    (k : Fin n) {P par : Nat} (hh : (V k).hand = P) (hP0 : P ≠ 0) (hPn : P ≤ Table.NPROC)
    (ho : (V k).owes = 0) (hpar : par ≠ 0 → par ∈ T ∧ g "st" par = 1)
    (hboot : par = 0 → g "npid" 0 = 0) :
    TreeOK (enterMem g P par) (upd V k { V k with hand := 0, owes := P }) (P :: T) := by
  have hPT : P ∉ T := hh ▸ h.hand.off k (hh ▸ hP0)
  have hne : par ≠ P := fun e => by
    have := (hpar (e ▸ hP0)).1; rw [e] at this; exact hPT this
  have hTne : ∀ a, a ∈ T → a ≠ P := fun a ha e => hPT (e ▸ ha)
  have hT0 : g "npid" 0 = 0 → T = [] := fun hn => by
    cases T with
    | nil => rfl
    | cons a T' => have := h.tab.pidle a List.mem_cons_self; omega
  have hpar0 : g "npid" 0 ≠ 0 → par ≠ 0 := fun hn e => hn (hboot e)
  have hparI : g "npid" 0 = 0 → par = 0 := fun hn => by
    cases hp : par with
    | zero => rfl
    | succ j => have := (hpar (by omega)).1; rw [hT0 hn] at this; cases this
  have v1 := updV_keep V k { V k with hand := 0, owes := P } (·.thand) rfl
  have v2 := updV_keep V k { V k with hand := 0, owes := P } (·.tdead) rfl
  have v3 := updV_keep V k { V k with hand := 0, owes := P } (·.run) rfl
  have v4 := updV_keep V k { V k with hand := 0, owes := P } (·.gk) rfl
  have v5 := updV_keep V k { V k with hand := 0, owes := P } (·.grp) rfl
  simp only at v1 v2 v3 v4 v5
  have hal : ∀ m, Alive (enterMem g P par) (upd V k { V k with hand := 0, owes := P }) m ↔
      Alive g V m := fun m => Alive.congr (by rw [em_other g P par "trun" m (by decide)]) v2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  -- the table
  · rw [em_all]
    exact .cons hP0 (show enterMem g P par "nall" P = g "all" 0 by rw [em_nall]; simp)
      (Table.chain_frame h.tab.ch fun a ha => by rw [em_nall]; simp [hTne a ha])
  · exact List.nodup_cons.2 ⟨hPT, h.tab.nd⟩
  · intro q hq
    rcases List.mem_cons.1 hq with e | hq
    · rw [e]; exact hPn
    · exact h.tab.rng q hq
  · intro q hq
    rw [em_pid, em_npid]
    rcases List.mem_cons.1 hq with e | hq
    · simp [e]
    · have := h.tab.pidle q hq
      simp [hTne q hq]; omega
  · intro q r hq hr
    rw [em_pid, em_pid]
    rcases List.mem_cons.1 hq with e | hq <;> rcases List.mem_cons.1 hr with e' | hr
    · intro _; rw [e, e']
    · have := h.tab.pidle r hr
      simp [e, hTne r hr]; omega
    · have := h.tab.pidle q hq
      simp [e', hTne q hq]; omega
    · simpa [hTne q hq, hTne r hr] using h.tab.pidinj q r hq hr
  -- states and the tree
  · intro q hq
    rw [em_st]
    rcases List.mem_cons.1 hq with e | hq
    · simp [e]
    · simpa [hTne q hq] using h.fam.st q hq
  · intro q hq
    rcases List.mem_cons.1 hq with e | hq
    · subst e
      refine ⟨[], by rw [em_kids _ _ _ hne]; simp; exact .nil, List.nodup_nil, fun c => ?_⟩
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hc, hp⟩
      rw [em_par] at hp
      rcases List.mem_cons.1 hc with e | hc
      · simp [e] at hp; exact hne hp
      · simp [hTne c hc] at hp
        have := (h.fam.par c hc (by rw [hp]; exact hP0)).1
        rw [hp] at this; exact hPT this
    · obtain ⟨K, hc, hnd, hm⟩ := h.fam.kids q hq
      have hKP : ∀ a, a ∈ K → a ≠ P := fun a ha => hTne a ((hm a).1 ha).1
      have hq0 : q ≠ 0 := h.tab.ch.mem_ne_zero hq
      by_cases e : q = par
      · subst e
        refine ⟨P :: K, ?_, List.nodup_cons.2 ⟨fun hin => hKP P hin rfl, hnd⟩, fun c => ?_⟩
        · rw [em_kids _ _ _ hne]
          simp only [hTne q hq, ite_false, hq0, ne_eq, not_false_eq_true, and_self, ite_true]
          exact .cons hP0 (show enterMem g P q "sib" P = g "kids" q by
              rw [em_sib _ _ _ hne]; simp [hq0])
            (lnk_chain_frame hc fun a ha => by rw [em_sib _ _ _ hne]; simp [hKP a ha])
        · rw [em_par]
          by_cases ec : c = P
          · simp [ec]
          · simp [ec, hm c]
      · refine ⟨K, ?_, hnd, fun c => ?_⟩
        · rw [em_kids _ _ _ hne]
          simp only [hTne q hq, ite_false, e, and_false]
          exact lnk_chain_frame hc fun a ha => by rw [em_sib _ _ _ hne]; simp [hKP a ha]
        · rw [em_par]
          by_cases ec : c = P
          · subst ec
            simp only [ite_true, List.mem_cons, true_or, true_and]
            constructor
            · intro hin; exact absurd rfl (hKP c hin)
            · intro e'; exact absurd e'.symm e
          · simp [ec, hm c]
  · intro c hc hp
    rcases List.mem_cons.1 hc with e | hc
    · subst e
      simp only [em_par, ite_true] at hp ⊢
      obtain ⟨hpT, hps⟩ := hpar hp
      have := h.tab.pidle par hpT
      rw [em_st, em_pid, em_pid]
      simp only [hne, ite_false, ite_true]
      exact ⟨List.mem_cons_of_mem _ hpT, hps, by omega⟩
    · have ec := hTne c hc
      simp only [em_par, ec, ite_false] at hp ⊢
      obtain ⟨x, y, z⟩ := h.fam.par c hc hp
      rw [em_st, em_pid, em_pid]
      simp only [hTne _ x, ec, ite_false]
      exact ⟨List.mem_cons_of_mem _ x, y, z⟩
  · intro z hz hs
    rw [em_st] at hs
    rw [em_par]
    rcases List.mem_cons.1 hz with e | hz
    · simp [e] at hs
    · simp only [hTne z hz, ite_false] at hs ⊢
      exact h.fam.zpar z hz hs
  · rw [em_initp]
    by_cases hn : g "npid" 0 = 0
    · simp only [hn, ite_true]
      intro _
      refine ⟨List.mem_cons_self, by rw [em_st]; simp, by rw [em_pid]; simp [hn],
        by rw [em_par]; simp [hparI hn], ?_⟩
      intro c hc hcp
      rw [hT0 hn] at hc
      simp at hc; exact absurd hc hcp
    · simp only [hn, ite_false]
      intro hi
      obtain ⟨a, b, c, d, e⟩ := h.fam.init1 hi
      have ei := hTne _ a
      refine ⟨List.mem_cons_of_mem _ a, by rw [em_st]; simp [ei, b], by rw [em_pid]; simp [ei, c],
        by rw [em_par]; simp [ei, d], ?_⟩
      intro x hx hxi
      rw [em_par]
      rcases List.mem_cons.1 hx with ex | hx
      · simp [ex]; exact hpar0 hn
      · simp only [hTne x hx, ite_false]; exact e x hx hxi
  · rw [em_initp]
    by_cases hn : g "npid" 0 = 0
    · simp only [hn, ite_true]; intro h0; exact absurd h0 hP0
    · simp only [hn, ite_false]
      intro hi q hq
      rw [em_pid, em_st]
      rcases List.mem_cons.1 hq with e | hq
      · simp [e, hn]
      · simpa [hTne q hq] using h.fam.init0 hi q hq
  -- the threads
  · intro q hq
    have ow := owing_upd V k { V k with hand := 0, owes := P } q
    rcases List.mem_cons.1 hq with e | hq
    · subst e
      refine ⟨[], by rw [em_thr]; simp; exact .nil, List.nodup_nil, fun m => ?_, ?_⟩
      · simp only [List.not_mem_nil, false_iff]
        rintro ⟨ha, ht⟩
        rw [hal] at ha
        rw [em_other g q par "tgrp" m (by decide)] at ht
        exact hPT (ht ▸ h.thr.home m ha)
      · have hz : owing V q = 0 := owing_zero V q fun c e => by
          have := h.thr.owes c (by rw [e]; exact hP0); rw [e] at this; exact hPT this
        have e0 : ¬ ((V k).owes = q) := by rw [ho]; exact fun e => hP0 e.symm
        simp only [e0, ite_false, Nat.add_zero, ite_true] at ow
        rw [em_nthr]; simp; omega
    · obtain ⟨L, hc, hnd, hm, hn⟩ := h.thr.thr q hq
      refine ⟨L, ?_, hnd, fun m => ?_, ?_⟩
      · rw [em_thr]; simp only [hTne q hq, ite_false]
        exact lnk_chain_frame hc fun a _ => em_other g P par "gnext" a (by decide)
      · rw [hal, em_other g P par "tgrp" m (by decide)]; exact hm m
      · have hq0 : q ≠ 0 := h.tab.ch.mem_ne_zero hq
        have e0 : ¬ ((V k).owes = q) := by rw [ho]; exact fun e => hq0 e.symm
        have e1 : ¬ (P = q) := fun e => hTne q hq e.symm
        simp only [e0, e1, ite_false, Nat.add_zero] at ow
        rw [em_nthr]; simp only [hTne q hq, ite_false]; omega
  · intro q hq
    rw [em_st, em_nthr]
    rcases List.mem_cons.1 hq with e | hq
    · simp [e]
    · simpa [hTne q hq] using h.thr.live q hq
  · intro m hm
    rw [em_other g P par "tgrp" m (by decide)]
    exact List.mem_cons_of_mem _ (h.thr.home m ((hal m).1 hm))
  · intro c hc
    by_cases hck : c = k
    · subst hck; simp
    · rw [upd_ne _ _ _ _ hck] at hc ⊢; exact List.mem_cons_of_mem _ (h.thr.owes c hc)
  -- the hands
  · intro c hc
    by_cases hck : c = k
    · subst hck; simp at hc
    · rw [upd_ne _ _ _ _ hck] at hc ⊢
      intro hin
      rcases List.mem_cons.1 hin with e | hin
      · exact hck (h.hand.hinj c k (e.trans hh.symm) hc)
      · exact h.hand.off c hc hin
  · intro q hq
    rw [em_other g P par "used" q (by decide)]
    rcases List.mem_cons.1 hq with e | hq
    · rw [e, ← hh]; exact h.hand.hused k (hh ▸ hP0)
    · exact h.hand.used q hq
  · intro c hc
    by_cases hck : c = k
    · subst hck; simp at hc
    · rw [upd_ne _ _ _ _ hck] at hc ⊢
      rw [em_other g P par "used" _ (by decide)]; exact h.hand.hused c hc
  · intro c c' hcc hc
    by_cases hck : c = k
    · subst hck; simp at hc
    · by_cases hck' : c' = k
      · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc; exact absurd hcc hc
      · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
        exact h.hand.hinj c c' hcc hc
  · exact h.tha.congr (fun a => em_other g P par "trun" a (by decide))
      (fun a => em_other g P par "tused" a (by decide))
      (fun a => em_other g P par "tgrp" a (by decide)) v1 v2 v3
      (fun c hk => ⟨by rw [← v4 c]; exact hk, v5 c⟩)

/-! ## A zombie off the table: `proc_tree_reap`, and the exit's removals -/

theorem tableOff_other (g : Store) (Z : Nat) (TA : List Nat) (x : String) (i : Nat)
    (h1 : x ≠ "all") (h2 : x ≠ "nall") : tableOff g Z TA x i = g x i := by
  unfold tableOff; cases TA.getLast? <;> simp [h1, h2]

theorem childOff_kids (g : Store) (P Z : Nat) (A : List Nat) (q : Nat) (hq : q ≠ P) :
    childOff g P Z A "kids" q = g "kids" q := by
  unfold childOff; cases A.getLast? <;> simp [hq]

theorem childOff_sib (g : Store) (P Z : Nat) (A : List Nat) (a : Nat) (hA : a ∉ A) :
    childOff g P Z A "sib" a = g "sib" a := by
  unfold childOff
  rcases List.eq_nil_or_concat A with rfl | ⟨A', Q, rfl⟩
  · simp
  · simp only [List.concat_eq_append] at hA ⊢
    have hl : (A' ++ [Q]).getLast? = some Q := by simp
    have e : a ≠ Q := fun e => hA (by simp [e])
    simp [hl, e]

theorem nodup_drop_mid {A B : List Nat} {z : Nat} (h : (A ++ z :: B).Nodup) : (A ++ B).Nodup := by
  have := List.nodup_append.1 h
  exact List.nodup_append.2 ⟨this.1, (List.nodup_cons.1 this.2.1).2,
    fun a ha b hb => this.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩

theorem mem_of_drop {A B : List Nat} {z m : Nat} (h : m ∈ A ++ B) : m ∈ A ++ z :: B := by
  rcases List.mem_append.1 h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem TabOK.drop {g : Store} {TA TB : List Nat} {z : Nat} (h : TabOK g (TA ++ z :: TB)) :
    TabOK (tableOff g z TA) (TA ++ TB) := by
  refine ⟨?_, nodup_drop_mid h.nd, fun p hp => h.rng p (mem_of_drop hp), ?_, ?_⟩
  · have := lnk_unlink (hd := "all") (link := "nall") (H := 0) (by decide) h.ch h.nd
    unfold tableOff
    exact this
  · intro p hp
    rw [tableOff_other _ _ _ _ _ (by decide) (by decide),
      tableOff_other _ _ _ _ _ (by decide) (by decide)]
    exact h.pidle p (mem_of_drop hp)
  · intro p q hp hq
    rw [tableOff_other _ _ _ _ _ (by decide) (by decide),
      tableOff_other _ _ _ _ _ (by decide) (by decide)]
    exact h.pidinj p q (mem_of_drop hp) (mem_of_drop hq)

/-- A zombie has no thread and no creator counting for one. -/
theorem ThrOK.zombie {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : ThrOK g V T)
    {z : Nat} (hz : z ∈ T) (hs : g "st" z = 2) :
    (∀ m, Alive g V m → g "tgrp" m ≠ z) ∧ ∀ c, (V c).owes ≠ z := by
  have hn : g "nthr" z = 0 := by
    cases hx : g "nthr" z with
    | zero => rfl
    | succ j => have := (h.live z hz).2 (by omega); omega
  obtain ⟨L, -, -, hm, hl⟩ := h.thr z hz
  constructor
  · intro m hm' e
    have : m ∈ L := (hm m).2 ⟨hm', e⟩
    have := List.length_pos_of_mem this
    omega
  · intro c e
    have := owing_pos V c
    rw [e] at this; omega

theorem ThrOK.drop {n : Nat} {g : Store} {V : Fin n → View} {TA TB : List Nat} {z : Nat}
    (h : ThrOK g V (TA ++ z :: TB)) (hnd : (TA ++ z :: TB).Nodup)
    (hs : g "st" z = 2) : ThrOK g V (TA ++ TB) := by
  obtain ⟨h1, h2⟩ := h.zombie (by simp) hs
  refine ⟨fun p hp => h.thr p (mem_of_drop hp), fun p hp => h.live p (mem_of_drop hp), ?_, ?_⟩
  · intro m hm; exact (mem_drop_mid hnd _).2 ⟨h.home m hm, h1 m hm⟩
  · intro c hc; exact (mem_drop_mid hnd _).2 ⟨h.owes c hc, h2 c⟩

theorem RecOK.drop_free {n : Nat} {g : Store} {V : Fin n → View} {TA TB : List Nat} {z : Nat}
    (h : RecOK g V (TA ++ z :: TB)) (hnd : (TA ++ z :: TB).Nodup) :
    RecOK (g.set "used" z 0) V (TA ++ TB) := by
  have hzT : z ∈ TA ++ z :: TB := by simp
  refine ⟨fun c hc hin => h.off c hc (mem_of_drop hin), ?_, ?_, h.hinj⟩
  · intro p hp
    have e : p ≠ z := ((mem_drop_mid hnd p).1 hp).2
    simp [e, h.used p (mem_of_drop hp)]
  · intro c hc
    have e : (V c).hand ≠ z := fun e => h.off c hc (e ▸ hzT)
    simp [e, h.hused c hc]

theorem RecOK.drop_hand {n : Nat} {g : Store} {V : Fin n → View} {TA TB : List Nat} {z : Nat}
    (h : RecOK g V (TA ++ z :: TB)) (hnd : (TA ++ z :: TB).Nodup) (k : Fin n) :
    RecOK g (upd V k { V k with hand := z }) (TA ++ TB) := by
  have hzT : z ∈ TA ++ z :: TB := by simp
  have key : ∀ d : Fin n, (V d).hand ≠ 0 → (V d).hand ≠ z := fun d hd e => h.off d hd (e ▸ hzT)
  refine ⟨?_, fun p hp => h.used p (mem_of_drop hp), ?_, ?_⟩
  · intro c hc
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact fun hin => ((mem_drop_mid hnd z).1 hin).2 rfl
    · rw [upd_ne _ _ _ _ hck] at hc ⊢; exact fun hin => h.off c hc (mem_of_drop hin)
  · intro c hc
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact h.used z hzT
    · rw [upd_ne _ _ _ _ hck] at hc ⊢; exact h.hused c hc
  · intro c c' hcc hc
    by_cases hck : c = k
    · by_cases hck' : c' = k
      · rw [hck, hck']
      · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hcc hc
        exact absurd hcc.symm (key c' (by rw [← hcc]; exact hc))
    · by_cases hck' : c' = k
      · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hcc hc
        exact absurd hcc (key c hc)
      · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hcc hc
        exact h.hinj c c' hcc hc

theorem ThandOK.hand {n : Nat} {g : Store} {V : Fin n → View} (h : ThandOK g V) (k : Fin n)
    (z : Nat) : ThandOK g (upd V k { V k with hand := z }) :=
  h.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (updV_keep V k _ (·.thand) rfl)
    (updV_keep V k _ (·.tdead) rfl) (updV_keep V k _ (·.run) rfl) (fun c hk => by
      have a := updV_keep V k { V k with hand := z } (·.gk) rfl c
      have b := updV_keep V k { V k with hand := z } (·.grp) rfl c
      simp only at a b
      exact ⟨a ▸ hk, b⟩)

theorem ThrOK.hand {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : ThrOK g V T)
    (k : Fin n) (z : Nat) : ThrOK g (upd V k { V k with hand := z }) T :=
  h.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Alive.congr Iff.rfl (updV_keep V k _ (·.tdead) rfl)) (updV_keep V k _ (·.owes) rfl)

/-- A zombie child `z` of `p` comes off `p`'s children and the table,
into the reaper's hand. -/
theorem TreeOK.reap {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} (h : TreeOK g V T)
    (k : Fin n) {p z : Nat} (hp : p ∈ T) (hzT : z ∈ T) (hzp : g "par" z = p) (hzs : g "st" z = 2) :
    ∃ A TA, Seg (Lnk g "sib") (g "kids" p) A z ∧ (∀ a, a ∈ A → a ≠ z) ∧ (∀ a, a ∈ A → a ≠ 0) ∧
      Seg (Nal g) (g "all" 0) TA z ∧ (∀ a, a ∈ TA → a ≠ z) ∧ (∀ a, a ∈ TA → a ≠ 0) ∧
      A.length ≤ Table.NPROC ∧ TA.length ≤ Table.NPROC ∧
      ∃ T', TreeOK (tableOff (childOff g p z A) z TA) (upd V k { V k with hand := z }) T' := by
  have hz0 : z ≠ 0 := h.tab.ch.mem_ne_zero hzT
  have hp0 : p ≠ 0 := h.tab.ch.mem_ne_zero hp
  have hps : g "st" p = 1 := by
    have := (h.fam.par z hzT (by rw [hzp]; exact hp0)).2.1; rwa [hzp] at this
  have hzp' : z ≠ p := fun e => by rw [e, hps] at hzs; cases hzs
  have hnopar : ∀ c, c ∈ T → g "par" c ≠ z := fun c hc e => by
    have := (h.fam.par c hc (by rw [e]; exact hz0)).2.1; rw [e, hzs] at this; cases this
  obtain ⟨K, hcK, hndK, hmK⟩ := h.fam.kids p hp
  have hzK : z ∈ K := (hmK z).2 ⟨hzT, hzp⟩
  obtain ⟨A, B, rfl, hsA, hAne, hA0⟩ := mem_split_seg hcK hndK hzK
  have hTnd := h.tab.nd
  have hch := h.tab.ch
  obtain ⟨TA, TB, rfl, hsT, hTne, hT0⟩ := mem_split_seg hch hTnd hzT
  have hAT : ∀ a, a ∈ A → a ∈ TA ++ z :: TB := fun a ha => ((hmK a).1 (List.mem_append_left _ ha)).1
  have hrng : ∀ e, e ∈ TA ++ z :: TB → 1 ≤ e ∧ e ≤ Table.NPROC := fun e he =>
    ⟨Nat.pos_of_ne_zero (hch.mem_ne_zero he), h.tab.rng e he⟩
  have hlenA : A.length ≤ Table.NPROC := by
    have := VM.KvaRegion.nodup_length_le Table.NPROC (A ++ z :: B) hndK
      fun e he => hrng e ((hmK e).1 he).1
    simp at this; omega
  have hlenT : TA.length ≤ Table.NPROC := by
    have := VM.KvaRegion.nodup_length_le Table.NPROC (TA ++ z :: TB) hTnd hrng
    simp at this; omega
  refine ⟨A, TA, hsA, hAne, hA0, hsT, hTne, hT0, hlenA, hlenT, TA ++ TB, ?_⟩
  have gA : ∀ x i, x ≠ "all" → x ≠ "nall" →
      tableOff (childOff g p z A) z TA x i = childOff g p z A x i :=
    fun x i a b => tableOff_other _ _ _ _ _ a b
  have gG : ∀ x i, x ≠ "all" → x ≠ "nall" → x ≠ "kids" → x ≠ "sib" →
      tableOff (childOff g p z A) z TA x i = g x i :=
    fun x i a b c d => by rw [gA x i a b, childOff_other _ _ _ _ _ _ c d]
  have hsub : ∀ m, m ∈ TA ++ TB → m ∈ TA ++ z :: TB := fun m => mem_of_drop
  have hnez : ∀ m, m ∈ TA ++ TB → m ≠ z := fun m hm => ((mem_drop_mid hTnd m).1 hm).2
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (h.tab.congr (g' := childOff g p z A) (childOff_other _ _ _ _ _ _ (by decide) (by decide))
      (fun _ => childOff_other _ _ _ _ _ _ (by decide) (by decide))
      (fun _ => childOff_other _ _ _ _ _ _ (by decide) (by decide))
      (childOff_other _ _ _ _ _ _ (by decide) (by decide))).drop
  · intro q hq
    rw [gG "st" q (by decide) (by decide) (by decide) (by decide)]
    exact h.fam.st q (hsub q hq)
  · intro q hq
    by_cases e : q = p
    · subst e
      refine ⟨A ++ B, ?_, nodup_drop_mid hndK, fun c => ?_⟩
      · have c2 := lnk_unlink (hd := "kids") (link := "sib") (by decide) hcK hndK
        rw [gA "kids" q (by decide) (by decide)]
        have c3 : Chain (Lnk (childOff g q z A) "sib") (childOff g q z A "kids" q) (A ++ B) := by
          unfold childOff; exact c2
        exact lnk_chain_frame c3 fun a _ => gA "sib" a (by decide) (by decide)
      · rw [gG "par" c (by decide) (by decide) (by decide) (by decide), mem_drop_mid hndK c, hmK c,
          mem_drop_mid hTnd c]
        constructor
        · rintro ⟨⟨a, b⟩, c'⟩; exact ⟨⟨a, c'⟩, b⟩
        · rintro ⟨⟨a, c'⟩, b⟩; exact ⟨⟨a, b⟩, c'⟩
    · obtain ⟨Kq, hcq, hndq, hmq⟩ := h.fam.kids q (hsub q hq)
      have hdis : ∀ a, a ∈ Kq → a ∉ A := fun a ha hA => e (by
        rw [← ((hmq a).1 ha).2, ((hmK a).1 (List.mem_append_left _ hA)).2])
      refine ⟨Kq, ?_, hndq, fun c => ?_⟩
      · rw [gA "kids" q (by decide) (by decide), childOff_kids _ _ _ _ _ e]
        exact lnk_chain_frame hcq fun a ha => by
          rw [gA "sib" a (by decide) (by decide), childOff_sib _ _ _ _ _ (hdis a ha)]
      · rw [gG "par" c (by decide) (by decide) (by decide) (by decide), hmq c, mem_drop_mid hTnd c]
        constructor
        · rintro ⟨a, b⟩; exact ⟨⟨a, fun e' => e (by rw [← b, e', hzp])⟩, b⟩
        · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
  · intro c hc
    simp only [gG "par" _ (by decide) (by decide) (by decide) (by decide),
      gG "st" _ (by decide) (by decide) (by decide) (by decide),
      gG "pid" _ (by decide) (by decide) (by decide) (by decide)]
    intro hpc
    obtain ⟨x, y, w⟩ := h.fam.par c (hsub c hc) hpc
    exact ⟨(mem_drop_mid hTnd _).2 ⟨x, hnopar c (hsub c hc)⟩, y, w⟩
  · intro c hc
    simp only [gG "par" _ (by decide) (by decide) (by decide) (by decide),
      gG "st" _ (by decide) (by decide) (by decide) (by decide)]
    exact h.fam.zpar c (hsub c hc)
  · simp only [gG "par" _ (by decide) (by decide) (by decide) (by decide),
      gG "st" _ (by decide) (by decide) (by decide) (by decide),
      gG "pid" _ (by decide) (by decide) (by decide) (by decide),
      gG "initp" _ (by decide) (by decide) (by decide) (by decide)]
    intro hi
    obtain ⟨a, b, c, d, e⟩ := h.fam.init1 hi
    refine ⟨(mem_drop_mid hTnd _).2 ⟨a, fun e' => by rw [e', hzs] at b; cases b⟩, b, c, d,
      fun x hx => e x (hsub x hx)⟩
  · simp only [gG "st" _ (by decide) (by decide) (by decide) (by decide),
      gG "pid" _ (by decide) (by decide) (by decide) (by decide),
      gG "initp" _ (by decide) (by decide) (by decide) (by decide)]
    intro hi q hq
    exact h.fam.init0 hi q (hsub q hq)
  · exact ((h.thr.drop hTnd hzs).hand k z).congr
      (fun a => gG "thr" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "gnext" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "nthr" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "st" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "tgrp" a (by decide) (by decide) (by decide) (by decide))
      (fun m => Alive.congr (by rw [gG "trun" m (by decide) (by decide) (by decide) (by decide)])
        (fun _ => rfl)) (fun _ => rfl)
  · exact (h.hand.drop_hand hTnd k).congr
      (fun a => gG "used" a (by decide) (by decide) (by decide) (by decide)) (fun _ => rfl)
  · exact (h.tha.hand k z).congr
      (fun a => gG "trun" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "tused" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "tgrp" a (by decide) (by decide) (by decide) (by decide))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ hk => ⟨hk, rfl⟩)

/-! ## The exit's loop

`proc_tree_exit(p)` runs when `p`'s last thread has come off its
list. Between its first store and its last the tree is not in order:
`p` is a zombie with children. `ExitOK` is what holds in between,
with `K2` the children not yet visited, from `cur`: everything of
`TreeOK` that does not mention them, and `initp` as it was read
(`ip`). -/

structure ExitOK {n : Nat} (g : Store) (V : Fin n → View) (T : List Nat) (p ip cur : Nat)
    (K2 : List Nat) : Prop where
  tab  : TabOK g T
  thr  : ThrOK g V T
  hand : RecOK g V T
  tha  : ThandOK g V
  pT   : p ∈ T
  pst  : g "st" p = 2
  ipe  : g "initp" 0 = ip
  st   : ∀ q, q ∈ T → g "st" q = 1 ∨ g "st" q = 2
  kids : ∀ q, q ∈ T → q ≠ p → ∃ K, Chain (Lnk g "sib") (g "kids" q) K ∧ K.Nodup ∧
           ∀ c, c ∈ K ↔ (c ∈ T ∧ g "par" c = q)
  rem  : Chain (Lnk g "sib") cur K2 ∧ K2.Nodup ∧ ∀ c, c ∈ K2 ↔ (c ∈ T ∧ g "par" c = p)
  kp   : g "kids" p = 0
  par  : ∀ c, c ∈ T → g "par" c ≠ 0 → g "par" c ≠ p →
           g "par" c ∈ T ∧ g "st" (g "par" c) = 1 ∧ g "pid" (g "par" c) < g "pid" c
  zpar : ∀ z, z ∈ T → z ≠ p → g "st" z = 2 → g "par" z ≠ 0
  i1   : ip ≠ 0 → ip ≠ p → ip ∈ T ∧ g "st" ip = 1 ∧ g "pid" ip = 1 ∧ g "par" ip = 0 ∧
           ∀ c, c ∈ T → c ≠ ip → g "par" c ≠ 0
  i0   : (ip = 0 ∨ ip = p) → ∀ q, q ∈ T → q ≠ p → ¬ (g "pid" q = 1 ∧ g "st" q = 1)
  pp   : g "par" p ≠ p

/-- After the exit's first stores: `p` a zombie, its children's list
taken. -/
theorem ExitOK.start {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} {p : Nat}
    (htab : TabOK g T) (hfam : FamOK g T) (hthr : ThrOK (g.set "st" p 2) V T) (hrec : RecOK g V T)
    (htha : ThandOK g V) (hp : p ∈ T) :
    ∃ K, K.length ≤ Table.NPROC ∧
      ExitOK ((g.set "st" p 2).set "kids" p 0) V T p (g "initp" 0) (g "kids" p) K := by
  obtain ⟨K, hcK, hndK, hmK⟩ := hfam.kids p hp
  have hp0 : p ≠ 0 := htab.ch.mem_ne_zero hp
  have hpp : g "par" p ≠ p := fun e => by
    have := (hfam.par p hp (by rw [e]; exact hp0)).2.2; rw [e] at this; omega
  have hlen : K.length ≤ Table.NPROC :=
    VM.KvaRegion.nodup_length_le Table.NPROC K hndK fun e he =>
      ⟨Nat.pos_of_ne_zero (htab.ch.mem_ne_zero ((hmK e).1 he).1), htab.rng e ((hmK e).1 he).1⟩
  refine ⟨K, hlen, htab.congr (by simp) (by simp) (by simp) (by simp),
    hthr.congr (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun m => Alive.congr (by simp) (fun _ => rfl)) (fun _ => rfl),
    hrec.congr (by simp) (fun _ => rfl),
    htha.congr (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ hk => ⟨hk, rfl⟩), hp, by simp, by simp, ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_, by simpa using hpp⟩
  · intro q hq
    by_cases e : q = p
    · simp [e]
    · simpa [e] using hfam.st q hq
  · intro q hq e
    obtain ⟨Kq, hc, hnd, hm⟩ := hfam.kids q hq
    refine ⟨Kq, ?_, hnd, fun c => by simpa using hm c⟩
    have e1 : ((g.set "st" p 2).set "kids" p 0) "kids" q = g "kids" q := by simp [e]
    rw [e1]; exact lnk_chain_frame hc fun a _ => by simp
  · exact ⟨lnk_chain_frame hcK fun a _ => by simp, hndK, fun c => by simpa using hmK c⟩
  · intro c hc h0 hne
    simp only [Store.set_def] at h0 hne ⊢
    simp at h0 hne ⊢
    obtain ⟨x, y, z⟩ := hfam.par c hc h0
    exact ⟨x, by simp [hne, y], z⟩
  · intro z hz e hs
    have : g "st" z = 2 := by simpa [e] using hs
    simpa using hfam.zpar z hz this
  · intro hi hip
    obtain ⟨a, b, c, d, e⟩ := hfam.init1 hi
    exact ⟨a, by simp [hip, b], by simpa using c, by simpa using d, fun x hx hxi => by
      simpa using e x hx hxi⟩
  · rintro hreg q hq hqp ⟨h1, h2⟩
    have h1' : g "pid" q = 1 := by simpa using h1
    have h2' : g "st" q = 1 := by simpa [hqp] using h2
    rcases hreg with hi | hi
    · exact hfam.init0 hi q hq ⟨h1', h2'⟩
    · have hi0 : g "initp" 0 ≠ 0 := by rw [hi]; exact hp0
      obtain ⟨a, -, c, -, -⟩ := hfam.init1 hi0
      exact hqp ((htab.pidinj q _ hq a (h1'.trans c.symm)).trans hi)

/-- A child goes to init. -/
theorem ExitOK.reparent {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} {p ip c : Nat}
    {K2 : List Nat} (h : ExitOK g V T p ip c (c :: K2)) (hip : ip ≠ 0) (hipp : ip ≠ p) :
    ExitOK (((g.set "par" c ip).set "sib" c (g "kids" ip)).set "kids" ip c) V T p ip (g "sib" c)
      K2 := by
  obtain ⟨hrc, hrnd, hrm⟩ := h.rem
  obtain ⟨-, hc0, nx, hnx, hcK2⟩ := hrc.cons_inv
  have hnx' : g "sib" c = nx := hnx
  obtain ⟨hcT, hcp⟩ := (hrm c).1 List.mem_cons_self
  have hcK : c ∉ K2 := (List.nodup_cons.1 hrnd).1
  have hp0 : p ≠ 0 := h.tab.ch.mem_ne_zero h.pT
  have hcp' : c ≠ p := fun e => h.pp (by rw [← e]; exact hcp ▸ (by rw [e]))
  obtain ⟨ipT, ipst, ippid, ippar, ipall⟩ := h.i1 hip hipp
  have hci : c ≠ ip := fun e => by rw [e, ippar] at hcp; exact hp0 hcp.symm
  have hK2 : ∀ a, a ∈ K2 → a ≠ c := fun a ha e => hcK (e ▸ ha)
  refine ⟨h.tab.congr (by simp) (by simp) (by simp) (by simp),
    h.thr.congr (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun m => Alive.congr (by simp) (fun _ => rfl)) (fun _ => rfl),
    h.hand.congr (by simp) (fun _ => rfl),
    h.tha.congr (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ hk => ⟨hk, rfl⟩), h.pT, by simpa using h.pst, by simpa using h.ipe,
    fun q hq => by simpa using h.st q hq, ?_, ?_, by simpa [hipp.symm] using h.kp, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq hqp
    obtain ⟨K, hc, hnd, hm⟩ := h.kids q hq hqp
    have hKc : ∀ a, a ∈ K → a ≠ c := fun a ha e => hqp (by rw [← ((hm a).1 ha).2, e, hcp])
    by_cases e : q = ip
    · subst e
      refine ⟨c :: K, ?_, List.nodup_cons.2 ⟨fun hin => hKc c hin rfl, hnd⟩, fun x => ?_⟩
      · have e1 : (((g.set "par" c q).set "sib" c (g "kids" q)).set "kids" q c) "kids" q = c := by
          simp
        rw [e1]
        exact .cons hc0 (by simp [Lnk]) (lnk_chain_frame hc fun a ha => by simp [hKc a ha])
      · by_cases ex : x = c
        · simp [ex, hcT]
        · simp [ex, hm x]
    · refine ⟨K, ?_, hnd, fun x => ?_⟩
      · have e1 : (((g.set "par" c ip).set "sib" c (g "kids" ip)).set "kids" ip c) "kids" q
            = g "kids" q := by simp [e]
        rw [e1]
        exact lnk_chain_frame hc fun a ha => by simp [hKc a ha]
      · by_cases ex : x = c
        · subst ex
          simp only [Store.set_def]; simp
          constructor
          · intro hin; exact absurd rfl (hKc x hin)
          · intro hx; exact absurd hx.2.symm e
        · simp [ex, hm x]
  · refine ⟨?_, (List.nodup_cons.1 hrnd).2, fun x => ?_⟩
    · rw [hnx']; exact lnk_chain_frame hcK2 fun a ha => by simp [hK2 a ha]
    · by_cases ex : x = c
      · subst ex
        have ep : (((g.set "par" x ip).set "sib" x (g "kids" ip)).set "kids" ip x) "par" x = ip := by
          simp
        rw [ep]
        exact ⟨fun hin => absurd hin hcK, fun hx => absurd hx.2 hipp⟩
      · have := hrm x
        simp only [List.mem_cons, ex, false_or] at this
        simp [ex, this]
  · intro x hx h0 hne
    by_cases ex : x = c
    · subst ex
      have hpidc := h.tab.pidle x hx
      have : g "pid" x ≠ 1 := fun e => hci (h.tab.pidinj x ip hx ipT (e.trans ippid.symm))
      simp only [Store.set_def]; simp
      exact ⟨ipT, ipst, by omega⟩
    · have h0' : g "par" x ≠ 0 := by simpa [ex] using h0
      have hne' : g "par" x ≠ p := by simpa [ex] using hne
      simpa [ex] using h.par x hx h0' hne'
  · intro z hz hzp hs
    by_cases ez : z = c
    · simp [ez, hip]
    · simpa [ez] using h.zpar z hz hzp (by simpa using hs)
  · intro _ _
    refine ⟨ipT, by simpa using ipst, by simpa using ippid, by simp [hci.symm, ippar], fun x hx hxi => ?_⟩
    by_cases ex : x = c
    · simp [ex, hip]
    · simpa [ex] using ipall x hx hxi
  · rintro (e | e)
    · exact absurd e hip
    · exact absurd e hipp
  · simpa [hcp'.symm] using h.pp

/-- A live child is left with no parent, init being gone. -/
theorem ExitOK.orphan_live {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} {p ip c : Nat}
    {K2 : List Nat} (h : ExitOK g V T p ip c (c :: K2)) (hreg : ip = 0 ∨ ip = p)
    (hlive : g "st" c ≠ 2) : ExitOK (g.set "par" c 0) V T p ip (g "sib" c) K2 := by
  obtain ⟨hrc, hrnd, hrm⟩ := h.rem
  obtain ⟨-, hc0, nx, hnx, hcK2⟩ := hrc.cons_inv
  have hnx' : g "sib" c = nx := hnx
  obtain ⟨hcT, hcp⟩ := (hrm c).1 List.mem_cons_self
  have hcK : c ∉ K2 := (List.nodup_cons.1 hrnd).1
  have hp0 : p ≠ 0 := h.tab.ch.mem_ne_zero h.pT
  have hcp' : c ≠ p := fun e => h.pp (by rw [← e]; exact hcp ▸ (by rw [e]))
  refine ⟨h.tab.congr (by simp) (by simp) (by simp) (by simp),
    h.thr.congr (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun m => Alive.congr (by simp) (fun _ => rfl)) (fun _ => rfl),
    h.hand.congr (by simp) (fun _ => rfl),
    h.tha.congr (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ hk => ⟨hk, rfl⟩), h.pT, by simpa using h.pst, by simpa using h.ipe,
    fun q hq => by simpa using h.st q hq, ?_, ?_, by simpa using h.kp, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq hqp
    obtain ⟨K, hc, hnd, hm⟩ := h.kids q hq hqp
    have hq0 : q ≠ 0 := h.tab.ch.mem_ne_zero hq
    have e1 : (g.set "par" c 0) "kids" q = g "kids" q := by simp
    refine ⟨K, by rw [e1]; exact lnk_chain_frame hc fun a _ => by simp, hnd, fun x => ?_⟩
    by_cases ex : x = c
    · subst ex
      simp only [Store.set_def]; simp
      constructor
      · intro hin; exact absurd (((hm x).1 hin).2.symm.trans hcp) hqp
      · intro hx; exact absurd hx.2.symm hq0
    · simp [ex, hm x]
  · refine ⟨?_, (List.nodup_cons.1 hrnd).2, fun x => ?_⟩
    · rw [hnx']; exact lnk_chain_frame hcK2 fun a _ => by simp
    · by_cases ex : x = c
      · subst ex
        simp only [Store.set_def]; simp
        constructor
        · intro hin; exact absurd hin hcK
        · intro hx; exact absurd hx.2.symm hp0
      · have := hrm x
        simp only [List.mem_cons, ex, false_or] at this
        simp [ex, this]
  · intro x hx h0 hne
    by_cases ex : x = c
    · simp [ex] at h0
    · have h0' : g "par" x ≠ 0 := by simpa [ex] using h0
      have hne' : g "par" x ≠ p := by simpa [ex] using hne
      simpa [ex] using h.par x hx h0' hne'
  · intro z hz hzp hs
    by_cases ez : z = c
    · subst ez; exact absurd (by simpa using hs) hlive
    · simpa [ez] using h.zpar z hz hzp (by simpa using hs)
  · intro h1 h2
    rcases hreg with e | e
    · exact absurd e h1
    · exact absurd e h2
  · intro hr q hq hqp; simpa using h.i0 hr q hq hqp
  · simpa [hcp'.symm] using h.pp

/-- A zombie child is left with no parent to reap it: off the table
and freed. -/
theorem ExitOK.orphan_zombie {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat} {p ip c : Nat}
    {K2 : List Nat} (h : ExitOK g V T p ip c (c :: K2)) (hreg : ip = 0 ∨ ip = p)
    (hz : g "st" c = 2) :
    ∃ TA TB, T = TA ++ c :: TB ∧ Seg (Nal (g.set "par" c 0)) ((g.set "par" c 0) "all" 0) TA c ∧
      (∀ a, a ∈ TA → a ≠ c) ∧ (∀ a, a ∈ TA → a ≠ 0) ∧ TA.length ≤ Table.NPROC ∧
      (g.set "par" c 0) "used" c = 1 ∧
      ExitOK ((tableOff (g.set "par" c 0) c TA).set "used" c 0) V (TA ++ TB) p ip (g "sib" c) K2 := by
  obtain ⟨hrc, hrnd, hrm⟩ := h.rem
  obtain ⟨-, hc0, nx, hnx, hcK2⟩ := hrc.cons_inv
  have hnx' : g "sib" c = nx := hnx
  obtain ⟨hcT, hcp⟩ := (hrm c).1 List.mem_cons_self
  have hcK : c ∉ K2 := (List.nodup_cons.1 hrnd).1
  have hp0 : p ≠ 0 := h.tab.ch.mem_ne_zero h.pT
  have hcp' : c ≠ p := fun e => h.pp (by rw [← e]; exact hcp ▸ (by rw [e]))
  have hTnd := h.tab.nd
  have hch := h.tab.ch
  have hpT := h.pT
  obtain ⟨TA, TB, rfl, hsT, hTne, hT0⟩ := mem_split_seg hch hTnd hcT
  have hlenT : TA.length ≤ Table.NPROC := by
    have := VM.KvaRegion.nodup_length_le Table.NPROC (TA ++ c :: TB) hTnd fun e he =>
      ⟨Nat.pos_of_ne_zero (hch.mem_ne_zero he), h.tab.rng e he⟩
    simp at this; omega
  have gG : ∀ x i, x ≠ "all" → x ≠ "nall" → x ≠ "par" → x ≠ "used" →
      ((tableOff (g.set "par" c 0) c TA).set "used" c 0) x i = g x i := fun x i a b d e => by
    simp only [Store.set_def, e, false_and, ite_false]
    rw [tableOff_other _ _ _ _ _ a b]; simp [d]
  have gP : ∀ x, ((tableOff (g.set "par" c 0) c TA).set "used" c 0) "par" x
      = if x = c then 0 else g "par" x := fun x => by
    simp only [Store.set_def]
    rw [tableOff_other _ _ _ _ _ (by decide) (by decide)]; simp
  have hsub : ∀ m, m ∈ TA ++ TB → m ∈ TA ++ c :: TB := fun m => mem_of_drop
  have hnec : ∀ m, m ∈ TA ++ TB → m ≠ c := fun m hm => ((mem_drop_mid hTnd m).1 hm).2
  have e0 : (g.set "par" c 0) "all" 0 = g "all" 0 := by simp
  refine ⟨TA, TB, rfl, by rw [e0]; exact Table.seg_frame hsT fun a _ => by simp,
    hTne, hT0, hlenT, by simpa using h.hand.used c hcT, ?_⟩
  have htab1 : TabOK (g.set "par" c 0) (TA ++ c :: TB) :=
    h.tab.congr (by simp) (by simp) (by simp) (by simp)
  refine ⟨htab1.drop.congr (by simp) (by simp) (by simp) (by simp), ?_, ?_, ?_,
    (mem_drop_mid hTnd p).2 ⟨hpT, hcp'.symm⟩,
    by rw [gG "st" p (by decide) (by decide) (by decide) (by decide)]; exact h.pst,
    by rw [gG "initp" 0 (by decide) (by decide) (by decide) (by decide)]; exact h.ipe,
    fun q hq => by rw [gG "st" q (by decide) (by decide) (by decide) (by decide)]; exact h.st q (hsub q hq),
    ?_, ?_, by rw [gG "kids" p (by decide) (by decide) (by decide) (by decide)]; exact h.kp,
    ?_, ?_, ?_, ?_, by rw [gP]; simpa [hcp'.symm] using h.pp⟩
  · exact (h.thr.drop hTnd hz).congr
      (fun a => gG "thr" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "gnext" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "nthr" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "st" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "tgrp" a (by decide) (by decide) (by decide) (by decide))
      (fun m => Alive.congr (by rw [gG "trun" m (by decide) (by decide) (by decide) (by decide)])
        (fun _ => rfl)) (fun _ => rfl)
  · have r1 : RecOK (tableOff (g.set "par" c 0) c TA) V (TA ++ c :: TB) :=
      h.hand.congr (fun a => by rw [tableOff_other _ _ _ _ _ (by decide) (by decide)]; simp)
        (fun _ => rfl)
    exact r1.drop_free hTnd
  · exact h.tha.congr (fun a => gG "trun" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "tused" a (by decide) (by decide) (by decide) (by decide))
      (fun a => gG "tgrp" a (by decide) (by decide) (by decide) (by decide))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ hk => ⟨hk, rfl⟩)
  · intro q hq hqp
    obtain ⟨K, hc, hnd, hm⟩ := h.kids q (hsub q hq) hqp
    refine ⟨K, ?_, hnd, fun x => ?_⟩
    · rw [gG "kids" q (by decide) (by decide) (by decide) (by decide)]
      exact lnk_chain_frame hc fun a _ => gG "sib" a (by decide) (by decide) (by decide) (by decide)
    · rw [gP, hm x, mem_drop_mid hTnd x]
      by_cases ex : x = c
      · subst ex
        constructor
        · rintro ⟨-, e⟩; exact absurd (e.symm.trans hcp) hqp
        · rintro ⟨⟨-, e⟩, -⟩; exact absurd rfl e
      · simp [ex]
  · refine ⟨?_, (List.nodup_cons.1 hrnd).2, fun x => ?_⟩
    · rw [hnx']
      exact lnk_chain_frame hcK2 fun a _ => gG "sib" a (by decide) (by decide) (by decide) (by decide)
    · rw [gP, mem_drop_mid hTnd x]
      by_cases ex : x = c
      · subst ex
        constructor
        · intro hin; exact absurd hin hcK
        · rintro ⟨⟨-, e⟩, -⟩; exact absurd rfl e
      · have := hrm x
        simp only [List.mem_cons, ex, false_or] at this
        simp [ex, this]
  · intro x hx
    have ex := hnec x hx
    simp only [gP, ex, ite_false, gG "st" _ (by decide) (by decide) (by decide) (by decide),
      gG "pid" _ (by decide) (by decide) (by decide) (by decide)]
    intro h0 hne
    obtain ⟨a, b, d⟩ := h.par x (hsub x hx) h0 hne
    have epc : g "par" x ≠ c := fun e => by rw [e, hz] at b; cases b
    exact ⟨(mem_drop_mid hTnd _).2 ⟨a, epc⟩, b, d⟩
  · intro z hz' hzp hs
    rw [gG "st" z (by decide) (by decide) (by decide) (by decide)] at hs
    rw [gP]; simp only [hnec z hz', ite_false]
    exact h.zpar z (hsub z hz') hzp hs
  · intro h1 h2
    rcases hreg with e | e
    · exact absurd e h1
    · exact absurd e h2
  · intro hr q hq hqp
    rw [gG "st" q (by decide) (by decide) (by decide) (by decide),
      gG "pid" q (by decide) (by decide) (by decide) (by decide)]
    exact h.i0 hr q (hsub q hq) hqp

/-- The loop done and `p` with a parent: a zombie for the parent to
reap; `initp` cleared if `p` was init. -/
theorem ExitOK.finish_stay {n : Nat} {g gx : Store} {V : Fin n → View} {T : List Nat} {p ip : Nat}
    (h : ExitOK g V T p ip 0 []) (hx : ∀ x i, x ≠ "initp" → gx x i = g x i)
    (hi : gx "initp" 0 = if ip = p then 0 else ip) (hpar : g "par" p ≠ 0) : TreeOK gx V T := by
  have nok : ∀ c, c ∈ T → g "par" c ≠ p := fun c hc e => by
    have := (h.rem.2.2 c).2 ⟨hc, e⟩; cases this
  refine ⟨h.tab.congr (hx _ _ (by decide)) (fun _ => hx _ _ (by decide)) (fun _ => hx _ _ (by decide))
      (hx _ _ (by decide)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    h.thr.congr (fun _ => hx _ _ (by decide)) (fun _ => hx _ _ (by decide)) (fun _ => hx _ _ (by decide))
      (fun _ => hx _ _ (by decide)) (fun _ => hx _ _ (by decide))
      (fun m => Alive.congr (by rw [hx "trun" m (by decide)]) (fun _ => rfl)) (fun _ => rfl),
    h.hand.congr (fun _ => hx _ _ (by decide)) (fun _ => rfl),
    h.tha.congr (fun _ => hx _ _ (by decide)) (fun _ => hx _ _ (by decide)) (fun _ => hx _ _ (by decide))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ hk => ⟨hk, rfl⟩)⟩
  · intro q hq; rw [hx "st" q (by decide)]; exact h.st q hq
  · intro q hq
    by_cases e : q = p
    · subst e
      refine ⟨[], by rw [hx "kids" q (by decide), h.kp]; exact .nil, List.nodup_nil, fun c => ?_⟩
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hc, hp⟩
      rw [hx "par" c (by decide)] at hp; exact nok c hc hp
    · obtain ⟨K, hc, hnd, hm⟩ := h.kids q hq e
      exact ⟨K, by rw [hx "kids" q (by decide)]; exact lnk_chain_frame hc fun a _ => hx "sib" a (by decide),
        hnd, fun c => by rw [hx "par" c (by decide)]; exact hm c⟩
  · intro c hc
    simp only [hx "par" _ (by decide), hx "st" _ (by decide), hx "pid" _ (by decide)]
    intro h0; exact h.par c hc h0 (nok c hc)
  · intro z hz
    simp only [hx "par" _ (by decide), hx "st" _ (by decide)]
    intro hs
    by_cases e : z = p
    · rw [e]; exact hpar
    · exact h.zpar z hz e hs
  · rw [hi]
    by_cases e : ip = p
    · simp [e]
    · simp only [e, ite_false, hx "par" _ (by decide), hx "st" _ (by decide), hx "pid" _ (by decide)]
      intro hi0; exact h.i1 hi0 e
  · rw [hi]
    by_cases e : ip = p
    · simp only [e, ite_true, hx "st" _ (by decide), hx "pid" _ (by decide)]
      intro _ q hq
      by_cases eq : q = p
      · rintro ⟨-, h2⟩; rw [eq, h.pst] at h2; cases h2
      · exact h.i0 (Or.inr e) q hq eq
    · simp only [e, ite_false, hx "st" _ (by decide), hx "pid" _ (by decide)]
      intro hi0 q hq
      by_cases eq : q = p
      · rintro ⟨-, h2⟩; rw [eq, h.pst] at h2; cases h2
      · exact h.i0 (Or.inl hi0) q hq eq

/-- The loop done and `p` with no parent: off the table, into the
exiting CPU's hand. -/
theorem ExitOK.finish_go {n : Nat} {g gx : Store} {V : Fin n → View} {T : List Nat} {p ip : Nat}
    (h : ExitOK g V T p ip 0 []) (hx : ∀ x i, x ≠ "initp" → gx x i = g x i)
    (hi : gx "initp" 0 = if ip = p then 0 else ip) (hpar : g "par" p = 0) (k : Fin n) :
    ∃ TA TB, T = TA ++ p :: TB ∧ Seg (Nal gx) (gx "all" 0) TA p ∧ (∀ a, a ∈ TA → a ≠ p) ∧
      (∀ a, a ∈ TA → a ≠ 0) ∧ TA.length ≤ Table.NPROC ∧
      TreeOK (tableOff gx p TA) (upd V k { V k with hand := p }) (TA ++ TB) := by
  have nok : ∀ c, c ∈ T → g "par" c ≠ p := fun c hc e => by
    have := (h.rem.2.2 c).2 ⟨hc, e⟩; cases this
  have hTnd := h.tab.nd
  have hch := h.tab.ch
  have hpT := h.pT
  have hp0 : p ≠ 0 := hch.mem_ne_zero hpT
  obtain ⟨TA, TB, rfl, hsT, hTne, hT0⟩ := mem_split_seg hch hTnd hpT
  have hlenT : TA.length ≤ Table.NPROC := by
    have := VM.KvaRegion.nodup_length_le Table.NPROC (TA ++ p :: TB) hTnd fun e he =>
      ⟨Nat.pos_of_ne_zero (hch.mem_ne_zero he), h.tab.rng e he⟩
    simp at this; omega
  have gT : ∀ x i, x ≠ "all" → x ≠ "nall" → x ≠ "initp" → tableOff gx p TA x i = g x i :=
    fun x i a b c => by rw [tableOff_other _ _ _ _ _ a b, hx x i c]
  have hsub : ∀ m, m ∈ TA ++ TB → m ∈ TA ++ p :: TB := fun m => mem_of_drop
  have hnep : ∀ m, m ∈ TA ++ TB → m ≠ p := fun m hm => ((mem_drop_mid hTnd m).1 hm).2
  have htabx : TabOK gx (TA ++ p :: TB) :=
    h.tab.congr (hx _ _ (by decide)) (fun _ => hx _ _ (by decide)) (fun _ => hx _ _ (by decide))
      (hx _ _ (by decide))
  have e0 : gx "all" 0 = g "all" 0 := hx _ _ (by decide)
  refine ⟨TA, TB, rfl, by rw [e0]; exact Table.seg_frame hsT fun a _ => hx "nall" a (by decide),
    hTne, hT0, hlenT, htabx.drop, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro q hq; rw [gT "st" q (by decide) (by decide) (by decide)]; exact h.st q (hsub q hq)
  · intro q hq
    have hq0 : q ≠ 0 := hch.mem_ne_zero (hsub q hq)
    obtain ⟨K, hc, hnd, hm⟩ := h.kids q (hsub q hq) (hnep q hq)
    refine ⟨K, ?_, hnd, fun c => ?_⟩
    · rw [gT "kids" q (by decide) (by decide) (by decide)]
      exact lnk_chain_frame hc fun a _ => gT "sib" a (by decide) (by decide) (by decide)
    · rw [gT "par" c (by decide) (by decide) (by decide), hm c, mem_drop_mid hTnd c]
      constructor
      · rintro ⟨a, b⟩; exact ⟨⟨a, fun e => hq0 (by rw [← b, e, hpar])⟩, b⟩
      · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
  · intro c hc
    simp only [gT "par" _ (by decide) (by decide) (by decide),
      gT "st" _ (by decide) (by decide) (by decide), gT "pid" _ (by decide) (by decide) (by decide)]
    intro h0
    obtain ⟨a, b, d⟩ := h.par c (hsub c hc) h0 (nok c (hsub c hc))
    exact ⟨(mem_drop_mid hTnd _).2 ⟨a, nok c (hsub c hc)⟩, b, d⟩
  · intro z hz
    simp only [gT "par" _ (by decide) (by decide) (by decide),
      gT "st" _ (by decide) (by decide) (by decide)]
    exact h.zpar z (hsub z hz) (hnep z hz)
  · rw [tableOff_other _ _ _ _ _ (by decide) (by decide), hi]
    by_cases e : ip = p
    · simp [e]
    · simp only [e, ite_false, gT "par" _ (by decide) (by decide) (by decide),
        gT "st" _ (by decide) (by decide) (by decide), gT "pid" _ (by decide) (by decide) (by decide)]
      intro hi0
      obtain ⟨a, b, c, d, f⟩ := h.i1 hi0 e
      exact ⟨(mem_drop_mid hTnd _).2 ⟨a, e⟩, b, c, d, fun x hx => f x (hsub x hx)⟩
  · rw [tableOff_other _ _ _ _ _ (by decide) (by decide), hi]
    simp only [gT "st" _ (by decide) (by decide) (by decide),
      gT "pid" _ (by decide) (by decide) (by decide)]
    by_cases e : ip = p
    · simp only [e, ite_true]
      intro _ q hq; exact h.i0 (Or.inr e) q (hsub q hq) (hnep q hq)
    · simp only [e, ite_false]
      intro hi0 q hq; exact h.i0 (Or.inl hi0) q (hsub q hq) (hnep q hq)
  · exact ((h.thr.drop hTnd h.pst).hand k p).congr
      (fun a => gT "thr" a (by decide) (by decide) (by decide))
      (fun a => gT "gnext" a (by decide) (by decide) (by decide))
      (fun a => gT "nthr" a (by decide) (by decide) (by decide))
      (fun a => gT "st" a (by decide) (by decide) (by decide))
      (fun a => gT "tgrp" a (by decide) (by decide) (by decide))
      (fun m => Alive.congr (by rw [gT "trun" m (by decide) (by decide) (by decide)]) (fun _ => rfl))
      (fun _ => rfl)
  · exact (h.hand.drop_hand hTnd k).congr (fun a => gT "used" a (by decide) (by decide) (by decide))
      (fun _ => rfl)
  · exact (h.tha.hand k p).congr (fun a => gT "trun" a (by decide) (by decide) (by decide))
      (fun a => gT "tused" a (by decide) (by decide) (by decide))
      (fun a => gT "tgrp" a (by decide) (by decide) (by decide))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ hk => ⟨hk, rfl⟩)

/-- info: 'Proc.Tree.ExitOK.finish_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ExitOK.finish_go

end Proc.Tree
