-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_fr

/-!
# scheduler/runqueue3_w.lean

The stores of scheduler/runqueue3.lean's program that write a word
and leave every list as it was, one theorem a pc (`inv_pcN`): each
keeps the invariant of scheduler/runqueue3_inv.lean.

    qnext[t] := 0          126, 165    t off every list
    qprev[t] := 0 or tl    129, 133, 168, 172    the same
    qtail[i] := t          135, 174    the tail catches up with a link
    qtail[i] := pv         122         and with a removal of the last
    qlv[t] := p            136, 175    t linked: the membership words
                                       now say so
    qof[t] := q + 1        151    the enqueue's exchange: t is the
                                  CPU's own, and named no queue
    qof[t] := 0            43     the pop: t off its list
    qprev[nx] := pv or 0   124, 41     the mirror catches up

Each proves the clause that reads the word written and takes the
others from scheduler/runqueue3_fr.lean; another CPU's clauses
survive because the writer has the thread (`CpuOK.other`).
-/

set_option warningAsError true
set_option maxRecDepth 4000

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-- A thread a CPU owns names no queue, outside the pop's window
before it clears the word (40 to 43) and the enqueue from its
exchange (152 on). -/
theorem Inv.own_qof0 {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q) {k : Fin n}
    {τ : Nat} (ho : own (s.cpu k) τ) (h1 : ¬ (40 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 43))
    (h2 : ¬ (152 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 176)) : s.g "qof" τ = 0 := by
  apply Classical.byContradiction
  intro h0
  have hni : ¬ insDone (s.cpu k) τ := by unfold insDone; omega
  have hm := hQ.ofMem τ h0 (fun c hu => by
    have hpc := hu.2
    have ht := hu.1
    rcases hpc with a | a | a
    · have hpo : own (s.cpu c) τ :=
        Or.inr (Or.inl ⟨ht, by rw [← ht]; exact (hQ.cpus c).tPop (by omega), by omega⟩)
      have := h.ownU c k τ hpo ho; subst this; exact h1 a
    · by_cases hmv : (s.cpu c).pc = 119 ∨ (121 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 130) ∨
          (132 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 134)
      · exact h.movO c k τ ⟨ht, hmv⟩ ho
      · have hl := mem_of_getLast? ((hQ.cpus c).last (by omega))
        rw [ht] at hl
        exact hQ.ownNQ k τ _ ho hni hl
    · have hpo : own (s.cpu c) τ := Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, by omega, by omega⟩)))
      have := h.ownU c k τ hpo ho; subst this; exact h2 (by omega))
  exact hQ.ownNQ k τ _ ho hni hm.2

theorem inv_pc122 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 122) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "pv"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 123 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := (hK.iRm (by omega)).1
  have hlev := (hK.iRm (by omega)).2
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_set k _ _ _ (fun i hne hs => absurd hs.1.symm hne) (fun a hl => by
      obtain ⟨l1, l2, eg, hpv, hnx⟩ := hK.gap (by omega)
      have h0 := hK.nx122 hp
      cases l2 with
      | nil => simp at eg; rw [eg] at hl; rw [hpv, hl]; rfl
      | cons y ys =>
        simp at hnx
        exact absurd (hnx ▸ h0) (hQ.ne_zero (i := (s.cpu k).l "i") (by rw [eg]; simp)))
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun j hj => by simp [Store.set_def]; intro e; exact absurd (e.trans hi) (hj _ hlev)) (fun _ _ => rfl)
          (fun τ => Or.inl (by simp [Store.set_def]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc124 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 124) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "nx") ((s.cpu k).l "pv"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 125 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := (hK.iRm (by omega)).1
  have hlev := (hK.iRm (by omega)).2
  obtain ⟨l1, l2, eg, hpv, hnx⟩ := hK.gap (by omega)
  have hnz := hK.nx124 hp
  obtain ⟨ys, el⟩ : ∃ ys, l2 = (s.cpu k).l "nx" :: ys := by
    cases l2 with
    | nil => exact absurd hnx hnz
    | cons y ys => simp at hnx; exact ⟨ys, by rw [hnx]⟩
  subst el
  have hloc : Loc s Q k ((s.cpu k).l "nx") := ⟨hkc, Or.inl ⟨_, hlev, by rw [← hi, eg]; simp⟩⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_set k _ _ _ (fun b hb _ hps => absurd hps.1.symm hb) (fun j a c ej => by
      obtain ⟨_, ea, _⟩ := hQ.split_eq eg ej
      rw [← ea]; exact hpv)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "nx"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc126 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 126) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 127 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.movNQ k _ i ⟨rfl, by omega⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun i a ha => by
      simp [Store.set_def]; intro e; subst e; exact absurd ha (hoff i))
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc129 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 129) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 130 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.movNQ k _ i ⟨rfl, by omega⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun i b hb => by
      simp [Store.set_def]; intro e; subst e; exact absurd hb (hoff i)) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc133 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 133) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") ((s.cpu k).l "tl"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 134 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.movNQ k _ i ⟨rfl, by omega⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun i b hb => by
      simp [Store.set_def]; intro e; subst e; exact absurd hb (hoff i)) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc135 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 135) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 136 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := hK.iIns (by omega)
  have hlev := hK.pRq (by omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_set k _ _ _ (fun i hne hs => absurd hs.1.symm hne) (fun a hl => by
      have := hK.last (by omega); rw [this] at hl; exact Option.some.inj hl)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun j hj => by simp [Store.set_def]; intro e; exact absurd (e.trans hi) (hj _ hlev)) (fun _ _ => rfl)
          (fun τ => Or.inl (by simp [Store.set_def]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc136 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 136) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qlv" ((s.cpu k).l "t") ((s.cpu k).l "p"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 137 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hi := hK.iIns (by omega)
  have hlev := hK.pRq (by omega)
  have hlast := hK.last (by omega)
  have hof := hK.ofRq (by omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := fun q p τ hp' hm hns => by
      by_cases e : τ = (s.cpu k).l "t"
      · subst e
        have hm' := mem_of_getLast? hlast; rw [hi] at hm'
        obtain ⟨eq, ep⟩ := idx_inj hp' hlev (hQ.disj _ _ _ hm hm')
        simp [Store.set_def]; exact ⟨by rw [hof, eq], ep.symm⟩
      · simp [Store.set_def, e]
        exact hQ.memOf q p τ hp' hm
          (no_upd (P := fun c => linking c τ) hns (fun hl => absurd hl.1.symm e))
    ofMem := fun τ h0 hns => by
      by_cases e : τ = (s.cpu k).l "t"
      · subst e; simp [Store.set_def]
        refine ⟨hlev, ?_⟩
        rw [hof, Nat.add_sub_cancel, ← hi]; exact mem_of_getLast? hlast
      · simp [Store.set_def, e] at h0 ⊢
        exact hQ.ofMem τ h0
          (no_upd (P := fun c => unlinked c τ) hns (fun hu => absurd hu.1.symm e))
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc41 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 41) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "nx") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 42 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := (hK.iPop (Or.inr hp)).1
  have hlev := (hK.iPop (Or.inr hp)).2
  have hnx := hK.nx40 (Or.inr hp)
  have hnz := hK.nx41 hp
  have hc := hQ.chain ((s.cpu k).l "i")
  rw [hnx] at hc
  obtain ⟨_, L', eL, _, _⟩ := hc.uncons hnz
  have hloc : Loc s Q k ((s.cpu k).l "nx") := ⟨hkc, Or.inl ⟨_, hlev, by rw [← hi, eL]; simp⟩⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_set k _ _ _ (fun b hb _ hps => absurd hps.1.symm hb) (fun j a c ej => by
      obtain ⟨_, ea, _⟩ := hQ.split_eq (l1 := []) eL ej
      rw [← ea]; rfl)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "nx"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc43 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 43) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qof" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 44 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i =>
    hQ.ownNQ k _ i (Or.inr (Or.inl ⟨rfl, hK.tPop (by omega), by omega⟩))
      (by unfold insDone; omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun i τ hm _ => by
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hoff i (e ▸ hm)
      exact ⟨by simp [Store.set_def, hne], fun hl => by have := hl.2; omega⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ h0 => by
      have hne : τ ≠ (s.cpu k).l "t" := fun e => h0 (by subst e; simp [Store.set_def])
      exact ⟨by simp [Store.set_def, hne], fun hu => absurd hu.1.symm hne⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr (Or.inl (hK.ofPop (by omega)))
            · exact Or.inl (by simp [Store.set_def, e])) }

theorem inv_pc165 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 165) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 166 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i =>
    hQ.ownNQ k _ i (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))))
      (by unfold insDone; omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun i a ha => by
      simp [Store.set_def]; intro e; subst e; exact absurd ha (hoff i))
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc168 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 168) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 169 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i =>
    hQ.ownNQ k _ i (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))))
      (by unfold insDone; omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun i b hb => by
      simp [Store.set_def]; intro e; subst e; exact absurd hb (hoff i)) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc172 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 172) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") ((s.cpu k).l "tl"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 173 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i =>
    hQ.ownNQ k _ i (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))))
      (by unfold insDone; omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun i b hb => by
      simp [Store.set_def]; intro e; subst e; exact absurd hb (hoff i)) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc174 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 174) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 175 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := hK.iIns (by omega)
  have hlev := hK.pIns (by omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_set k _ _ _ (fun i hne hs => absurd hs.1.symm hne) (fun a hl => by
      have := hK.last (by omega); rw [this] at hl; exact Option.some.inj hl)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => ⟨by simp [Store.set_def], by revert hnl τ; roles hp⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨by simp [Store.set_def], by revert τ; roles hp⟩)
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun j hj => by simp [Store.set_def]; intro e; exact absurd (e.trans hi) (hj _ hlev)) (fun _ _ => rfl)
          (fun τ => Or.inl (by simp [Store.set_def]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc175 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 175) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qlv" ((s.cpu k).l "t") ((s.cpu k).l "p"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 176 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hi := hK.iIns (by omega)
  have hlev := hK.pIns (by omega)
  have hlast := hK.last (by omega)
  have hof := hK.ofEnq (by omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := fun q p τ hp' hm hns => by
      by_cases e : τ = (s.cpu k).l "t"
      · subst e
        have hm' := mem_of_getLast? hlast; rw [hi] at hm'
        obtain ⟨eq, ep⟩ := idx_inj hp' hlev (hQ.disj _ _ _ hm hm')
        simp [Store.set_def]; exact ⟨by rw [hof, eq], ep.symm⟩
      · simp [Store.set_def, e]
        exact hQ.memOf q p τ hp' hm
          (no_upd (P := fun c => linking c τ) hns (fun hl => absurd hl.1.symm e))
    ofMem := fun τ h0 hns => by
      by_cases e : τ = (s.cpu k).l "t"
      · subst e; simp [Store.set_def]
        refine ⟨hlev, ?_⟩
        rw [hof, Nat.add_sub_cancel, ← hi]; exact mem_of_getLast? hlast
      · simp [Store.set_def, e] at h0 ⊢
        exact hQ.ofMem τ h0
          (no_upd (P := fun c => unlinked c τ) hns (fun hu => absurd hu.1.symm e))
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc151 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 151) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qof" ((s.cpu k).l "t") ((s.cpu k).l "q" + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 152, l := upd (s.cpu k).l "_" (s.g "qof" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hown : own (s.cpu k) ((s.cpu k).l "t") :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)))
  have hloc : Loc s Q k ((s.cpu k).l "t") := ⟨hkc, Or.inr (Or.inr ⟨hown, by unfold insDone; omega⟩)⟩
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i =>
    hQ.ownNQ k _ i hown (by unfold insDone; omega)
  have hof0 := h.own_qof0 hQ hown (by omega) (by omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun i τ hm _ => by
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hoff i (e ▸ hm)
      exact ⟨by simp [Store.set_def, hne], fun hl => by have := hl.2; omega⟩)
    ofMem := fun τ h0 hns => by
      by_cases e : τ = (s.cpu k).l "t"
      · subst e
        exact absurd (show unlinked (upd s.cpu k _ k) _ from by
          simp only [upd_same]; exact ⟨by simp, by simp⟩) (hns k)
      · simp [Store.set_def, e] at h0 ⊢
        exact hQ.ofMem τ h0
          (no_upd (P := fun c => unlinked c τ) hns (fun hu => by
            have := hu.2; omega))
    memS := hQ.memS_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    runQ := hQ.runQ_fr k _ _ (by simp [Store.set_def]) (by roles hp) (by roles hp)
    ownNQ := hQ.ownNQ_fr k _ (by roles hp) (by roles hp)
    movNQ := hQ.movNQ_fr k _ (by roles hp)
    cpus := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        cpu_eval hp hk
        first | exact hk | omega | (simp_all; done)
      · simp only [upd_ne _ _ _ _ hck]
        exact CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (fun _ _ => rfl)
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr hloc
            · exact Or.inl (by simp [Store.set_def, e]))
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr (Or.inr hof0)
            · exact Or.inl (by simp [Store.set_def, e])) }

end Scheduler.RunQueue3
