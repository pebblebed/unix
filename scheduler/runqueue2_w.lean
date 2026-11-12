-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue2_fr

/-!
# scheduler/runqueue2_w.lean

The stores of scheduler/runqueue2.lean's program that write a word
and leave every list as it was, one theorem a pc (`inv_pcN`): each
keeps the invariant of scheduler/runqueue2_inv.lean.

    qnext[t] := 0          47, 126    t off every list
    qprev[t] := 0 or tl    50, 54, 129, 133    the same
    qtail[i] := t          56, 135    the tail catches up with a link
    qtail[i] := pv         42         and with a removal of the last
    qlv[t] := p            57, 136    t linked, its qof still 0
    qof[t] := q + 1        58, 137    the membership words now say so
    qof[t] := 0            45, 98     t off its list
    qprev[nx] := pv or 0   44, 96     the mirror catches up

Each proves the clause that reads the word written and takes the
others from scheduler/runqueue2_fr.lean; another CPU's clauses
survive because the writer has the thread (`CpuOK.other`).
-/

set_option warningAsError true

namespace Scheduler.RunQueue2
open Model

variable {n : Nat}

theorem inv_pc42 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 42) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "pv"),
               cpu := upd s.cpu k { s.cpu k with pc := 43 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := (hK.iRm (by omega)).1
  have hlev := (hK.iRm (by omega)).2
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_set k _ _ _ (fun i hne hs => absurd hs.1.symm hne) (fun a hl => by
      obtain ⟨l1, l2, eg, hpv, hnx⟩ := hK.gap (by omega)
      have h0 := hK.nx42 hp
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

theorem inv_pc44 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 44) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "nx") ((s.cpu k).l "pv"),
               cpu := upd s.cpu k { s.cpu k with pc := 45 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := (hK.iRm (by omega)).1
  have hlev := (hK.iRm (by omega)).2
  obtain ⟨l1, l2, eg, hpv, hnx⟩ := hK.gap (by omega)
  have hnz := hK.nx44 hp
  obtain ⟨ys, el⟩ : ∃ ys, l2 = (s.cpu k).l "nx" :: ys := by
    cases l2 with
    | nil => exact absurd hnx hnz
    | cons y ys => simp at hnx; exact ⟨ys, by rw [hnx]⟩
  subst el
  have hloc : Loc s Q k ((s.cpu k).l "nx") := ⟨hkc, Or.inl ⟨_, hlev, by rw [← hi, eg]; simp⟩⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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

theorem inv_pc45 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 45) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qof" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k { s.cpu k with pc := 46 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.movNQ k _ i ⟨rfl, by omega⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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
            · subst e; exact Or.inr (Or.inl (hK.ofRq (by omega)))
            · exact Or.inl (by simp [Store.set_def, e])) }

theorem inv_pc47 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 47) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k { s.cpu k with pc := 48 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.movNQ k _ i ⟨rfl, by omega⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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

theorem inv_pc50 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 50) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k { s.cpu k with pc := 51 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.movNQ k _ i ⟨rfl, by omega⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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

theorem inv_pc54 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 54) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") ((s.cpu k).l "tl"),
               cpu := upd s.cpu k { s.cpu k with pc := 55 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  have hoff : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.movNQ k _ i ⟨rfl, by omega⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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

theorem inv_pc56 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 56) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t"),
               cpu := upd s.cpu k { s.cpu k with pc := 57 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := hK.iIns (by omega)
  have hlev := hK.pRq (by omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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

theorem inv_pc57 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 57) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qlv" ((s.cpu k).l "t") ((s.cpu k).l "p"),
               cpu := upd s.cpu k { s.cpu k with pc := 58 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => by
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnl ⟨e.symm, by simp⟩
      exact ⟨by simp [Store.set_def, hne], fun hl => hne hl.1.symm⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ h0 => by
      have hne : τ ≠ (s.cpu k).l "t" := fun e => h0 (by subst e; simp [Store.set_def]; exact hK.of0 (by omega))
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
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc58 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 58) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qof" ((s.cpu k).l "t") ((s.cpu k).l "q" + 1),
               cpu := upd s.cpu k { s.cpu k with pc := 59 } } := by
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
  have hlv := hK.lvIns (Or.inr hp)
  have hof0 := hK.of0 (by omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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
        simp [Store.set_def]; exact ⟨eq.symm, by rw [ep]; exact hlv⟩
      · simp [Store.set_def, e]
        exact hQ.memOf q p τ hp' hm
          (no_upd (P := fun c => linking c τ) hns (fun hl => absurd hl.1.symm e))
    ofMem := fun τ h0 hns => by
      by_cases e : τ = (s.cpu k).l "t"
      · subst e; simp [Store.set_def]
        refine ⟨by rw [hlv]; exact hlev, ?_⟩
        rw [hlv, ← hi]; exact mem_of_getLast? hlast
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
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr (Or.inr hof0)
            · exact Or.inl (by simp [Store.set_def, e])) }

theorem inv_pc96 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 96) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "nx") (0),
               cpu := upd s.cpu k { s.cpu k with pc := 97 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := (hK.iPop (Or.inr hp)).1
  have hlev := (hK.iPop (Or.inr hp)).2
  have hnx := hK.nx95 (Or.inr hp)
  have hnz := hK.nx96 hp
  have hc := hQ.chain ((s.cpu k).l "i")
  rw [hnx] at hc
  obtain ⟨_, L', eL, _, _⟩ := hc.uncons hnz
  have hloc : Loc s Q k ((s.cpu k).l "nx") := ⟨hkc, Or.inl ⟨_, hlev, by rw [← hi, eL]; simp⟩⟩
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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

theorem inv_pc98 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 98) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qof" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k { s.cpu k with pc := 99 } } := by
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
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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

theorem inv_pc126 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 126) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k { s.cpu k with pc := 127 } } := by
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
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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
               cpu := upd s.cpu k { s.cpu k with pc := 130 } } := by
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
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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
               cpu := upd s.cpu k { s.cpu k with pc := 134 } } := by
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
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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
               cpu := upd s.cpu k { s.cpu k with pc := 136 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := hK.iIns (by omega)
  have hlev := hK.pIns (by omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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
               cpu := upd s.cpu k { s.cpu k with pc := 137 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hk := hK
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hloc : Loc s Q k ((s.cpu k).l "t") := claims_loc h hQ k (by unfold claims; omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by roles hp) (by roles hp) (by lock_keep k h hp) (by simp [holding, hp])
    (by role_keep k h hp) ⟨Q, ?_⟩
  exact {
    chain := hQ.chain_fr k _ _ (by simp [Store.set_def]) (fun _ _ _ => by simp [Store.set_def])
    nodup := hQ.nodup
    disj := hQ.disj
    tail := hQ.tail_fr k _ _ (by simp [Store.set_def]) (by roles hp)
    mirror := hQ.mirror_fr k _ _ (fun _ _ _ => by simp [Store.set_def]) (by roles hp)
    memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl => by
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnl ⟨e.symm, by simp⟩
      exact ⟨by simp [Store.set_def, hne], fun hl => hne hl.1.symm⟩)
    ofMem := hQ.ofMem_fr k _ _ (fun τ h0 => by
      have hne : τ ≠ (s.cpu k).l "t" := fun e => h0 (by subst e; simp [Store.set_def]; exact hK.of0 (by omega))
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
          (fun τ => Or.inl (by simp [Store.set_def])) }

theorem inv_pc137 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 137) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qof" ((s.cpu k).l "t") ((s.cpu k).l "q" + 1),
               cpu := upd s.cpu k { s.cpu k with pc := 138 } } := by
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
  have hlv := hK.lvIns (Or.inl hp)
  have hof0 := hK.of0 (by omega)
  refine Inv.store k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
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
        simp [Store.set_def]; exact ⟨eq.symm, by rw [ep]; exact hlv⟩
      · simp [Store.set_def, e]
        exact hQ.memOf q p τ hp' hm
          (no_upd (P := fun c => linking c τ) hns (fun hl => absurd hl.1.symm e))
    ofMem := fun τ h0 hns => by
      by_cases e : τ = (s.cpu k).l "t"
      · subst e; simp [Store.set_def]
        refine ⟨by rw [hlv]; exact hlev, ?_⟩
        rw [hlv, ← hi]; exact mem_of_getLast? hlast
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
          (fun τ => by
            by_cases e : τ = (s.cpu k).l "t"
            · subst e; exact Or.inr (Or.inr hof0)
            · exact Or.inl (by simp [Store.set_def, e])) }

end Scheduler.RunQueue2
