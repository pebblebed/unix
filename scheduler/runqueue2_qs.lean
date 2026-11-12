-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue2_q
import scheduler.runqueue2_st

/-!
# scheduler/runqueue2_qs.lean

The seven stores of scheduler/runqueue2.lean's program that change a
list, one theorem a pc (`inv_pcN`): each keeps the invariant of
scheduler/runqueue2_inv.lean.

    qhead[i] := nx     94    the pop
    qhead[i] := nx     38    the removal of a head
    qnext[pv] := nx    40    the removal after a predecessor
    qhead[i] := t      51, 130    the link onto an empty list
    qnext[tl] := t     55, 134    the link after the last

The unlinks are `QOK.erase` and the links `QOK.append`
(scheduler/runqueue2_q.lean); what each needs of the other CPUs is
that none plays an excusing role in the holder's queue, which is
mutual exclusion.
-/

set_option warningAsError true

namespace Scheduler.RunQueue2
open Model

variable {n : Nat}

/-! ## Assembling the invariant when ownership moves -/

/-- The invariant after a step of CPU `k` that leaves the lock words
and the state words as they were and may begin or end `k`'s owning or
moving of a thread no other CPU owns or moves. -/
theorem Inv.mk' {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hg : ∀ q, g' "lk_owner" q = s.g "lk_owner" q ∧ g' "lk_next" q = s.g "lk_next" q)
    (hst : ∀ τ, g' "state" τ = s.g "state" τ)
    (hid : c'.id = (s.cpu k).id)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "q")) (s.g "lk_next" (c'.l "q")) c')
    (hhold : holding c' →
      holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "q" = (s.cpu k).l "q")
    (hrole : RoleOK s.g c')
    (hkeep : ∀ τ, own (s.cpu k) τ → own c' τ)
    (hown : ∀ τ, own c' τ → own (s.cpu k) τ ∨
      ∀ c, c ≠ k → ¬ own (s.cpu c) τ ∧ ¬ moving (s.cpu c) τ)
    (hmov : ∀ τ, moving c' τ → moving (s.cpu k) τ ∨
      ∀ c, c ≠ k → ¬ own (s.cpu c) τ ∧ ¬ moving (s.cpu c) τ)
    (hQ : ∃ Q', QOK { s with g := g', cpu := upd s.cpu k c' } Q') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨ids_upd k c' h.ids hid, LockInv.local k c' g' h.lock hg hlk hhold,
          all_upd (s := { s with g := g' }) (P := fun c => RoleOK g' c)
            (fun c => (h.roles c).st_congr hst) (hrole.st_congr hst),
          fun τ hs => ?_, fun c c'' τ h1 h2 => ?_, fun c c'' τ h1 h2 => ?_,
          fun c c'' τ h1 h2 => ?_, hQ⟩
  · exact ex_upd (P := fun c => own c τ) (h.actO τ (by rw [← hst]; exact hs)) (hkeep τ)
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      rcases hown τ h1 with ho | hno
      · exact h.ownU _ _ τ ho h2
      · exact absurd h2 (hno c'' hck').1
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      rcases hown τ h2 with ho | hno
      · exact h.ownU _ _ τ h1 ho
      · exact absurd h1 (hno c hck).1
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · subst hck; subst hck'; simp only [upd_same] at h1 h2; exact moving_not_own h1 h2
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      rcases hmov τ h1 with hm | hno
      · exact h.movO _ _ τ hm h2
      · exact (hno c'' hck').1 h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      rcases hown τ h2 with ho | hno
      · exact h.movO _ _ τ h1 ho
      · exact (hno c hck).2 h1
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.movO _ _ τ h1 h2
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      rcases hmov τ h1 with hm | hno
      · exact h.movU _ _ τ hm h2
      · exact absurd h2 (hno c'' hck').2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      rcases hmov τ h2 with hm | hno
      · exact h.movU _ _ τ h1 hm
      · exact absurd h1 (hno c hck).2
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.movU _ _ τ h1 h2

/-! ## The holder excuses alone -/

/-- A thread on a list of the holder's queue is being enqueued or
linked by no other CPU. -/
theorem Inv.no_linking {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q)
    {k : Fin n} {τ : Nat} (hk : Loc s Q k τ) :
    (∀ c, c ≠ k → ¬ linking (s.cpu c) τ) ∧ (∀ c, c ≠ k → ¬ insDone (s.cpu c) τ) := by
  refine ⟨fun c hck hl => ?_, fun c hck hi => ?_⟩
  · exact claims_ne h hQ hk hck (by unfold linking at hl; unfold claims; omega) hl.1
  · exact claims_ne h hQ hk hck (by unfold insDone at hi; unfold claims; omega) hi.1

/-- The `qprev` of a thread on a list of the holder's queue is excused
by no other CPU. -/
theorem Inv.no_prevStale {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q)
    {k : Fin n} (hkc : inCrit (s.cpu k)) {lev b : Nat} (hlev : lev < NPRIO)
    (hb : b ∈ Q ((s.cpu k).l "q" * NPRIO + lev)) :
    ∀ c, c ≠ k → ¬ prevStale (s.cpu c) b := by
  intro c hck ⟨enx, hpc⟩
  have hC := hQ.cpus c
  have hb0 : b ≠ 0 := hQ.ne_zero hb
  have hcc : inCrit (s.cpu c) := by unfold inCrit; omega
  have hin : ∃ lev', lev' < NPRIO ∧ b ∈ Q ((s.cpu c).l "q" * NPRIO + lev') := by
    by_cases h1 : (s.cpu c).pc = 95 ∨ (s.cpu c).pc = 96
    · have hi := hC.iPop h1
      have hh := hC.nx95 h1
      refine ⟨_, hi.2, ?_⟩
      rw [← hi.1]
      have := (hQ.chain ((s.cpu c).l "i")).head_mem (by rw [hh, enx]; exact hb0)
      rwa [hh, enx] at this
    · have hi := hC.iRm (by omega)
      obtain ⟨l1, l2, eg, _, hnx⟩ := hC.gap (by omega)
      refine ⟨_, hi.2, ?_⟩
      rw [← hi.1, eg]
      cases l2 with
      | nil => simp at hnx; exact absurd (enx ▸ hnx) hb0
      | cons y ys => simp at hnx; simp [← enx, hnx]
  obtain ⟨lev', hlev', hb'⟩ := hin
  exact hck (h.lock.mutex c k hcc hkc (idx_inj hlev' hlev (hQ.disj _ _ b hb' hb)).1)

/-- The tail of a list of the holder's queue is excused by no other
CPU. -/
theorem Inv.no_stale {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q)
    {k : Fin n} (hkc : inCrit (s.cpu k)) {lev : Nat} (hlev : lev < NPRIO) :
    ∀ c, c ≠ k → ¬ stale (s.cpu c) ((s.cpu k).l "q" * NPRIO + lev) := by
  intro c hck ⟨ei, hpc⟩
  have hC := hQ.cpus c
  have hcc : inCrit (s.cpu c) := by unfold inCrit; omega
  have hin : ∃ lev', lev' < NPRIO ∧ (s.cpu c).l "i" = (s.cpu c).l "q" * NPRIO + lev' := by
    by_cases h1 : (s.cpu c).pc = 131 ∨ (s.cpu c).pc = 135
    · exact ⟨_, hC.pIns (by omega), hC.iIns (by omega)⟩
    · by_cases h2 : (s.cpu c).pc = 52 ∨ (s.cpu c).pc = 56
      · exact ⟨_, hC.pRq (by omega), hC.iIns (by omega)⟩
      · exact ⟨_, (hC.iRm (by omega)).2, (hC.iRm (by omega)).1⟩
  obtain ⟨lev', hlev', hi⟩ := hin
  exact hck (h.lock.mutex c k hcc hkc (idx_inj hlev' hlev (hi ▸ ei)).1)

/-! ## The unlinks -/

/-- What the holder knows of a thread on a list of its queue: it is
RUNNABLE, its membership words name the list, and no CPU owns it,
moves it, or is linking it. -/
theorem Inv.on_list {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q) {k : Fin n}
    (hkc : inCrit (s.cpu k)) {lev τ : Nat} (hlev : lev < NPRIO)
    (hm : τ ∈ Q (((s.cpu k).l "q") * NPRIO + lev))
    (hnl : ¬ linking (s.cpu k) τ) (hni : ¬ insDone (s.cpu k) τ) :
    s.g "state" τ = RUNNABLE ∧ s.g "qof" τ = ((s.cpu k).l "q") + 1 ∧ s.g "qlv" τ = lev ∧
    ∀ c, ¬ own (s.cpu c) τ ∧ ¬ moving (s.cpu c) τ := by
  have hloc : Loc s Q k τ := ⟨hkc, Or.inl ⟨lev, hlev, hm⟩⟩
  obtain ⟨hl, hi⟩ := h.no_linking hQ hloc
  have hS := hQ.memS _ τ hm (fun c hc => by
    by_cases hck : c = k
    · subst hck; exact hni hc
    · exact hi c hck hc)
  have hO := hQ.memOf _ lev τ hlev hm (fun c hc => by
    by_cases hck : c = k
    · subst hck; exact hnl hc
    · exact hl c hck hc)
  exact ⟨hS.1, hO.1, hO.2, fun c => ⟨hS.2 c, fun hmv => hQ.movNQ c τ _ hmv hm⟩⟩

theorem inv_pc94 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 94) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx"),
               cpu := upd s.cpu k { s.cpu k with pc := 95 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨⟨ht0, _, hlvl, hi, hhd, _⟩, hnxe⟩ := hK.s32 hp
  have hc := hQ.chain ((s.cpu k).l "i")
  rw [hhd] at hc
  obtain ⟨nx', L, eL, hr, hcL⟩ := hc.uncons ht0
  have enx : (s.cpu k).l "nx" = nx' := hnxe.trans hr
  have hm : (s.cpu k).l "t" ∈ Q (((s.cpu k).l "q") * NPRIO + (s.cpu k).l "lvl") := by rw [← hi, eL]; simp
  obtain ⟨hS, hO, _, hno⟩ := h.on_list hQ hkc hlvl hm (by unfold linking; omega)
    (by unfold insDone; omega)
  have e0 : Q ((s.cpu k).l "i") = [] ++ (s.cpu k).l "t" :: L := by simpa using eL
  refine Inv.mk' k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by lock_keep k h hp) (by simp [holding, hp]) ?_ (by roles hp)
    (fun τ ho => Or.inr fun c _ => by
      have : (s.cpu k).l "t" = τ := by revert ho; role_eval
      exact this ▸ hno c)
    (fun τ hmv => absurd hmv (by simp [moving])) ⟨setQ Q ((s.cpu k).l "i") ([] ++ L), ?_⟩
  · simp [RoleOK, arr, popped, run, pre, enq, moving]
    intros; exact hS
  refine hQ.erase k _ _ e0 ?_ (fun j hj => by simp [Store.set_def, hj])
    (fun _ _ _ _ => by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [unlinked]) (Or.inl (by simp [popped, ht0]))
    (fun _ h1 => absurd rfl h1) ?_ (by roles_ne hp) (by roles_ne hp) (by roles hp)
    (by roles hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (fun c => ?_)
  · simp [Store.set_def]; rw [enx]; exact hcL
  · intro b y eL'
    subst eL'
    cases hcL with
    | cons _ _ _ => exact ⟨enx, by simp⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hk := hK
      (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all; done)
    · simp only [upd_ne _ _ _ _ hck]
      exact CpuOK.other h hQ hck hkc
        (fun j hj => by simp [Store.set_def]; intro e; exact absurd (e.trans hi) (hj _ hlvl))
        (fun _ _ => by simp [Store.set_def])
        (fun j hj => setQ_ne Q _ (fun e => hj _ hlvl (e.trans hi)))
        (fun τ => Or.inl (by simp [Store.set_def])) (fun τ => Or.inl (by simp [Store.set_def]))

/-- What the removal knows before its unlinking store: where `t`
stands on its list, what stands before and after it, and that it is
RUNNABLE and no CPU's. -/
theorem Inv.rm_facts {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q) {k : Fin n}
    (hp : (s.cpu k).pc = 38 ∨ (s.cpu k).pc = 40) :
    ∃ l1 l2, Q ((s.cpu k).l "i") = l1 ++ (s.cpu k).l "t" :: l2 ∧ (s.cpu k).l "pv" = l1.getLast?.getD 0 ∧
      (s.cpu k).l "nx" = l2.head?.getD 0 ∧ s.g "state" ((s.cpu k).l "t") = RUNNABLE ∧
      ∀ c, ¬ own (s.cpu c) ((s.cpu k).l "t") ∧ ¬ moving (s.cpu c) ((s.cpu k).l "t") := by
  have hK := hQ.cpus k
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hi, hlev⟩ := hK.iRm (by omega)
  have hm := hK.inRm (by omega)
  obtain ⟨l1, l2, e0⟩ := List.append_of_mem hm
  have hm' : (s.cpu k).l "t" ∈ Q (((s.cpu k).l "q") * NPRIO + (s.cpu k).l "lv") := by rw [← hi]; exact hm
  obtain ⟨hS, _, _, hno⟩ := h.on_list hQ hkc hlev hm' (by unfold linking; omega)
    (by unfold insDone; omega)
  have hmir := hQ.mirror ((s.cpu k).l "i") l1 ((s.cpu k).l "t") l2 e0 (fun c hc => by
    by_cases hck : c = k
    · subst hck; unfold prevStale at hc; omega
    · exact h.no_prevStale hQ hkc hlev hm' c hck hc)
  have hc := hQ.chain ((s.cpu k).l "i")
  rw [e0] at hc
  refine ⟨l1, l2, e0, (hK.pvRm (by omega)).trans hmir, ?_, hS, hno⟩
  exact hc.next_mid (hK.nxRm (by omega)).symm fun _ _ => Nxt_functional

theorem inv_pc38 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 38) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx"),
               cpu := upd s.cpu k { s.cpu k with pc := 39 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hi, hlev⟩ := hK.iRm (by omega)
  obtain ⟨l1, l2, e0, hpv, hnx, hS, hno⟩ := h.rm_facts hQ (Or.inl hp)
  have hl1 : l1 = [] := nil_of_last_zero
    (fun a ha => hQ.ne_zero (i := (s.cpu k).l "i") (by rw [e0]; exact List.mem_append_left _ ha))
    (by rw [← hpv]; exact hK.pv38 hp)
  subst hl1
  have hc := hQ.chain ((s.cpu k).l "i")
  rw [e0] at hc
  obtain ⟨_, _, nx', hr, hcL⟩ := Chain.cons_inv hc
  have enx : (s.cpu k).l "nx" = nx' := (hK.nxRm (by omega)).trans hr
  have hgap : Gap l2 ((s.cpu k).l "pv") ((s.cpu k).l "nx") := ⟨[], l2, rfl, hpv, hnx⟩
  refine Inv.mk' k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by lock_keep k h hp) (by simp [holding, hp]) ?_ (by roles hp)
    (fun τ ho => absurd ho (by role_eval))
    (fun τ hmv => Or.inr fun c _ => by
      have : (s.cpu k).l "t" = τ := hmv.1
      exact this ▸ hno c) ⟨setQ Q ((s.cpu k).l "i") ([] ++ l2), ?_⟩
  · simp [RoleOK, arr, popped, run, pre, enq, moving]
    intros; exact hS
  refine hQ.erase k _ _ e0 ?_ (fun j hj => by simp [Store.set_def, hj])
    (fun _ _ _ _ => by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [unlinked]) (Or.inr (by simp [moving]))
    (fun _ h1 => absurd rfl h1) ?_ (by roles_ne hp) (by roles_ne hp) (by roles hp)
    (by roles hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (fun c => ?_)
  · simp [Store.set_def]; rw [enx]; exact hcL
  · intro b y eL'
    subst eL'
    exact ⟨by simpa using hnx, by simp⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hk := hK
      (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all; done)
    · simp only [upd_ne _ _ _ _ hck]
      exact CpuOK.other h hQ hck hkc
        (fun j hj => by simp [Store.set_def]; intro e; exact absurd (e.trans hi) (hj _ hlev))
        (fun _ _ => by simp [Store.set_def])
        (fun j hj => setQ_ne Q _ (fun e => hj _ hlev (e.trans hi)))
        (fun τ => Or.inl (by simp [Store.set_def])) (fun τ => Or.inl (by simp [Store.set_def]))

theorem inv_pc40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 40) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "pv") ((s.cpu k).l "nx"),
               cpu := upd s.cpu k { s.cpu k with pc := 41 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hi, hlev⟩ := hK.iRm (by omega)
  obtain ⟨l1, l2, e0, hpv, hnx, hS, hno⟩ := h.rm_facts hQ (Or.inr hp)
  have hpv0 := hK.pv40 hp
  have hlast := last_of_getD hpv hpv0
  have hpvin : (s.cpu k).l "pv" ∈ Q ((s.cpu k).l "i") := by
    rw [e0]; exact List.mem_append_left _ (mem_of_getLast? hlast)
  have hloc : Loc s Q k ((s.cpu k).l "pv") := ⟨hkc, Or.inl ⟨_, hlev, by rw [← hi]; exact hpvin⟩⟩
  have hc := hQ.chain ((s.cpu k).l "i")
  rw [e0] at hc
  have hnd : (l1 ++ (s.cpu k).l "t" :: l2).Nodup := e0 ▸ hQ.nodup ((s.cpu k).l "i")
  have hgap : Gap (l1 ++ l2) ((s.cpu k).l "pv") ((s.cpu k).l "nx") := ⟨l1, l2, rfl, hpv, hnx⟩
  refine Inv.mk' k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by lock_keep k h hp) (by simp [holding, hp]) ?_ (by roles hp)
    (fun τ ho => absurd ho (by role_eval))
    (fun τ hmv => Or.inr fun c _ => by
      have : (s.cpu k).l "t" = τ := hmv.1
      exact this ▸ hno c) ⟨setQ Q ((s.cpu k).l "i") (l1 ++ l2), ?_⟩
  · simp [RoleOK, arr, popped, run, pre, enq, moving]
    intros; exact hS
  refine hQ.erase k _ _ e0 ?_ (by simp [Store.set_def])
    (fun j a hj ha => by
      simp [Store.set_def]; intro ea; subst ea
      exact absurd (hQ.disj _ _ _ ha hpvin) hj)
    (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [unlinked]) (Or.inr (by simp [moving]))
    ?_ ?_ (by roles_ne hp) (by roles_ne hp) (by roles hp)
    (by roles hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (fun c => ?_)
  · have : (s.g.set "qnext" ((s.cpu k).l "pv") ((s.cpu k).l "nx")) "qhead" ((s.cpu k).l "i") = s.g "qhead" ((s.cpu k).l "i") := by
      simp [Store.set_def]
    rw [this]
    exact hc.erase_mid hnd hlast (hK.nxRm (by omega)).symm (fun _ _ => Nxt_functional)
      (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Store.set_def])
  · intro el2 _
    subst el2
    exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, by simpa using hnx⟩))))⟩
  · intro b y eL'
    subst eL'
    exact ⟨by simpa using hnx, by simp⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hk := hK
      cpu_eval hp hk
      exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hgap⟩
    · simp only [upd_ne _ _ _ _ hck]
      refine CpuOK.other h hQ hck hkc (fun _ _ => by simp [Store.set_def])
        (fun _ _ => by simp [Store.set_def])
        (fun j hj => setQ_ne Q _ (fun e => hj _ hlev (e.trans hi)))
        (fun τ => ?_) (fun τ => Or.inl (by simp [Store.set_def]))
      by_cases eτ : τ = (s.cpu k).l "pv"
      · subst eτ; exact Or.inr hloc
      · exact Or.inl (by simp [Store.set_def, eτ])

/-! ## The links -/

theorem inv_pc130 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 130) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t"),
               cpu := upd s.cpu k { s.cpu k with pc := 131 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := hK.iIns (by omega)
  have hlev := hK.pIns (by omega)
  have hn0 := hK.next0 (by omega)
  have ht0 := hK.tEnq (by omega)
  have hown : own (s.cpu k) ((s.cpu k).l "t") :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)))
  have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j := fun j => hQ.ownNQ k _ j hown (by unfold insDone; omega)
  have hoth := h.own_excl hown
  have hof0 : s.g "qof" ((s.cpu k).l "t") = 0 := Classical.byContradiction fun h0 =>
    hoff _ (hQ.ofMem ((s.cpu k).l "t") h0 (fun c hu => by
      by_cases hck : c = k
      · subst hck; unfold unlinked at hu; omega
      · have hC := hQ.cpus c
        obtain ⟨et, hu⟩ := hu
        by_cases h1 : 95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 98
        · exact (hoth c hck).1 (Or.inr (Or.inl ⟨et, et ▸ hC.tPop (by omega), by omega, by omega⟩))
        · exact (hoth c hck).2 ⟨et, by omega⟩)).2
  have hnil : Q ((s.cpu k).l "i") = [] := by
    have := hQ.chain ((s.cpu k).l "i"); rw [hK.head0 (by omega)] at this; exact this.zero
  have hprevt : s.g "qprev" ((s.cpu k).l "t") = (Q ((s.cpu k).l "i")).getLast?.getD 0 := by
    rw [hnil]; exact hK.prev0 (by omega)
  have hchain : Chain (fun a b => (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qnext" a = b)
      ((s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qhead" ((s.cpu k).l "i")) (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]) := by
    rw [hnil]; simp [Store.set_def]
    exact .cons ht0 hn0 .nil
  have hlastn : (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]).getLast? = some ((s.cpu k).l "t") := by simp
  refine Inv.mk' k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by lock_keep k h hp) (by simp [holding, hp]) (by role_keep k h hp) (by roles hp)
    (fun τ ho => Or.inl (by revert ho τ; roles hp))
    (fun τ hmv => absurd hmv (by simp [moving])) ⟨setQ Q ((s.cpu k).l "i") (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]), ?_⟩
  refine hQ.append k _ _ hoff hchain (fun j hj => by simp [Store.set_def, hj])
    (fun _ _ _ _ => by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [Store.set_def]) hprevt
    (by simp [linking]) (by simp [stale])
    (fun hni => absurd (by simp [insDone] : insDone { s.cpu k with pc := 131 } ((s.cpu k).l "t"))
      (by have := hni k; simpa only [upd_same] using this))
    hoth (fun _ => by simp [insDone]) (by roles_ne hp) (fun τ => by simp [moving])
    (by roles hp) (by roles_ne hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (by roles hp) (fun c => ?_)
  by_cases hck : c = k
  · subst hck; simp only [upd_same]
    have hk := hK
    (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all; done)
  · simp only [upd_ne _ _ _ _ hck]
    exact CpuOK.other h hQ hck hkc
      (fun j hj => by simp [Store.set_def]; intro e; exact absurd (e.trans hi) (hj _ hlev))
      (fun _ _ => by simp [Store.set_def])
      (fun j hj => setQ_ne Q _ (fun e => hj _ hlev (e.trans hi)))
      (fun τ => Or.inl (by simp [Store.set_def])) (fun τ => Or.inl (by simp [Store.set_def]))

theorem inv_pc51 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 51) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t"),
               cpu := upd s.cpu k { s.cpu k with pc := 52 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := hK.iIns (by omega)
  have hlev := hK.pRq (by omega)
  have hn0 := hK.next0 (by omega)
  have ht0 : (s.cpu k).l "t" ≠ 0 := by have := hK.t5 (by omega); omega
  have hmvk : moving (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, by omega⟩
  have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j := fun j => hQ.movNQ k _ j hmvk
  have hoth : ∀ c, c ≠ k → ¬ own (s.cpu c) ((s.cpu k).l "t") ∧ ¬ moving (s.cpu c) ((s.cpu k).l "t") :=
    fun c hck => ⟨h.movO k c _ hmvk, fun hm => hck (h.movU c k _ hm hmvk)⟩
  have hSt : s.g "state" ((s.cpu k).l "t") = RUNNABLE := (h.roles k).2.2.2.2 _ hmvk
  have hnil : Q ((s.cpu k).l "i") = [] := by
    have := hQ.chain ((s.cpu k).l "i"); rw [hK.head0 (by omega)] at this; exact this.zero
  have hprevt : s.g "qprev" ((s.cpu k).l "t") = (Q ((s.cpu k).l "i")).getLast?.getD 0 := by
    rw [hnil]; exact hK.prev0 (by omega)
  have hchain : Chain (fun a b => (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qnext" a = b)
      ((s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qhead" ((s.cpu k).l "i")) (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]) := by
    rw [hnil]; simp [Store.set_def]
    exact .cons ht0 hn0 .nil
  have hlastn : (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]).getLast? = some ((s.cpu k).l "t") := by simp
  refine Inv.mk' k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by lock_keep k h hp) (by simp [holding, hp]) (by role_eval) (by roles hp)
    (fun τ ho => absurd ho (by role_eval))
    (fun τ hmv => absurd hmv (by simp [moving])) ⟨setQ Q ((s.cpu k).l "i") (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]), ?_⟩
  refine hQ.append k _ _ hoff hchain (fun j hj => by simp [Store.set_def, hj])
    (fun _ _ _ _ => by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [Store.set_def]) hprevt
    (by simp [linking]) (by simp [stale])
    (fun _ => ⟨hSt, fun c hc => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; revert hc; role_eval
      · simp only [upd_ne _ _ _ _ hck] at hc; exact (hoth c hck).1 hc⟩)
    hoth (fun ho => absurd ho (by role_eval)) (by roles_ne hp) (fun τ => by simp [moving])
    (by roles hp) (by roles_ne hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (by roles hp) (fun c => ?_)
  by_cases hck : c = k
  · subst hck; simp only [upd_same]
    have hk := hK
    (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all; done)
  · simp only [upd_ne _ _ _ _ hck]
    exact CpuOK.other h hQ hck hkc
      (fun j hj => by simp [Store.set_def]; intro e; exact absurd (e.trans hi) (hj _ hlev))
      (fun _ _ => by simp [Store.set_def])
      (fun j hj => setQ_ne Q _ (fun e => hj _ hlev (e.trans hi)))
      (fun τ => Or.inl (by simp [Store.set_def])) (fun τ => Or.inl (by simp [Store.set_def]))

theorem inv_pc134 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 134) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t"),
               cpu := upd s.cpu k { s.cpu k with pc := 135 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := hK.iIns (by omega)
  have hlev := hK.pIns (by omega)
  have hn0 := hK.next0 (by omega)
  have ht0 := hK.tEnq (by omega)
  have hown : own (s.cpu k) ((s.cpu k).l "t") :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)))
  have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j := fun j => hQ.ownNQ k _ j hown (by unfold insDone; omega)
  have hoth := h.own_excl hown
  have hof0 : s.g "qof" ((s.cpu k).l "t") = 0 := Classical.byContradiction fun h0 =>
    hoff _ (hQ.ofMem ((s.cpu k).l "t") h0 (fun c hu => by
      by_cases hck : c = k
      · subst hck; unfold unlinked at hu; omega
      · have hC := hQ.cpus c
        obtain ⟨et, hu⟩ := hu
        by_cases h1 : 95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 98
        · exact (hoth c hck).1 (Or.inr (Or.inl ⟨et, et ▸ hC.tPop (by omega), by omega, by omega⟩))
        · exact (hoth c hck).2 ⟨et, by omega⟩)).2
  have hne : Q ((s.cpu k).l "i") ≠ [] := fun en => by
    have := hQ.chain ((s.cpu k).l "i"); rw [en] at this
    cases hq : s.g "qhead" ((s.cpu k).l "i") with
    | zero => exact hK.headNe (by omega) hq
    | succ m => rw [hq] at this; cases this
  obtain ⟨a, hl⟩ := getLast?_of_ne_nil hne
  have htl : (s.cpu k).l "tl" = a := (hK.tl (by omega)).trans (hQ.tail ((s.cpu k).l "i") a hl (fun c hc => by
    by_cases hck : c = k
    · subst hck; unfold stale at hc; omega
    · exact h.no_stale hQ hkc hlev c hck (hi ▸ hc)))
  have hain : a ∈ Q ((s.cpu k).l "i") := mem_of_getLast? hl
  have hloc : Loc s Q k a := ⟨hkc, Or.inl ⟨_, hlev, by rw [← hi]; exact hain⟩⟩
  have hta : (s.cpu k).l "t" ≠ a := fun ea => hoff _ (ea ▸ hain)
  have hprevt : s.g "qprev" ((s.cpu k).l "t") = (Q ((s.cpu k).l "i")).getLast?.getD 0 := by
    rw [hl, hK.prevTl (by omega), htl]; rfl
  rw [htl]
  have hchain : Chain (fun x b => (s.g.set "qnext" a ((s.cpu k).l "t")) "qnext" x = b)
      ((s.g.set "qnext" a ((s.cpu k).l "t")) "qhead" ((s.cpu k).l "i")) (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]) := by
    have : (s.g.set "qnext" a ((s.cpu k).l "t")) "qhead" ((s.cpu k).l "i") = s.g "qhead" ((s.cpu k).l "i") := by
      simp [Store.set_def]
    rw [this]
    exact (hQ.chain ((s.cpu k).l "i")).append_last (hQ.nodup ((s.cpu k).l "i")) hl
      (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Store.set_def]) ht0
      (by simp [Store.set_def, hta]; exact hn0)
  have hlastn : (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]).getLast? = some ((s.cpu k).l "t") := by simp
  refine Inv.mk' k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by lock_keep k h hp) (by simp [holding, hp]) (by role_keep k h hp) (by roles hp)
    (fun τ ho => Or.inl (by revert ho τ; roles hp))
    (fun τ hmv => absurd hmv (by simp [moving])) ⟨setQ Q ((s.cpu k).l "i") (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]), ?_⟩
  refine hQ.append k _ _ hoff hchain (by simp [Store.set_def])
    (fun j x hj hx => by
      simp [Store.set_def]; intro ea; subst ea
      exact absurd (hQ.disj _ _ _ hx hain) hj)
    (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [Store.set_def]) hprevt
    (by simp [linking]) (by simp [stale])
    (fun hni => absurd (by simp [insDone] : insDone { s.cpu k with pc := 135 } ((s.cpu k).l "t"))
      (by have := hni k; simpa only [upd_same] using this))
    hoth (fun _ => by simp [insDone]) (by roles_ne hp) (fun τ => by simp [moving])
    (by roles hp) (by roles_ne hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (by roles hp) (fun c => ?_)
  by_cases hck : c = k
  · subst hck; simp only [upd_same]
    have hk := hK
    (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all; done)
  · simp only [upd_ne _ _ _ _ hck]
    refine CpuOK.other h hQ hck hkc
      (fun _ _ => by simp [Store.set_def])
      (fun _ _ => by simp [Store.set_def])
      (fun j hj => setQ_ne Q _ (fun e => hj _ hlev (e.trans hi)))
      (fun τ => ?_) (fun τ => Or.inl (by simp [Store.set_def]))
    by_cases eτ : τ = a
    · subst eτ; exact Or.inr hloc
    · exact Or.inl (by simp [Store.set_def, eτ])

theorem inv_pc55 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 55) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t"),
               cpu := upd s.cpu k { s.cpu k with pc := 56 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hi := hK.iIns (by omega)
  have hlev := hK.pRq (by omega)
  have hn0 := hK.next0 (by omega)
  have ht0 : (s.cpu k).l "t" ≠ 0 := by have := hK.t5 (by omega); omega
  have hmvk : moving (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, by omega⟩
  have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j := fun j => hQ.movNQ k _ j hmvk
  have hoth : ∀ c, c ≠ k → ¬ own (s.cpu c) ((s.cpu k).l "t") ∧ ¬ moving (s.cpu c) ((s.cpu k).l "t") :=
    fun c hck => ⟨h.movO k c _ hmvk, fun hm => hck (h.movU c k _ hm hmvk)⟩
  have hSt : s.g "state" ((s.cpu k).l "t") = RUNNABLE := (h.roles k).2.2.2.2 _ hmvk
  have hne : Q ((s.cpu k).l "i") ≠ [] := fun en => by
    have := hQ.chain ((s.cpu k).l "i"); rw [en] at this
    cases hq : s.g "qhead" ((s.cpu k).l "i") with
    | zero => exact hK.headNe (by omega) hq
    | succ m => rw [hq] at this; cases this
  obtain ⟨a, hl⟩ := getLast?_of_ne_nil hne
  have htl : (s.cpu k).l "tl" = a := (hK.tl (by omega)).trans (hQ.tail ((s.cpu k).l "i") a hl (fun c hc => by
    by_cases hck : c = k
    · subst hck; unfold stale at hc; omega
    · exact h.no_stale hQ hkc hlev c hck (hi ▸ hc)))
  have hain : a ∈ Q ((s.cpu k).l "i") := mem_of_getLast? hl
  have hloc : Loc s Q k a := ⟨hkc, Or.inl ⟨_, hlev, by rw [← hi]; exact hain⟩⟩
  have hta : (s.cpu k).l "t" ≠ a := fun ea => hoff _ (ea ▸ hain)
  have hprevt : s.g "qprev" ((s.cpu k).l "t") = (Q ((s.cpu k).l "i")).getLast?.getD 0 := by
    rw [hl, hK.prevTl (by omega), htl]; rfl
  rw [htl]
  have hchain : Chain (fun x b => (s.g.set "qnext" a ((s.cpu k).l "t")) "qnext" x = b)
      ((s.g.set "qnext" a ((s.cpu k).l "t")) "qhead" ((s.cpu k).l "i")) (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]) := by
    have : (s.g.set "qnext" a ((s.cpu k).l "t")) "qhead" ((s.cpu k).l "i") = s.g "qhead" ((s.cpu k).l "i") := by
      simp [Store.set_def]
    rw [this]
    exact (hQ.chain ((s.cpu k).l "i")).append_last (hQ.nodup ((s.cpu k).l "i")) hl
      (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Store.set_def]) ht0
      (by simp [Store.set_def, hta]; exact hn0)
  have hlastn : (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]).getLast? = some ((s.cpu k).l "t") := by simp
  refine Inv.mk' k _ _ h (by simp [Store.set_def]) (by simp [Store.set_def]) rfl
    (by lock_keep k h hp) (by simp [holding, hp]) (by role_eval) (by roles hp)
    (fun τ ho => absurd ho (by role_eval))
    (fun τ hmv => absurd hmv (by simp [moving])) ⟨setQ Q ((s.cpu k).l "i") (Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"]), ?_⟩
  refine hQ.append k _ _ hoff hchain (by simp [Store.set_def])
    (fun j x hj hx => by
      simp [Store.set_def]; intro ea; subst ea
      exact absurd (hQ.disj _ _ _ hx hain) hj)
    (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])
    (by simp [Store.set_def]) (by simp [Store.set_def]) hprevt
    (by simp [linking]) (by simp [stale])
    (fun _ => ⟨hSt, fun c hc => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; revert hc; role_eval
      · simp only [upd_ne _ _ _ _ hck] at hc; exact (hoth c hck).1 hc⟩)
    hoth (fun ho => absurd ho (by role_eval)) (by roles_ne hp) (fun τ => by simp [moving])
    (by roles hp) (by roles_ne hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (by roles hp) (fun c => ?_)
  by_cases hck : c = k
  · subst hck; simp only [upd_same]
    have hk := hK
    (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all; done)
  · simp only [upd_ne _ _ _ _ hck]
    refine CpuOK.other h hQ hck hkc
      (fun _ _ => by simp [Store.set_def])
      (fun _ _ => by simp [Store.set_def])
      (fun j hj => setQ_ne Q _ (fun e => hj _ hlev (e.trans hi)))
      (fun τ => ?_) (fun τ => Or.inl (by simp [Store.set_def]))
    by_cases eτ : τ = a
    · subst eτ; exact Or.inr hloc
    · exact Or.inl (by simp [Store.set_def, eτ])

end Scheduler.RunQueue2
