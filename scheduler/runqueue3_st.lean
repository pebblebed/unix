-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_fr

/-!
# scheduler/runqueue3_st.lean

The steps of scheduler/runqueue3.lean's program on a state word: the
wake CAS (pc 10), the claim CAS (46), the block store (57) and the
enqueue's RUNNABLE store (176). Each keeps the invariant of
scheduler/runqueue3_inv.lean (`inv_pcN`), by `Inv.state_step`: the
CPU that writes a thread's state word is the only one that owns or
moves the thread, before and after.
-/

set_option warningAsError true
set_option maxRecDepth 4000

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-- `RoleOK` survives a change of state words of threads this CPU
neither owns nor moves. -/
theorem RoleOK.congr {g g' : Store} {c : Cpu} (h : RoleOK g c)
    (hs : ∀ τ, own c τ ∨ moving c τ → g' "state" τ = g "state" τ) : RoleOK g' c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun τ ha => ?_, fun τ hp => ?_, fun τ hr => ?_, fun τ hp => ?_, fun τ hm => ?_⟩
  · rw [hs τ (Or.inl (Or.inl ha))]; exact h1 τ ha
  · rw [hs τ (Or.inl (Or.inr (Or.inl hp)))]; exact h2 τ hp
  · rw [hs τ (Or.inl (Or.inr (Or.inr (Or.inl hr))))]; exact h3 τ hr
  · have ho : own c τ := by
      rcases hp with hp | hp
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
    rw [hs τ (Or.inl ho)]; exact h4 τ hp
  · rw [hs τ (Or.inr hm)]; exact h5 τ hm

theorem RoleOK.own_ne_blocked {g : Store} {c : Cpu} (h : RoleOK g c) {τ : Nat}
    (ho : own c τ ∨ moving c τ) : g "state" τ ≠ BLOCKED := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases ho with (ho | ho | ho | ho | ho) | ho
  · rw [h1 τ ho]; decide
  · rw [h2 τ ho]; decide
  · rw [h3 τ ho]; decide
  · rcases h4 τ (Or.inl ho) with e | e <;> rw [e] <;> decide
  · rcases h4 τ (Or.inr ho) with e | e <;> rw [e] <;> decide
  · rw [h5 τ ho]; decide

/-- The owner of a thread is the only CPU that owns or moves it. -/
theorem Inv.own_excl {s : Sys n} (h : Inv s) {k : Fin n} {τ : Nat} (hk : own (s.cpu k) τ) :
    ∀ c, c ≠ k → ¬ own (s.cpu c) τ ∧ ¬ moving (s.cpu c) τ :=
  fun c hck => ⟨fun ho => hck (h.ownU c k τ ho hk), fun hm => h.movO c k τ hm hk⟩

/-- A store of `v0` to `state[t0]` by CPU `k`, which alone owns `t0`
before or after and moves nothing. -/
theorem Inv.state_step {s : Sys n} (k : Fin n) (c' : Cpu) (t0 v0 : Nat) (h : Inv s)
    {Q : Nat → List Nat} (hQ : QOK s Q)
    (hid : c'.id = (s.cpu k).id)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "q")) (s.g "lk_next" (c'.l "q")) c')
    (hhold : holding c' →
      holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "q" = (s.cpu k).l "q")
    (hoth : ∀ c, c ≠ k → ¬ own (s.cpu c) t0 ∧ ¬ moving (s.cpu c) t0)
    (hown : ∀ τ, τ ≠ t0 → (own c' τ ↔ own (s.cpu k) τ))
    (hnm : ∀ τ, ¬ moving c' τ ∧ ¬ moving (s.cpu k) τ)
    (hpop : ∀ τ, τ ≠ t0 → popped (s.cpu k) τ → popped c' τ)
    (hins : ∀ τ, τ ≠ t0 → insDone (s.cpu k) τ → insDone c' τ)
    (hstale : ∀ i, stale (s.cpu k) i → stale c' i)
    (hprev : ∀ b, b ≠ 0 → prevStale (s.cpu k) b → prevStale c' b)
    (hlink : ∀ τ, linking (s.cpu k) τ → linking c' τ)
    (hunl : ∀ τ, unlinked (s.cpu k) τ → unlinked c' τ)
    (hrole : RoleOK (s.g.set "state" t0 v0) c')
    (hact : v0 = WAKING ∨ v0 = RUNNING → own c' t0)
    (hmemS : ∀ i, t0 ∈ Q i → (∀ c, ¬ insDone (upd s.cpu k c' c) t0) →
      v0 = RUNNABLE ∧ ¬ own c' t0)
    (hrunQ : v0 = RUNNABLE → (∃ i, t0 ∈ Q i) ∨ popped c' t0)
    (hownNQ : own c' t0 → ¬ insDone c' t0 → ∀ i, t0 ∉ Q i)
    (hcpu : CpuOK s.g Q c') :
    Inv { s with g := s.g.set "state" t0 v0, cpu := upd s.cpu k c' } := by
  have hg : ∀ (a : String) (i : Nat), a ≠ "state" → (s.g.set "state" t0 v0) a i = s.g a i :=
    fun a i ha => by simp [Store.set_def, ha]
  have hst : ∀ τ, τ ≠ t0 → (s.g.set "state" t0 v0) "state" τ = s.g "state" τ :=
    fun τ hτ => by simp [Store.set_def, hτ]
  have hst0 : (s.g.set "state" t0 v0) "state" t0 = v0 := by simp [Store.set_def]
  have hcg : ∀ c, CpuOK s.g Q c → CpuOK (s.g.set "state" t0 v0) Q c := fun c hc =>
    hc.congr (fun _ _ _ => hg _ _ (by decide)) (fun _ _ _ => hg _ _ (by decide))
      (fun _ _ _ => rfl)
      (fun _ => ⟨hg _ _ (by decide), hg _ _ (by decide), hg _ _ (by decide),
                 hg _ _ (by decide)⟩)
      (fun _ _ => hg _ _ (by decide))
  have hqh : ∀ i, (s.g.set "state" t0 v0) "qhead" i = s.g "qhead" i := fun i => hg _ _ (by decide)
  have hqn : ∀ i, (s.g.set "state" t0 v0) "qnext" i = s.g "qnext" i := fun i => hg _ _ (by decide)
  have hqt : ∀ i, (s.g.set "state" t0 v0) "qtail" i = s.g "qtail" i := fun i => hg _ _ (by decide)
  have hqp : ∀ i, (s.g.set "state" t0 v0) "qprev" i = s.g "qprev" i := fun i => hg _ _ (by decide)
  have hqo : ∀ i, (s.g.set "state" t0 v0) "qof" i = s.g "qof" i := fun i => hg _ _ (by decide)
  have hql : ∀ i, (s.g.set "state" t0 v0) "qlv" i = s.g "qlv" i := fun i => hg _ _ (by decide)
  refine ⟨ids_upd k c' h.ids hid,
    LockInv.local k c' _ h.lock (fun q => ⟨hg _ _ (by decide), hg _ _ (by decide)⟩) hlk hhold,
    fun c => ?_, fun τ hs => ?_, fun c c'' τ h1 h2 => ?_, fun c c'' τ h1 h2 => ?_,
    fun c c'' τ h1 h2 => ?_,
    fun τ => by show (s.g.set "state" t0 v0) "prio" τ < NPRIO; rw [hg _ _ (by decide)]; exact h.prio τ,
    Q, ?_⟩
  · -- roles
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hrole
    · simp only [upd_ne _ _ _ _ hck]
      refine (h.roles c).congr fun τ ho => hst τ fun e => ?_
      subst e
      rcases ho with ho | ho
      · exact (hoth c hck).1 ho
      · exact (hoth c hck).2 ho
  · -- an active thread has an owner
    show ∃ c, own (upd s.cpu k c' c) τ
    by_cases hτ : τ = t0
    · subst hτ
      exact ⟨k, by simp only [upd_same]; exact hact (by rw [← hst0]; exact hs)⟩
    · have hs' : s.g "state" τ = WAKING ∨ s.g "state" τ = RUNNING := by
        rw [← hst τ hτ]; exact hs
      exact ex_upd (P := fun c => own c τ) (h.actO τ hs') (hown τ hτ).2
  · -- one owner
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      by_cases hτ : τ = t0
      · subst hτ; exact absurd h2 (hoth c'' hck').1
      · exact h.ownU _ _ τ ((hown τ hτ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      by_cases hτ : τ = t0
      · subst hτ; exact absurd h1 (hoth c hck).1
      · exact h.ownU _ _ τ h1 ((hown τ hτ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · -- a moved thread has no owner
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at h1; exact (hnm τ).1 h1
    · simp only [upd_ne _ _ _ _ hck] at h1
      by_cases hck' : c'' = k
      · subst hck'; simp only [upd_same] at h2
        by_cases hτ : τ = t0
        · subst hτ; exact (hoth c hck).2 h1
        · exact h.movO _ _ τ h1 ((hown τ hτ).1 h2)
      · simp only [upd_ne _ _ _ _ hck'] at h2; exact h.movO _ _ τ h1 h2
  · -- one mover
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at h1; exact absurd h1 (hnm τ).1
    · by_cases hck' : c'' = k
      · subst hck'; simp only [upd_same] at h2; exact absurd h2 (hnm τ).1
      · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.movU _ _ τ h1 h2
  · exact {
      chain := hQ.chain_fr k _ _ hqh (fun _ a _ => hqn a)
      nodup := hQ.nodup
      disj := hQ.disj
      tail := hQ.tail_fr k _ _ hqt hstale
      mirror := hQ.mirror_fr k _ _ (fun _ b _ => hqp b) hprev
      memOf := hQ.memOf_fr k _ _ (fun _ τ _ hnl =>
        ⟨⟨hqo τ, hql τ⟩, fun hl => hnl (hlink τ hl)⟩)
      ofMem := hQ.ofMem_fr k _ _ (fun τ _ => ⟨⟨hqo τ, hql τ⟩, hunl τ⟩)
      memS := fun i τ hm hni => by
        show (s.g.set "state" t0 v0) "state" τ = RUNNABLE ∧ ∀ c, ¬ own (upd s.cpu k c' c) τ
        by_cases hτ : τ = t0
        · subst hτ
          obtain ⟨e, hno⟩ := hmemS i hm hni
          refine ⟨by rw [hst0]; exact e, fun c hc => ?_⟩
          by_cases hck : c = k
          · subst hck; simp only [upd_same] at hc; exact hno hc
          · simp only [upd_ne _ _ _ _ hck] at hc; exact (hoth c hck).1 hc
        · obtain ⟨e, hno⟩ := hQ.memS i τ hm
            (no_upd (P := fun c => insDone c τ) hni (hins τ hτ))
          refine ⟨by rw [hst τ hτ]; exact e, fun c hc => ?_⟩
          by_cases hck : c = k
          · subst hck; simp only [upd_same] at hc; exact hno c ((hown τ hτ).1 hc)
          · simp only [upd_ne _ _ _ _ hck] at hc; exact hno c hc
      runQ := fun τ hs => by
        show (∃ i, τ ∈ Q i) ∨ (∃ c, popped (upd s.cpu k c' c) τ) ∨
          ∃ c, moving (upd s.cpu k c' c) τ
        by_cases hτ : τ = t0
        · subst hτ
          rcases hrunQ (by rw [← hst0]; exact hs) with hm | hpp
          · exact Or.inl hm
          · exact Or.inr (Or.inl ⟨k, by simp only [upd_same]; exact hpp⟩)
        · rcases hQ.runQ τ (by rw [← hst τ hτ]; exact hs) with hm | hc | hc
          · exact Or.inl hm
          · exact Or.inr (Or.inl (ex_upd (P := fun c => popped c τ) hc (hpop τ hτ)))
          · exact Or.inr (Or.inr (ex_upd (P := fun c => moving c τ) hc
              (fun hm => absurd hm (hnm τ).2)))
      ownNQ := fun c τ i ho hni => by
        by_cases hck : c = k
        · subst hck; simp only [upd_same] at ho hni
          by_cases hτ : τ = t0
          · subst hτ; exact hownNQ ho hni i
          · exact hQ.ownNQ c τ i ((hown τ hτ).1 ho) (fun hi => hni (hins τ hτ hi))
        · simp only [upd_ne _ _ _ _ hck] at ho hni; exact hQ.ownNQ c τ i ho hni
      movNQ := hQ.movNQ_fr k _ (fun τ hm => absurd hm (hnm τ).1)
      cpus := all_upd (s := { s with g := s.g.set "state" t0 v0 })
        (P := fun c => CpuOK (s.g.set "state" t0 v0) Q c) (fun c => hcg _ (hQ.cpus c))
        (hcg _ hcpu) }

/-- An obligation about `k`'s roles for a thread other than the one
whose state word is written. -/
macro "roles_ne" hp:ident : tactic =>
  `(tactic| (
      intro x hx
      (simp [own, arr, popped, run, pre, enq, moving, insDone, stale, prevStale, linking,
             unlinked, BLOCKED, $hp:ident, upd_apply]) <;>
        first | omega | (simp_all; done)))

/-- A fact about the new CPU's roles, by evaluation. -/
macro "role_eval" : tactic =>
  `(tactic| (
      (simp [RoleOK, own, arr, popped, run, pre, enq, moving, insDone, BLOCKED, RUNNING,
             RUNNABLE, WAKING, Store.set_def, upd_apply]) <;>
        first | omega | (simp_all; done)))

/-! ## The four steps -/

theorem inv_pc10 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 10) : Inv (step prog s k v) := by
  by_cases hc : s.g "state" ((s.cpu k).l "t") = 0
  · have e : step prog s k v =
        { s with g := s.g.set "state" ((s.cpu k).l "t") 3,
                 cpu := upd s.cpu k { s.cpu k with pc := 11, l := upd (s.cpu k).l "old" 0 } } := by
      step_simp hp; simp [hc]
    rw [e]
    obtain ⟨Q, hQ⟩ := h.q
    have hfree : ∀ c, ¬ own (s.cpu c) ((s.cpu k).l "t") ∧ ¬ moving (s.cpu c) ((s.cpu k).l "t") := fun c =>
      ⟨fun ho => (h.roles c).own_ne_blocked (Or.inl ho) hc,
       fun hm => (h.roles c).own_ne_blocked (Or.inr hm) hc⟩
    have hoff : ∀ i, ((s.cpu k).l "t") ∉ Q i := fun i hm => by
      have := (hQ.memS i _ hm (fun c hi => (hfree c).1 (insDone_own hi))).1
      rw [hc] at this; exact absurd this (by decide)
    refine Inv.state_step k _ _ _ h hQ rfl (by lock_keep k h hp) (by simp [holding, hp])
      (fun c _ => hfree c) (by roles_ne hp) (fun τ => ⟨by simp [moving], by simp [moving, hp]⟩)
      (by roles_ne hp) (by roles_ne hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
      (by role_eval) (fun _ => by role_eval) (fun i hm _ => absurd hm (hoff i))
      (fun e => absurd e (by decide)) (fun _ _ i => hoff i) ?_
    have hk := hQ.cpus k
    (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all; done)
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 11, l := upd (s.cpu k).l "old" (s.g "state" ((s.cpu k).l "t")) } } := by
      step_simp hp; simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc46 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 46) : Inv (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have ht0 := hK.tPop (Or.inr hp)
  have hpopd : popped (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, ht0, by omega, by omega⟩
  have hst : s.g "state" ((s.cpu k).l "t") = 2 := (h.roles k).2.1 _ hpopd
  have e : step prog s k v =
      { s with g := s.g.set "state" ((s.cpu k).l "t") 1,
               cpu := upd s.cpu k { s.cpu k with pc := 47, l := upd (s.cpu k).l "old" 2 } } := by
    step_simp hp; simp [hst]
  rw [e]
  have hown : own (s.cpu k) ((s.cpu k).l "t") := Or.inr (Or.inl hpopd)
  have hoff : ∀ i, ((s.cpu k).l "t") ∉ Q i := fun i => hQ.ownNQ k _ i hown (by unfold insDone; omega)
  refine Inv.state_step k _ _ _ h hQ rfl (by lock_keep k h hp) (by simp [holding, hp])
    (h.own_excl hown) (by roles_ne hp) (fun τ => ⟨by simp [moving], by simp [moving, hp]⟩)
    (by roles_ne hp) (by roles_ne hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (by role_eval) (fun _ => by role_eval) (fun i hm _ => absurd hm (hoff i))
    (fun e => absurd e (by decide)) (fun _ _ i => hoff i) ?_
  have hk := hK
  (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all [RUNNABLE]; done)

theorem inv_pc57 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 57) : Inv (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have ht0 := hK.tRun (by omega)
  have e : step prog s k v =
      { s with g := s.g.set "state" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 58 } } := by
    step_simp hp
  rw [e]
  have hown : own (s.cpu k) ((s.cpu k).l "t") := Or.inr (Or.inr (Or.inl ⟨rfl, ht0, Or.inl (by omega)⟩))
  have hoff : ∀ i, ((s.cpu k).l "t") ∉ Q i := fun i => hQ.ownNQ k _ i hown (by unfold insDone; omega)
  refine Inv.state_step k _ _ _ h hQ rfl (by lock_keep k h hp) (by simp [holding, hp])
    (h.own_excl hown) (by roles_ne hp) (fun τ => ⟨by simp [moving], by simp [moving, hp]⟩)
    (by roles_ne hp) (by roles_ne hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (by role_eval) (fun e => absurd e (by decide)) (fun i hm _ => absurd hm (hoff i))
    (fun e => absurd e (by decide)) (fun _ _ i => hoff i) ?_
  have hk := hK
  (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all; done)

theorem inv_pc176 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 176) : Inv (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := h.q
  have hK := hQ.cpus k
  have hlast := hK.last (by omega)
  have e : step prog s k v =
      { s with g := s.g.set "state" ((s.cpu k).l "t") (2),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 177 } } := by
    step_simp hp
  rw [e]
  have hown : own (s.cpu k) ((s.cpu k).l "t") :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)))
  refine Inv.state_step k _ _ _ h hQ rfl (by lock_keep k h hp) (by simp [holding, hp])
    (h.own_excl hown) (by roles_ne hp) (fun τ => ⟨by simp [moving], by simp [moving, hp]⟩)
    (by roles_ne hp) (by roles_ne hp) (by roles hp) (by roles hp) (by roles hp) (by roles hp)
    (by role_eval) (fun e => absurd e (by decide)) (fun _ _ _ => ⟨rfl, by role_eval⟩)
    (fun _ => Or.inl ⟨_, mem_of_getLast? hlast⟩) (fun ho => absurd ho (by role_eval)) ?_
  have hk := hK
  (cpu_eval hp hk) <;> first | exact hk | omega | (simp_all; done)

end Scheduler.RunQueue3
