-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_fr

/-!
# scheduler/runqueue3_lock.lean

The steps of scheduler/runqueue3.lean's program on the lock words:
the three fetch-adds that take a ticket (pcs 81, 20, 154) and the
five that serve the next (89, 108, 143, 48, 186). Each keeps the
invariant of scheduler/runqueue3_inv.lean (`inv_pcN`). The list
facts do not read the lock words (`QOK.g_congr`), and the lock
invariant is the first runqueue.lean's, taken and served.

And the steps on the words no clause of the lists reads: a lending
count's fetch-add (67, 69), the releaser's store of need-resched
(72), and the arrival's store of its thread's base (13), which is a
level because the choice was (`bp13`).
-/

set_option warningAsError true
set_option maxRecDepth 4000

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-- Two stores that agree off the lock words and the words no clause
of the lists reads: the lending counts, need-resched, the bases (a
base is read as a level: `Inv.frame` asks for the bound), and the
requeue's count of loans taken back. -/
def SameQ (g g' : Store) : Prop :=
  ∀ a i, a ≠ "lk_next" → a ≠ "lk_owner" → a ≠ "lent" → a ≠ "back" → a ≠ "need_resched" →
    a ≠ "prio" → a ≠ "qback" → g' a i = g a i

theorem CpuOK.g_congr {g g' : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c)
    (hs : SameQ g g') : CpuOK g' Q c := by
  have e1 : ∀ i, g' "qof" i = g "qof" i := fun i => hs _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 : ∀ i, g' "qlv" i = g "qlv" i := fun i => hs _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 : ∀ i, g' "qprev" i = g "qprev" i := fun i => hs _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e4 : ∀ i, g' "qnext" i = g "qnext" i := fun i => hs _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e5 : ∀ i, g' "qhead" i = g "qhead" i := fun i => hs _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e6 : ∀ i, g' "qtail" i = g "qtail" i := fun i => hs _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [cpuOK_iff, found, notFound, emptyBelow, e1, e2, e3, e4, e5, e6] at h ⊢
  exact h

theorem RoleOK.g_congr {g g' : Store} {c : Cpu} (h : RoleOK g c) (hs : SameQ g g') :
    RoleOK g' c := by
  have e : ∀ i, g' "state" i = g "state" i := fun i => hs _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [RoleOK, e] at h ⊢; exact h

theorem QOK.g_congr {s : Sys n} {Q : Nat → List Nat} (h : QOK s Q) {g' : Store}
    (hs : SameQ s.g g') : QOK { s with g := g' } Q where
  chain := fun i => by
    show Chain (Nxt _) (g' "qhead" i) (Q i)
    rw [hs _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (h.chain i).congr_on fun a _ b => by simp [Nxt, hs "qnext" a (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  nodup := h.nodup
  disj := h.disj
  tail := fun i a hl hns => by
    show g' "qtail" i = a; rw [hs _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.tail i a hl hns
  mirror := fun i l1 b l2 e hns => by
    show g' "qprev" b = _; rw [hs _ b (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.mirror i l1 b l2 e hns
  memOf := fun q p τ hp hm hns => by
    show g' "qof" τ = _ ∧ g' "qlv" τ = _
    rw [hs _ τ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs _ τ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.memOf q p τ hp hm hns
  ofMem := fun τ h0 hns => by
    have e1 := hs "qof" τ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e2 := hs "qlv" τ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    show g' "qlv" τ < _ ∧ τ ∈ Q ((g' "qof" τ - 1) * NPRIO + g' "qlv" τ)
    rw [e1, e2]; exact h.ofMem τ (by rw [← e1]; exact h0) hns
  memS := fun i τ hm hni => by
    show g' "state" τ = RUNNABLE ∧ _
    rw [hs _ τ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.memS i τ hm hni
  runQ := fun τ hst => h.runQ τ (by rw [← hs "state" τ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hst)
  ownNQ := h.ownNQ
  movNQ := h.movNQ
  cpus := fun c => (h.cpus c).g_congr hs

/-- A step that changes CPU `k` and the lock words only, `k`'s roles
as they were. -/
theorem Inv.frame {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hs : SameQ s.g g')
    (hpr : ∀ τ, g' "prio" τ < NPRIO)
    (hid : c'.id = (s.cpu k).id)
    (hown : ∀ τ, own c' τ ↔ own (s.cpu k) τ)
    (hpop : ∀ τ, popped c' τ ↔ popped (s.cpu k) τ)
    (hmov : ∀ τ, moving c' τ ↔ moving (s.cpu k) τ)
    (hins : ∀ τ, insDone (s.cpu k) τ → insDone c' τ)
    (hstale : ∀ i, stale (s.cpu k) i → stale c' i)
    (hprev : ∀ b, b ≠ 0 → prevStale (s.cpu k) b → prevStale c' b)
    (hlink : ∀ τ, linking (s.cpu k) τ → linking c' τ)
    (hunl : ∀ τ, unlinked (s.cpu k) τ → unlinked c' τ)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' })
    (hrole : RoleOK s.g c')
    (hcpu : ∀ Q, QOK s Q → CpuOK s.g Q c') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨Q, hQ⟩ := h.q
  have est : ∀ τ, g' "state" τ = s.g "state" τ := fun τ => hs _ τ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨ids_upd k c' h.ids hid, hlock,
          all_upd (s := { s with g := g' }) (P := fun c => RoleOK g' c)
            (fun c => (h.roles c).g_congr hs) (hrole.g_congr hs),
          fun τ hst => ?_, fun c c'' τ h1 h2 => ?_, fun c c'' τ h1 h2 => ?_,
          movU_upd k c' h.movU hmov, hpr, Q,
          (hQ.g_congr hs).local k c' hown hpop hmov hins hstale hprev hlink hunl
            ((hcpu Q hQ).g_congr hs)⟩
  · exact ex_upd (P := fun c => own c τ) (h.actO τ (by rw [← est]; exact hst)) (hown τ).2
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact h.ownU _ _ τ ((hown τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact h.ownU _ _ τ h1 ((hown τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · subst hck; subst hck'; simp only [upd_same] at h1 h2; exact moving_not_own h1 h2
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact h.movO _ _ τ ((hmov τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact h.movO _ _ τ h1 ((hown τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.movO _ _ τ h1 h2

theorem LockCpu.next_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c) :
    LockCpu owner (next + 1) c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, hF, hC⟩
  have := hH hh; omega

theorem LockCpu.owner_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c)
    (hne : holding c → c.l "tk" ≠ owner) : LockCpu (owner + 1) next c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, fun hf => ?_, fun hc => ?_⟩
  · have := hH hh; have := hne hh; omega
  · have := hF hf; omega
  · have := hC hc; have := hne (holding_of_inCrit hc); omega

/-- Taking a ticket: `k` gets `lk_next[q]`, which no holder of `q` has. -/
theorem LockInv.take {s : Sys n} (k : Fin n) (c' : Cpu) (h : LockInv s)
    (hq : c'.l "q" = (s.cpu k).l "q")
    (htk : c'.l "tk" = s.g "lk_next" ((s.cpu k).l "q"))
    (hnc : ¬ inCrit c') (hnf : ¬ freshSv c') :
    LockInv { s with g := s.g.set "lk_next" ((s.cpu k).l "q")
                              (s.g "lk_next" ((s.cpu k).l "q") + 1),
                     cpu := upd s.cpu k c' } := by
  obtain ⟨l1, l2, l3⟩ := h
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hqq => ?_⟩
  · simp [Store.set_def]
    by_cases hq' : q = (s.cpu k).l "q"
    · subst hq'; simp; have := l1 ((s.cpu k).l "q"); omega
    · simp [hq']; exact l1 q
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have := l1 ((s.cpu c).l "q")
      refine ⟨fun _ => ?_, fun hf => absurd hf hnf, fun hc => absurd hc hnc⟩
      simp [Store.set_def, hq, htk]; omega
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq' : (s.cpu c).l "q" = (s.cpu k).l "q"
      · simp [Store.set_def, hq']; rw [hq'] at this; exact this.next_succ
      · simp [Store.set_def, hq']; exact this
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hqq ⊢
      have := ((l2 c'').1 hc'').2; rw [← hqq, hq] at this; omega
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hqq ⊢
      have := ((l2 c).1 hc).2; rw [hqq, hq] at this; omega
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hqq ⊢
      exact l3 c c'' hne hc hc'' hqq

/-- Serving the next ticket: `k` held `lk_owner[q]`; every other
holder's ticket is above it. -/
theorem LockInv.serve {s : Sys n} (k : Fin n) (c' : Cpu) (h : LockInv s)
    (hkc : inCrit (s.cpu k)) (hnh : ¬ holding c') (hnf : ¬ freshSv c') :
    LockInv { s with g := s.g.set "lk_owner" ((s.cpu k).l "q")
                              (s.g "lk_owner" ((s.cpu k).l "q") + 1),
                     cpu := upd s.cpu k c' } := by
  obtain ⟨l1, l2, l3⟩ := h
  have hkh : holding (s.cpu k) := holding_of_inCrit hkc
  have hke : (s.cpu k).l "tk" = s.g "lk_owner" ((s.cpu k).l "q") := (l2 k).2.2 hkc
  have hkn : (s.cpu k).l "tk" < s.g "lk_next" ((s.cpu k).l "q") := ((l2 k).1 hkh).2
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hqq => ?_⟩
  · simp [Store.set_def]
    by_cases hq' : q = (s.cpu k).l "q"
    · subst hq'; simp; omega
    · simp [hq']; exact l1 q
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact ⟨fun hh => absurd hh hnh, fun hf => absurd hf hnf,
             fun hc => absurd (holding_of_inCrit hc) hnh⟩
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq' : (s.cpu c).l "q" = (s.cpu k).l "q"
      · simp [Store.set_def, hq']; rw [hq'] at this
        apply this.owner_succ
        intro hh heq
        exact l3 c k hck hh hkh hq' (heq.trans hke.symm)
      · simp [Store.set_def, hq']; exact this
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same] at hc; exact absurd hc hnh
    · subst hck'; simp only [upd_same] at hc''; exact absurd hc'' hnh
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hqq ⊢
      exact l3 c c'' hne hc hc'' hqq

/-- A step on the lock words: the obligations of `Inv.frame` by
evaluation at the pc, the lock invariant given. -/
macro "frame_step" k:ident h:ident hp:ident lk:term : tactic =>
  `(tactic| (
      obtain ⟨Q0, hQ0⟩ := ($h).q
      have hk := hQ0.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply] at hk
      refine Inv.frame $k _ _ $h
        (fun a i h1 h2 h3 h4 h5 h6 h7 => by simp [Store.set_def, h1, h2, h3, h4, h5, h6, h7])
        (fun τ => by simpa [Store.set_def] using ($h).prio τ) rfl
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $lk ?_ ?_
      · intro τ
        (simp [own, arr, popped, run, pre, enq, BLOCKED, $hp:ident, upd_apply]) <;>
          first | omega | (simp_all; done)
      · intro τ; (simp [popped, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [moving, $hp:ident, upd_apply]
      · intro τ; simp [insDone, $hp:ident, upd_apply]
      · intro i; (simp [stale, $hp:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [prevStale, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [linking, $hp:ident, upd_apply]
      · intro τ; simp [unlinked, $hp:ident, upd_apply]
      · have hr := ($h).roles $k
        (simp [RoleOK, arr, popped, run, pre, enq, moving, BLOCKED, $hp:ident, upd_apply] at hr ⊢) <;>
          first | exact hr | (simp_all; done)
      · intro Q hQ
        have hf := hQ.cpus $k
        (simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply] at hf ⊢) <;>
          first | exact hf | omega | (simp_all; done)))

/-- `frame_step` with the bound on the bases given. -/
macro "frame_stepP" k:ident h:ident hp:ident lk:term:max pr:term:max : tactic =>
  `(tactic| (
      obtain ⟨Q0, hQ0⟩ := ($h).q
      have hk := hQ0.cpus $k
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply] at hk
      refine Inv.frame $k _ _ $h
        (fun a i h1 h2 h3 h4 h5 h6 h7 => by simp [Store.set_def, h1, h2, h3, h4, h5, h6, h7])
        $pr rfl
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $lk ?_ ?_
      · intro τ
        (simp [own, arr, popped, run, pre, enq, BLOCKED, $hp:ident, upd_apply]) <;>
          first | omega | (simp_all; done)
      · intro τ; (simp [popped, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [moving, $hp:ident, upd_apply]
      · intro τ; simp [insDone, $hp:ident, upd_apply]
      · intro i; (simp [stale, $hp:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [prevStale, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [linking, $hp:ident, upd_apply]
      · intro τ; simp [unlinked, $hp:ident, upd_apply]
      · have hr := ($h).roles $k
        (simp [RoleOK, arr, popped, run, pre, enq, moving, BLOCKED, $hp:ident, upd_apply] at hr ⊢) <;>
          first | exact hr | (simp_all; done)
      · intro Q hQ
        have hf := hQ.cpus $k
        (simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply] at hf ⊢) <;>
          first | exact hf | omega | (simp_all; done)))

/-! ## The lock's steps -/

theorem inv_pc81 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 81) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 82, l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (LockInv.take k _ h.lock (by simp) (by simp)
    (by simp [inCrit]) (by simp [freshSv]))

theorem inv_pc20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 20) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 21, l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (LockInv.take k _ h.lock (by simp) (by simp)
    (by simp [inCrit]) (by simp [freshSv]))

theorem inv_pc154 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 154) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 155, l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (LockInv.take k _ h.lock (by simp) (by simp)
    (by simp [inCrit]) (by simp [freshSv]))

theorem inv_pc89 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 89) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 90, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (LockInv.serve k _ h.lock (by unfold inCrit; omega) (by simp [holding])
    (by simp [freshSv]))

theorem inv_pc108 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 108) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 109, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (LockInv.serve k _ h.lock (by unfold inCrit; omega) (by simp [holding])
    (by simp [freshSv]))

theorem inv_pc143 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 143) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 144, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (LockInv.serve k _ h.lock (by unfold inCrit; omega) (by simp [holding])
    (by simp [freshSv]))

theorem inv_pc48 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 48) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 49, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (LockInv.serve k _ h.lock (by unfold inCrit; omega) (by simp [holding])
    (by simp [freshSv]))

theorem inv_pc186 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 186) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 187, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (LockInv.serve k _ h.lock (by unfold inCrit; omega) (by simp [holding])
    (by simp [freshSv]))

/-! ## The words the lists do not read -/

/-- The lock words kept, with `k`'s ticket. -/
macro "lock_same" k:ident h:ident hp:ident : tactic =>
  `(tactic| exact LockInv.local $k _ _ ($h).lock (fun _ => by simp [Store.set_def])
      (by lock_keep $k $h $hp) (by simp [holding, $hp:ident]))

theorem inv_pc67 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 67) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl") (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 68, l := upd (s.cpu k).l "_" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (by lock_same k h hp)

theorem inv_pc69 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 69) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl") (s.g "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 70, l := upd (s.cpu k).l "_" (s.g "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (by lock_same k h hp)

/-- The requeue's count of a loan taken back: one add to a word no
clause reads. -/
theorem inv_pc138 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 138) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "qback" ((s.cpu k).l "t") (s.g "qback" ((s.cpu k).l "t") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 139, l := upd (s.cpu k).l "nb" (s.g "qback" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (by lock_same k h hp)

theorem inv_pc72 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 72) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "need_resched" ((s.cpu k).id) (1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 73 } } := by
    step_simp hp
  rw [e]
  frame_step k h hp (by lock_same k h hp)

theorem inv_pc13 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 13) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with g := s.g.set "prio" ((s.cpu k).l "t") ((s.cpu k).l "bp"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 14 } } := by
    step_simp hp
  rw [e]
  obtain ⟨Q1, hQ1⟩ := h.q
  have hb := (hQ1.cpus k).bp13 hp
  frame_stepP k h hp (by lock_same k h hp) (fun τ => by
    simp only [Store.set_def]; split
    · exact hb
    · exact h.prio τ)

end Scheduler.RunQueue3
