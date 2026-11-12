-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_step2

/-!
# concurrency/turnstile2_lock.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, "In flight"): the chain lock's own steps. The
ticket (pc 8) and the move's and the wake's release (pc 122) write
only the lock's two words; the lists' clauses carry over by the
frame, and the lock's three clauses are proved at each.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-- `Inv.local` with the lock's clauses left to the step: for a step
that writes none of the structure's words. -/
theorem Inv.frame {s : Sys n} (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (hg : GSame s.g g') (hcur : ∀ i, g' "current" i = s.g "current" i)
    (hid : c'.id = (s.cpu k).id) (hr : RolesEq s.g W (s.cpu k) c') (hc' : CpuOK g' W c')
    (hle : ∀ b, g' "lk_owner" b ≤ g' "lk_next" b)
    (hlk : ∀ c, LockCpu (g' "lk_owner" ((upd s.cpu k c' c).l "b"))
      (g' "lk_next" ((upd s.cpu k c' c).l "b")) (upd s.cpu k c' c))
    (htk : ∀ c c'', c ≠ c'' → holding (upd s.cpu k c' c) → holding (upd s.cpu k c' c'') →
      (upd s.cpu k c' c).l "b" = (upd s.cpu k c' c'').l "b" →
      (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c'').l "tk") :
    Inv ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) where
  ids c := by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; rw [hid]; exact h.ids c
    · simp only [upd_ne _ _ _ _ hck]; exact h.ids c
  small := h.small
  lkLe := hle
  lkCpu := hlk
  lkTk := htk
  lists := ⟨W, hL.local k c' g' ctx' hg hr (h.at39 hC), fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hc'
    · simp only [upd_ne _ _ _ _ hck]; exact (hC c).same hg hcur⟩


set_option hygiene false in
/-- The four obligations of the frame that do not speak of the lock. -/
macro "t_lists " hp:ident " [" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine Inv.frame h hL hC k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
             · (constructor <;> intro _ <;> simp [Store.set_def])
             · intro _; simp [Store.set_def]
             · (constructor <;>
                 simp [tailStale, prevStale, priStale, enrolling, unlinked, cntLow, cntHigh, emptyWin,
                   transit, swapWin, sobjWin, appended, sleeping, popping, moving, poppedT, iP, iQ,
                   $hp:ident, upd_apply, $fs,*]) <;> (try omega) <;>
                 (try (intro l τ h1 h2 h3 h4; subst h3; subst h4;
                       first | contradiction | (simp_all; done) | omega))
             · (have hq := hC k
                cases hq
                constructor <;> (try intro hh) <;>
                  simp only [$hp:ident, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
                    chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow] at * <;>
                  simp_all <;> omega)))

set_option maxHeartbeats 1000000 in
/-- The ticket: the fetch-and-add on `lk_next`. -/
theorem step_8 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 8) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  t_lists hp []
  · intro b
    have := h.lkLe b
    by_cases hb : b = (s.cpu k).l "b" <;> simp [Store.set_def, hb] <;> simp_all <;> omega
  · intro c
    by_cases hck : c = k
    · subst hck
      have := h.lkLe ((s.cpu c).l "b")
      simp [upd_same, LockCpu, holding, freshSv, inCrit, Store.set_def, upd_apply, hp]
      omega
    · simp only [upd_ne _ _ _ _ hck]
      obtain ⟨a1, a2, a3⟩ := h.lkCpu c
      unfold LockCpu
      simp only [Store.set_def]
      refine ⟨fun hh => ?_, by simpa using a2, by simpa using a3⟩
      have := a1 hh
      by_cases hb : (s.cpu c).l "b" = (s.cpu k).l "b" <;> simp [hb] <;> simp_all <;> omega
  · intro c c'' hne hc hc'' hb
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck', upd_apply] at hc hc'' hb ⊢
      have := ((h.lkCpu c'').1 hc'').2
      simp at hb ⊢; rw [← hb] at this; omega
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck, upd_apply] at hc hc'' hb ⊢
      have := ((h.lkCpu c).1 hc).2
      simp at hb ⊢; rw [hb] at this; omega
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      exact h.lkTk c c'' hne hc hc'' hb

set_option hygiene false in
/-- The lock's three clauses across a release by a CPU in its chain
section (`k1`, `k3`: its ticket is the one served). -/
macro "t_release " hp:ident : tactic =>
  `(tactic| (skip
             · intro b
               have := h.lkLe b
               by_cases hb : b = (s.cpu k).l "b" <;> simp [Store.set_def, hb] <;> simp_all <;> omega
             · intro c
               by_cases hck : c = k
               · subst hck
                 simp [upd_same, LockCpu, holding, freshSv, inCrit, Store.set_def, upd_apply, $hp:ident]
               · simp only [upd_ne _ _ _ _ hck]
                 obtain ⟨a1, a2, a3⟩ := h.lkCpu c
                 unfold LockCpu
                 by_cases hb : (s.cpu c).l "b" = (s.cpu k).l "b"
                 · refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
                   · have := a1 hh
                     have hne := h.lkTk c k hck hh hkh hb
                     simp [Store.set_def, hb] at this ⊢; omega
                   · have := a2 hh
                     simp [Store.set_def, hb] at this ⊢; omega
                   · exact absurd (h.chainMutex c k hh hkc hb) hck
                 · simp [Store.set_def, hb]; exact ⟨a1, a2, a3⟩
             · intro c c'' hne hc hc'' hb
               by_cases hck : c = k <;> by_cases hck' : c'' = k
               · exact absurd (hck.trans hck'.symm) hne
               · subst hck; simp [upd_same, holding] at hc
               · subst hck'; simp [upd_same, holding] at hc''
               · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
                 exact h.lkTk c c'' hne hc hc'' hb))

set_option maxHeartbeats 1000000 in
/-- The wake's and the move's release: the fetch-and-add on
`lk_owner`. Every window is closed by now. -/
theorem step_122 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 122) :
    Inv (step prog s k v) := by
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hkh : holding (s.cpu k) := by unfold holding; omega
  obtain ⟨k1, _, k3⟩ := h.lkCpu k
  have k1 := k1 hkh
  have k3 := k3 hkc
  step_simp hp prog_eq
  t_lists hp []
  t_release hp

set_option maxHeartbeats 1000000 in
/-- The block's release: the thread, linked and BLOCKED, is asleep
from here. -/
theorem step_39 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 39) :
    Inv (step prog s k v) := by
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hkh : holding (s.cpu k) := by unfold holding; omega
  obtain ⟨k1, _, k3⟩ := h.lkCpu k
  have k1 := k1 hkh
  have k3 := k3 hkc
  step_simp hp prog_eq
  t_lists hp []
  t_release hp

/-! ## A thread's state -/

/-- The frame for a step of CPU `k` that writes a thread's state word
and none of the others: what the lists' clauses ask of states is
asked of the step. -/
theorem Inv.frameS {s : Sys n} (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (hg : GSameL s.g g') (hcur : ∀ i, g' "current" i = s.g "current" i)
    (hlo : ∀ b, g' "lk_owner" b = s.g "lk_owner" b) (hln : ∀ b, g' "lk_next" b = s.g "lk_next" b)
    (hid : c'.id = (s.cpu k).id) (hr : RolesEqL s.g W (s.cpu k) c')
    (hlk : LockCpu (s.g "lk_owner" (c'.l "b")) (s.g "lk_next" (c'.l "b")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧
      c'.l "b" = (s.cpu k).l "b")
    (hc' : CpuOK g' W c')
    (hoth : ∀ c, c ≠ k → g' "state" (c.val + 1) = s.g "state" (c.val + 1) ∧
      (popping (s.cpu c) → g' "state" (poppedT (s.cpu c)) = s.g "state" (poppedT (s.cpu c))))
    (hM : ∀ l τ (c : Fin n), s.g "lts" l ≠ 0 → member s W l τ → c.val + 1 = τ →
      ((upd s.cpu k c' c).pc = 39 ∨ sleeping (upd s.cpu k c' c)) →
      (((s.cpu c).pc = 39 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
      g' "state" τ = BLOCKED)
    (hSp : ∀ c : Fin n, sleeping (upd s.cpu k c' c) → g' "state" (c.val + 1) = BLOCKED →
      (sleeping (s.cpu c) ∧ s.g "state" (c.val + 1) = BLOCKED) ∨ ∃ i, c.val + 1 ∈ W i)
    (hMv : ∀ c : Fin n, moving (s.cpu c) → s.g "state" ((s.cpu c).l "t") = BLOCKED →
      g' "state" ((s.cpu c).l "t") = BLOCKED)
    (hAS : ∀ l τ (c : Fin n), s.g "lts" l ≠ 0 → member s W l τ → c.val + 1 = τ →
      (appended (s.cpu c) ∨ sleeping (s.cpu c)) →
      (((s.cpu c).pc = 39 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
      appended (upd s.cpu k c' c) ∨ sleeping (upd s.cpu k c' c))
    (hSlP : ∀ c c'' : Fin n, popping (s.cpu c) → c''.val + 1 = poppedT (s.cpu c) →
      sleeping (s.cpu c'') → sleeping (upd s.cpu k c' c''))
    (hSlM : ∀ c c'' : Fin n, moving (s.cpu c) → c''.val + 1 = (s.cpu c).l "t" →
      sleeping (s.cpu c'') → sleeping (upd s.cpu k c' c'')) :
    Inv ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) where
  ids c := by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; rw [hid]; exact h.ids c
    · simp only [upd_ne _ _ _ _ hck]; exact h.ids c
  small := h.small
  lkLe b := by show g' "lk_owner" b ≤ g' "lk_next" b; rw [hlo, hln]; exact h.lkLe b
  lkCpu c := by
    show LockCpu (g' "lk_owner" _) (g' "lk_next" _) _
    rw [hlo, hln]
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hlk
    · simp only [upd_ne _ _ _ _ hck]; exact h.lkCpu c
  lkTk c c'' hne hc hc'' hb := by
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc
      rw [htk]; exact h.lkTk _ c'' hne hk hc'' (hbb ▸ hb)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc''
      rw [htk]; exact h.lkTk c _ hne hc hk (hbb ▸ hb)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      exact h.lkTk c c'' hne hc hc'' hb
  lists := ⟨W, hL.congrS (s' := { g := g', cpu := upd s.cpu k c', ctx := ctx' }) hg (fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact hr
      · simp only [upd_ne _ _ _ _ hck]; exact RolesEq.rfl.toL) hM hSp hMv hAS hSlP hSlM,
    fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact hc'
      · simp only [upd_ne _ _ _ _ hck]
        exact (hC c).sameS hg hcur (by rw [h.ids c]; exact (hoth c hck).1) (hoth c hck).2⟩

set_option maxHeartbeats 1000000 in
/-- The woken thread's own store of RUNNING: its sleep ends. It is
on no list and in no CPU's hand, its state being WAKING. -/
theorem step_45 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 45) :
    Inv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hw : s.g "state" (k.val + 1) = WAKING := by
    have := (hC k).woken hp; rw [h.ids k] at this; exact this
  have hsl : sleeping (s.cpu k) := by unfold sleeping; omega
  have nv : ∀ c : Fin n, c ≠ k → ¬ c.val = k.val := fun c hck e => hck (Fin.ext e)
  step_simp hp prog_eq
  rw [hself]
  refine Inv.frameS h hL hC k _ _ _ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> intro _ <;> simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · (constructor <;>
      simp [tailStale, prevStale, priStale, enrolling, unlinked, cntLow, cntHigh, emptyWin,
        transit, swapWin, sobjWin, appended, sleeping, popping, moving, poppedT, iP, iQ,
        hp, upd_apply]) <;> (try omega)
  · (have hl0 := h.lkCpu k
     simp only [LockCpu, holding, freshSv, inCrit, hp, upd_apply] at hl0 ⊢
     simp_all <;> omega)
  · simp [holding, hp, upd_apply]
  · (have hq := hC k
     cases hq
     constructor <;> (try intro hh) <;>
       simp only [hp, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
         chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow] at * <;>
       simp_all <;> omega)
  · intro c hck
    refine ⟨by simp [Store.set_def, nv c hck], fun hpop => ?_⟩
    have hb := (hC c).blockedT hpop
    have : poppedT (s.cpu c) ≠ k.val + 1 := fun e => by
      rw [e, hw] at hb; simp [WAKING, BLOCKED] at hb
    simp [Store.set_def, this]
  · intro l τ c hl hm e hh hb
    by_cases hck : c = k
    · subst hck; simp [upd_same, sleeping] at hh
    · simp only [upd_ne _ _ _ _ hck] at hh
      rw [← e]; simp [Store.set_def, nv c hck]; rw [e]; exact hb hh
  · intro c hs hb
    by_cases hck : c = k
    · subst hck; simp [upd_same, sleeping] at hs
    · simp only [upd_ne _ _ _ _ hck] at hs
      simp [Store.set_def, nv c hck] at hb
      exact Or.inl ⟨hs, hb⟩
  · intro c hm hb
    have : (s.cpu c).l "t" ≠ k.val + 1 := fun e => by
      rw [e, hw] at hb; simp [WAKING, BLOCKED] at hb
    simp [Store.set_def, this]; exact hb
  · intro l τ c hl hm e ha hb
    by_cases hck : c = k
    · subst hck
      have := hb (Or.inr hsl); rw [← e, hw] at this; simp [WAKING, BLOCKED] at this
    · simp only [upd_ne _ _ _ _ hck]; exact ha
  · intro c c'' hpop e hs
    by_cases hck : c'' = k
    · subst hck
      have hb := (hC c).blockedT hpop
      rw [← e, hw] at hb; simp [WAKING, BLOCKED] at hb
    · simp only [upd_ne _ _ _ _ hck]; exact hs
  · intro c c'' hm e hs
    by_cases hck : c'' = k
    · subst hck
      have hb := (hL.movSpin c hm).1
      rw [← e, hw] at hb; simp [WAKING, BLOCKED] at hb
    · simp only [upd_ne _ _ _ _ hck]; exact hs

end Concurrency.Turnstile2
