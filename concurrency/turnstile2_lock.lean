-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_step2

/-!
# concurrency/turnstile2_lock.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, "In flight"): the chain lock's own steps. The
ticket (pc 8) and the move's and the wake's release (pc 123) write
only the lock's two words; the lists' clauses carry over by the
frame, and the lock's three clauses are proved at each.

Then the three writes of a thread's state, by `Inv.frameS`: the
woken thread's store of RUNNING (pc 46), the blocker's exchange of
BLOCKED (pc 39), and the wake's compare-and-swap of BLOCKED to
WAKING (pc 92). At 92 the waker's popping role ends and a thread
another CPU's clauses read changes state, so it goes by `Inv.frameW`,
`frameS` with the role allowed to end (`RolesEqW`, `ListsOK.congrW`,
whose `spinMem` asks that no BLOCKED sleeper relied on it) and the
other CPUs' clauses asked of the step (the woken CPU's by
`CpuOK.sameW`).

`step_92` is proved under one hypothesis, `hon`: the popped thread's
`on` is 0. `Inv` does not say so at pc 92: `onPop` stops at the
exchange (pc 70) that clears it, so nothing in `Inv` stops a move
from holding the thread the wake pops (a move's thread is excused
from `onMem` by `unlinked`), and then the swap would break the move's
`movSpin`. With `hon`, a move's thread names its lock (`onT`) and is
not the popped one. The clause that discharges it, owed to
turnstile2_inv.lean (PLAN.md, B2's T.1): in `CpuOK`, `(71 ≤ c.pc ∧
c.pc ≤ 91) → g "on" (poppedT c) = 0`; turnstile2_sim.py's runs keep
it (40 runs, every state at 70 to 91).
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
theorem step_123 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 123) :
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
theorem step_40 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 40) :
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
      ((upd s.cpu k c' c).pc = 40 ∨ sleeping (upd s.cpu k c' c)) →
      (((s.cpu c).pc = 40 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
      g' "state" τ = BLOCKED)
    (hSp : ∀ c : Fin n, sleeping (upd s.cpu k c' c) → g' "state" (c.val + 1) = BLOCKED →
      (sleeping (s.cpu c) ∧ s.g "state" (c.val + 1) = BLOCKED) ∨ ∃ i, c.val + 1 ∈ W i)
    (hMv : ∀ c : Fin n, moving (s.cpu c) → s.g "state" ((s.cpu c).l "t") = BLOCKED →
      g' "state" ((s.cpu c).l "t") = BLOCKED)
    (hAS : ∀ l τ (c : Fin n), s.g "lts" l ≠ 0 → member s W l τ → c.val + 1 = τ →
      (appended (s.cpu c) ∨ sleeping (s.cpu c)) →
      (((s.cpu c).pc = 40 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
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
theorem step_46 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 46) :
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

set_option maxHeartbeats 1000000 in
/-- The blocker's exchange of BLOCKED: linked, it says it sleeps.
Its thread was RUNNING, so it is in no waker's or mover's hand. -/
theorem step_39 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 39) :
    Inv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hr0 : s.g "state" (k.val + 1) = RUNNING := by
    have := (hC k).running (Or.inl ⟨by omega, by omega⟩); rw [h.ids k] at this; exact this
  have hid := h.ids k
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
      rw [e, hr0] at hb; simp [RUNNING, BLOCKED] at hb
    simp [Store.set_def, this]
  · intro l τ c hl hm e hh hb
    by_cases hck : c = k
    · subst hck; rw [← e]; simp [Store.set_def, BLOCKED]
    · simp only [upd_ne _ _ _ _ hck] at hh
      rw [← e]; simp [Store.set_def, nv c hck]; rw [e]; exact hb hh
  · intro c hs hb
    by_cases hck : c = k
    · subst hck; simp [upd_same, sleeping] at hs
    · simp only [upd_ne _ _ _ _ hck] at hs
      simp [Store.set_def, nv c hck] at hb
      exact Or.inl ⟨hs, hb⟩
  · intro c hm hb
    by_cases e : (s.cpu c).l "t" = k.val + 1
    · simp [Store.set_def, e, BLOCKED]
    · simp [Store.set_def, e]; exact hb
  · intro l τ c hl hm e ha hb
    by_cases hck : c = k
    · subst hck; simp [upd_same, appended]
    · simp only [upd_ne _ _ _ _ hck]; exact ha
  · intro c c'' hpop e hs
    by_cases hck : c'' = k
    · subst hck; simp [sleeping, hp] at hs
    · simp only [upd_ne _ _ _ _ hck]; exact hs
  · intro c c'' hm e hs
    by_cases hck : c'' = k
    · subst hck; simp [sleeping, hp] at hs
    · simp only [upd_ne _ _ _ _ hck]; exact hs

/-! ## The wake's compare-and-swap -/

/-- `RolesEqL` with the popping role allowed to end. -/
structure RolesEqW (g : Store) (W : Nat → List Nat) (c c' : Cpu) : Prop where
  rTailStale : ∀ i, tailStale c i → tailStale c' i
  rPrevStale : ∀ b, prevStale c b → prevStale c' b
  rPriStale  : ∀ τ, priStale c τ → priStale c' τ
  rEnrolling : ∀ τ, enrolling c τ → enrolling c' τ
  rUnlinked  : ∀ τ, unlinked c τ → unlinked c' τ
  rCntLow    : ∀ l, cntLow c' l ↔ cntLow c l
  rCntHigh   : ∀ l, cntHigh c' l ↔ cntHigh c l
  /-- The empty window may end where the lock has a sleeper. -/
  rEmptyWin  : ∀ l, emptyWin c l → emptyWin c' l ∨ 0 < total W (g "lts" l)
  rTransit   : ∀ l τ, g "lts" l ≠ 0 → g "ts" τ = g "lts" l → (transit c' l τ ↔ transit c l τ)
  rSwapWin   : ∀ l, swapWin c' l ↔ swapWin c l
  rSobjWin   : ∀ u, sobjWin c u → sobjWin c' u
  /-- The popping role may end: the wake's compare-and-swap. -/
  rPopping   : popping c' → popping c
  rMoving    : moving c' ↔ moving c
  rPoppedT   : popping c → poppedT c' = poppedT c
  movT      : moving c → c'.l "t" = c.l "t"
  lockL     : (appended c ∨ sleeping c) → c'.l "l" = c.l "l"
  live      : 3 ≤ c'.pc ↔ 3 ≤ c.pc
  swap87    : ∀ τ τ', (c'.pc = 88 ∧ ((c'.l "w" = τ ∧ c'.l "t" = τ') ∨ (c'.l "w" = τ' ∧ c'.l "t" = τ))) ↔
                (c.pc = 88 ∧ ((c.l "w" = τ ∧ c.l "t" = τ') ∨ (c.l "w" = τ' ∧ c.l "t" = τ)))

theorem RolesEqL.toW {g : Store} {W : Nat → List Nat} {c c' : Cpu} (h : RolesEqL g W c c') :
    RolesEqW g W c c' :=
  ⟨h.rTailStale, h.rPrevStale, h.rPriStale, h.rEnrolling, h.rUnlinked, h.rCntLow, h.rCntHigh,
   h.rEmptyWin, h.rTransit, h.rSwapWin, h.rSobjWin, h.rPopping.1, h.rMoving, h.rPoppedT, h.movT,
   h.lockL, h.live, h.swap87⟩

theorem live_congrW {s s' : Sys n} {W : Nat → List Nat}
    (hr : ∀ c, RolesEqW s.g W (s.cpu c) (s'.cpu c)) (τ : Nat) : live s' τ ↔ live s τ :=
  ⟨fun ⟨c, e, h⟩ => ⟨c, e, (hr c).live.1 h⟩, fun ⟨c, e, h⟩ => ⟨c, e, (hr c).live.2 h⟩⟩

theorem carrier_congrW {s s' : Sys n} {W : Nat → List Nat} (hg : GSameL s.g s'.g)
    (hr : ∀ c, RolesEqW s.g W (s.cpu c) (s'.cpu c)) (l τ : Nat)
    (hl : s.g "lts" l ≠ 0) : carrier s' W l τ ↔ carrier s W l τ := by
  unfold carrier
  rw [member_congr hg, hg.ts, hg.lts]
  constructor
  · rintro ⟨h1, e⟩
    refine ⟨h1.imp id (fun ⟨c, h⟩ => ⟨c, ((hr c).rTransit l τ hl e).1 h⟩), e⟩
  · rintro ⟨h1, e⟩
    refine ⟨h1.imp id (fun ⟨c, h⟩ => ⟨c, ((hr c).rTransit l τ hl e).2 h⟩), e⟩

/-- Two states that agree on the words and in every CPU's roles
satisfy `ListsOK` together, a popping role allowed to end where no
BLOCKED sleeper relies on it (`hPop`). -/
theorem ListsOK.congrW {s s' : Sys n} {W : Nat → List Nat} (h : ListsOK s W) (hg : GSameL s.g s'.g)
    (hr : ∀ c, RolesEqW s.g W (s.cpu c) (s'.cpu c))
    (hM : ∀ l τ (c : Fin n), s.g "lts" l ≠ 0 → member s W l τ → c.val + 1 = τ →
      ((s'.cpu c).pc = 40 ∨ sleeping (s'.cpu c)) →
      (((s.cpu c).pc = 40 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
      s'.g "state" τ = BLOCKED)
    (hSp : ∀ c : Fin n, sleeping (s'.cpu c) → s'.g "state" (c.val + 1) = BLOCKED →
      (sleeping (s.cpu c) ∧ s.g "state" (c.val + 1) = BLOCKED) ∨ ∃ i, c.val + 1 ∈ W i)
    (hMv : ∀ c : Fin n, moving (s.cpu c) → s.g "state" ((s.cpu c).l "t") = BLOCKED →
      s'.g "state" ((s.cpu c).l "t") = BLOCKED)
    (hAS : ∀ l τ (c : Fin n), s.g "lts" l ≠ 0 → member s W l τ → c.val + 1 = τ →
      (appended (s.cpu c) ∨ sleeping (s.cpu c)) →
      (((s.cpu c).pc = 40 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
      appended (s'.cpu c) ∨ sleeping (s'.cpu c))
    (hSlP : ∀ c c' : Fin n, popping (s.cpu c) → c'.val + 1 = poppedT (s.cpu c) →
      sleeping (s.cpu c') → sleeping (s'.cpu c'))
    (hSlM : ∀ c c' : Fin n, moving (s.cpu c) → c'.val + 1 = (s.cpu c).l "t" →
      sleeping (s.cpu c') → sleeping (s'.cpu c'))
    (hPop : ∀ c c' : Fin n, sleeping (s'.cpu c) → s'.g "state" (c.val + 1) = BLOCKED →
      popping (s.cpu c') → poppedT (s.cpu c') = c.val + 1 → popping (s'.cpu c')) : ListsOK s' W where
  chain i := by
    rw [hg.head]
    exact (h.chain i).congr_on (fun a _ b => by simp only [Nxt, hg.tnext])
  nodup := h.nodup
  disj := h.disj
  tail i hst := by
    rw [hg.tail]; exact h.tail i (fun c hc => hst c ((hr c).rTailStale i hc))
  mirror i l1 b l2 e hst := by
    rw [hg.tprev]; exact h.mirror i l1 b l2 e (fun c hc => hst c ((hr c).rPrevStale b hc))
  memPri l p τ hp hl hm hst := by
    rw [hg.lts] at hl hm; rw [hg.tpri]
    exact h.memPri l p τ hp hl hm (fun c hc => hst c ((hr c).rPriStale τ hc))
  memOn l τ hl hm := by
    rw [hg.lts] at hl; rw [hg.on]; exact h.memOn l τ hl ((member_congr hg l τ).1 hm)
  onMem τ hon hu he := by
    rw [hg.on] at hon
    obtain ⟨h1, h2, h3⟩ := h.onMem τ hon (fun c hc => hu c ((hr c).rUnlinked τ hc))
      (fun c hc => he c ((hr c).rEnrolling τ hc))
    simp only [hg.on, hg.lts, hg.tpri, member_congr hg]
    exact ⟨h1, h2, fun hp => h3 (fun c hc => hp c ((hr c).rPriStale τ hc))⟩
  mem l τ hl hm := by
    rw [hg.lts] at hl
    obtain ⟨c, e, hll, ha, hb⟩ := h.mem l τ hl ((member_congr hg l τ).1 hm)
    refine ⟨c, e, ?_, ?_, ?_⟩
    · rw [(hr c).lockL ha]; exact hll
    · exact hAS l τ c hl ((member_congr hg l τ).1 hm) e ha hb
    · intro hh; exact hM l τ c hl ((member_congr hg l τ).1 hm) e hh hb
  spinMem c hs hb := by
    rcases hSp c hs hb with ⟨hs', hb'⟩ | hi
    case inr => exact Or.inl hi
    rcases h.spinMem c hs' hb' with h1 | ⟨c', hp, e⟩ | ⟨c', hm, e⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨c', hPop c c' hs hb hp e, by rw [(hr c').rPoppedT hp]; exact e⟩)
    · exact Or.inr (Or.inr ⟨c', (hr c').rMoving.2 hm, by rw [(hr c').movT hm]; exact e⟩)
  popSpin c hp := by
    have hp' := (hr c).rPopping hp
    obtain ⟨c', e, hs⟩ := h.popSpin c hp'
    exact ⟨c', by rw [(hr c).rPoppedT hp']; exact e, hSlP c c' hp' e hs⟩
  popNot c hp i := by
    have hp' := (hr c).rPopping hp
    rw [(hr c).rPoppedT hp']; exact h.popNot c hp' i
  popU c c' hp hp' e := by
    have h1 := (hr c).rPopping hp
    have h2 := (hr c').rPopping hp'
    rw [(hr c).rPoppedT h1, (hr c').rPoppedT h2] at e
    exact h.popU c c' h1 h2 e
  movNot c hm i := by
    have hm' := (hr c).rMoving.1 hm
    rw [(hr c).movT hm']; exact h.movNot c hm' i
  movSpin c hm := by
    have hm' := (hr c).rMoving.1 hm
    obtain ⟨hb, c', e, hs⟩ := h.movSpin c hm'
    rw [(hr c).movT hm']
    exact ⟨hMv c hm' hb, c', e, hSlM c c' hm' e hs⟩
  cntOK l hl hlo hhi := by
    rw [hg.lts] at hl ⊢; rw [hg.cnt]
    exact h.cntOK l hl (fun c hc => hlo c (((hr c).rCntLow l).2 hc))
      (fun c hc => hhi c (((hr c).rCntHigh l).2 hc))
  cntLowOK c l hc := by
    rw [hg.lts, hg.cnt]; exact h.cntLowOK c l (((hr c).rCntLow l).1 hc)
  cntHighOK c l hc := by
    rw [hg.lts, hg.cnt]; exact h.cntHighOK c l (((hr c).rCntHigh l).1 hc)
  actNE l hl hw := by
    rw [hg.lts] at hl ⊢
    apply Classical.byContradiction
    intro hn
    exact hn (h.actNE l hl (fun c hc => by
      rcases (hr c).rEmptyWin l hc with h1 | h1
      · exact hw c h1
      · exact hn h1))
  carry l hl hw := by
    rw [hg.lts] at hl
    obtain ⟨τ, h1, h2⟩ := h.carry l hl (fun c hc => hw c (((hr c).rSwapWin l).2 hc))
    exact ⟨τ, (carrier_congrW hg hr l τ hl).2 h1,
      fun τ' h' => h2 τ' ((carrier_congrW hg hr l τ' hl).1 h')⟩
  carry0 c l hl hc τ hcar := by
    rw [hg.lts] at hl
    exact h.carry0 c l hl (((hr c).rSwapWin l).1 hc) τ ((carrier_congrW hg hr l τ hl).1 hcar)
  sobjOK l hl hw := by
    rw [hg.lts] at hl hw ⊢; rw [hg.sobj]
    exact h.sobjOK l hl (fun c hc => hw c ((hr c).rSobjWin _ hc))
  inactive u hu hw := by
    have := h.inactive u (fun l => by rw [← hg.lts]; exact hu l)
      (fun c hc => hw c ((hr c).rSobjWin u hc))
    simp only [hg.tail, hg.cnt, hg.sobj]; exact this
  ownInj τ τ' h1 h2 hne hw := by
    rw [hg.ts, hg.ts]
    exact h.ownInj τ τ' ((live_congrW hr τ).1 h1) ((live_congrW hr τ').1 h2) hne
      (fun c hc => hw c (((hr c).swap87 τ τ').2 hc))
  ownLiveT τ hl := by
    rw [hg.ts]; exact (live_congrW hr _).2 (h.ownLiveT τ ((live_congrW hr τ).1 hl))
  ltsLive l hl := by
    rw [hg.lts] at hl ⊢; exact (live_congrW hr _).2 (h.ltsLive l hl)
  ltsInj l l' hl e := by
    rw [hg.lts] at hl e; rw [hg.lts] at e; exact h.ltsInj l l' hl e
  dead := by simp only [hg.tnext, hg.ts, hg.on]; exact h.dead
  ownDead τ hl := by
    simp only [hg.ts, hg.on]; exact h.ownDead τ (fun hh => hl ((live_congrW hr τ).2 hh))
  ltsDead l hl := by rw [hg.lts]; exact h.ltsDead l hl
  zero := h.zero

/-- `Inv.frameS` for a step that may end CPU `k`'s popping role and
write the state of a thread another CPU's clauses read: the other
CPUs' clauses are asked of the step (`hCo`), and so is that no BLOCKED
sleeper relied on the role (`hPop`). -/
theorem Inv.frameW {s : Sys n} (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (hg : GSameL s.g g')
    (hlo : ∀ b, g' "lk_owner" b = s.g "lk_owner" b) (hln : ∀ b, g' "lk_next" b = s.g "lk_next" b)
    (hid : c'.id = (s.cpu k).id) (hr : RolesEqW s.g W (s.cpu k) c')
    (hlk : LockCpu (s.g "lk_owner" (c'.l "b")) (s.g "lk_next" (c'.l "b")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧
      c'.l "b" = (s.cpu k).l "b")
    (hc' : CpuOK g' W c')
    (hCo : ∀ c, c ≠ k → CpuOK g' W (s.cpu c))
    (hM : ∀ l τ (c : Fin n), s.g "lts" l ≠ 0 → member s W l τ → c.val + 1 = τ →
      ((upd s.cpu k c' c).pc = 40 ∨ sleeping (upd s.cpu k c' c)) →
      (((s.cpu c).pc = 40 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
      g' "state" τ = BLOCKED)
    (hSp : ∀ c : Fin n, sleeping (upd s.cpu k c' c) → g' "state" (c.val + 1) = BLOCKED →
      (sleeping (s.cpu c) ∧ s.g "state" (c.val + 1) = BLOCKED) ∨ ∃ i, c.val + 1 ∈ W i)
    (hMv : ∀ c : Fin n, moving (s.cpu c) → s.g "state" ((s.cpu c).l "t") = BLOCKED →
      g' "state" ((s.cpu c).l "t") = BLOCKED)
    (hAS : ∀ l τ (c : Fin n), s.g "lts" l ≠ 0 → member s W l τ → c.val + 1 = τ →
      (appended (s.cpu c) ∨ sleeping (s.cpu c)) →
      (((s.cpu c).pc = 40 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
      appended (upd s.cpu k c' c) ∨ sleeping (upd s.cpu k c' c))
    (hSlP : ∀ c c'' : Fin n, popping (s.cpu c) → c''.val + 1 = poppedT (s.cpu c) →
      sleeping (s.cpu c'') → sleeping (upd s.cpu k c' c''))
    (hSlM : ∀ c c'' : Fin n, moving (s.cpu c) → c''.val + 1 = (s.cpu c).l "t" →
      sleeping (s.cpu c'') → sleeping (upd s.cpu k c' c''))
    (hPop : ∀ c c'' : Fin n, sleeping (upd s.cpu k c' c) → g' "state" (c.val + 1) = BLOCKED →
      popping (s.cpu c'') → poppedT (s.cpu c'') = c.val + 1 → popping (upd s.cpu k c' c'')) :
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
  lists := ⟨W, hL.congrW (s' := { g := g', cpu := upd s.cpu k c', ctx := ctx' }) hg (fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact hr
      · simp only [upd_ne _ _ _ _ hck]; exact RolesEq.rfl.toL.toW) hM hSp hMv hAS hSlP hSlM hPop,
    fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact hc'
      · simp only [upd_ne _ _ _ _ hck]; exact hCo c hck⟩

/-- A sleeping CPU's clauses across the store of WAKING to its own
thread's state, the other words unchanged. -/
theorem CpuOK.sameW {g g' : Store} {W : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : GSameL g g') (hcur : ∀ i, g' "current" i = g "current" i) (hs : sleeping c)
    (hw : g' "state" (c.id + 1) = WAKING) : CpuOK g' W c := by
  have e : ∀ ts m, emptyBelow g' ts m ↔ emptyBelow g ts m := fun ts m => by
    simp only [emptyBelow, hg.head]
  unfold sleeping at hs
  cases h
  constructor <;>
    (try simp only [hg.head, hg.tnext, hg.tail, hg.tprev, hg.tpri, hg.on, hg.lts, hg.cnt,
      hg.ts, hw, hcur, e]) <;>
    first
      | assumption
      | (intro hh; exfalso; unfold popping at hh; omega)
      | (intro hh; exfalso; omega)
      | (intro _; exact Or.inr rfl)
      | (intro _ _; rfl)
      | (intro _; rfl)
      | (intro _; exact Or.inr trivial)
      | (intro _ _; trivial)
      | (intro _; trivial)

set_option maxHeartbeats 1000000 in
/-- The wake's compare-and-swap of BLOCKED to WAKING. Its thread is
BLOCKED (`blockedT`), so the swap succeeds: the failing outcome is not
reached from `Inv`. The popping role ends and the sleeper is woken.
Under one fact `Inv` does not carry to pc 92, that the popped thread's
`on` is cleared (`hon`): with it no move holds the thread (a move's
thread names its lock, `onT`), so the move's `movSpin` survives. -/
theorem step_92 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 92)
    (hon : s.g "on" ((s.cpu k).l "t") = 0) :
    Inv (step prog s k v) := by
  have hpk : popping (s.cpu k) := by unfold popping; omega
  have hpt : poppedT (s.cpu k) = (s.cpu k).l "t" := by simp [poppedT, hp]
  have hb0 : s.g "state" ((s.cpu k).l "t") = 0 := by
    have := (hC k).blockedT hpk; rw [hpt] at this; exact this
  obtain ⟨w, hw, hws⟩ := hL.popSpin k hpk
  rw [hpt] at hw
  have hwk : w ≠ k := fun e => by subst e; unfold sleeping at hws; omega
  have hne : (s.cpu k).l "t" ≠ k.val + 1 := fun e => hwk (Fin.ext (by omega))
  have hid := h.ids k
  have hmv : ∀ c : Fin n, moving (s.cpu c) → (s.cpu c).l "t" ≠ (s.cpu k).l "t" := by
    intro c hm e
    have hm' := hm; unfold moving at hm'
    have h1 := ((hC c).onT (by omega)).1
    have h2 := (hC c).lRange (by omega)
    rw [e, hon] at h1; omega
  step_simp hp prog_eq with [hb0]
  refine Inv.frameW h hL hC k _ _ _ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> intro _ <;> simp [Store.set_def]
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
    by_cases hcw : c = w
    · subst hcw
      refine (hC c).sameW ?_ ?_ hws ?_
      · constructor <;> intro _ <;> simp [Store.set_def]
      · intro _; simp [Store.set_def]
      · rw [h.ids c, hw]; simp [Store.set_def, WAKING]
    · have e1 : ¬ c.val + 1 = (s.cpu k).l "t" := fun e => hcw (Fin.ext (by omega))
      refine (hC c).sameS ?_ ?_ ?_ ?_
      · constructor <;> intro _ <;> simp [Store.set_def]
      · intro _; simp [Store.set_def]
      · rw [h.ids c]; simp [Store.set_def, e1]
      · intro hpop
        have : ¬ poppedT (s.cpu c) = (s.cpu k).l "t" := fun e =>
          hck (hL.popU c k hpop hpk (by rw [e, hpt]))
        simp [Store.set_def, this]
  · intro l τ c hl hm e hh hb
    have hτ : ¬ τ = (s.cpu k).l "t" := fun e' => by
      obtain ⟨p, _, hp'⟩ := hm
      exact hL.popNot k hpk _ (by rw [hpt, ← e']; exact hp')
    by_cases hck : c = k
    · subst hck; simp [upd_same, sleeping] at hh
    · simp only [upd_ne _ _ _ _ hck] at hh
      simp [Store.set_def, hτ]; exact hb hh
  · intro c hs hb
    by_cases hck : c = k
    · subst hck; simp [upd_same, sleeping] at hs
    · simp only [upd_ne _ _ _ _ hck] at hs
      by_cases e : c.val + 1 = (s.cpu k).l "t"
      · simp [Store.set_def, e, BLOCKED] at hb
      · simp [Store.set_def, e] at hb; exact Or.inl ⟨hs, hb⟩
  · intro c hm hb
    simp [Store.set_def, hmv c hm]; exact hb
  · intro l τ c hl hm e ha hb
    by_cases hck : c = k
    · subst hck; simp [appended, sleeping, hp] at ha
    · simp only [upd_ne _ _ _ _ hck]; exact ha
  · intro c c'' hpop e hs
    by_cases hck : c'' = k
    · subst hck; simp [sleeping, hp] at hs
    · simp only [upd_ne _ _ _ _ hck]; exact hs
  · intro c c'' hm e hs
    by_cases hck : c'' = k
    · subst hck; simp [sleeping, hp] at hs
    · simp only [upd_ne _ _ _ _ hck]; exact hs
  · intro c c'' hs hb hpop e
    by_cases hck : c'' = k
    · subst hck
      rw [hpt] at e
      simp [Store.set_def, ← e, BLOCKED] at hb
    · simp only [upd_ne _ _ _ _ hck]; exact hpop

/-! No `sorry` beneath the steps. -/

/-- info: 'Concurrency.Turnstile2.step_92' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_92

end Concurrency.Turnstile2
