-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_inv
import model.Tactics

/-!
# concurrency/turnstile2_lem.lean

Under the step theorem of concurrency/turnstile2_inv.lean's
invariant: the initial state satisfies it (`inv_init`), mutual
exclusion from the chain lock's clauses, and facts about the roles.
The step theorem itself is owed (PLAN.md, "In flight").
-/

set_option warningAsError true

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The initial state -/

theorem total_nil (ts : Nat) : total (fun _ => []) ts = 0 := by
  simp [total, NPRIO, List.range, List.range.loop]

theorem inv_init (hn : n ≤ NTHREADS) : Inv (init n) where
  ids := fun _ => rfl
  small := hn
  lkLe := fun _ => Nat.le_refl _
  lkCpu := fun c => by simp [init, LockCpu, holding, freshSv, inCrit]
  lkTk := fun c c' _ h1 => by simp [init, holding] at h1
  lists := ⟨fun _ => [], by
    have nolive : ∀ τ, ¬ live (init n) τ := fun τ ⟨c, _, hc⟩ => by simp [init] at hc
    refine ⟨?_, fun c => ?_⟩
    · exact {
        chain := fun i => .nil
        nodup := fun i => List.nodup_nil
        disj := fun i i' τ h => by simp at h
        tail := fun i _ => rfl
        mirror := fun i l1 b l2 h => by simp at h
        memPri := fun l p τ _ h => by simp [init] at h
        memOn := fun l τ h => by simp [init] at h
        onMem := fun τ h => by simp [init] at h
        mem := fun l τ h => by simp [init] at h
        spinMem := fun c h => by simp [init, sleeping] at h
        popSpin := fun c h => by simp [init, popping] at h
        popNot := fun c h => by simp [init, popping] at h
        popU := fun c c' h => by simp [init, popping] at h
        movNot := fun c h => by simp [init, moving] at h
        movSpin := fun c h => by simp [init, moving] at h
        cntOK := fun l h => by simp [init] at h
        cntLowOK := fun c l h => by simp [init, cntLow] at h
        cntHighOK := fun c l h => by simp [init, cntHigh, moving] at h
        actNE := fun l h => by simp [init] at h
        carry := fun l h => by simp [init] at h
        carry0 := fun c l h => by simp [init] at h
        sobjOK := fun l h => by simp [init] at h
        inactive := fun u _ _ => ⟨fun p _ => ⟨rfl, rfl⟩, rfl, rfl⟩
        ownInj := fun τ τ' h => absurd h (nolive τ)
        ownLiveT := fun τ h => absurd h (nolive τ)
        ltsLive := fun l h => by simp [init] at h
        ltsInj := fun l l' h => by simp [init] at h
        dead := ⟨rfl, rfl, rfl⟩
        ownDead := fun τ _ => ⟨rfl, rfl⟩
        ltsDead := fun l _ => rfl
        zero := fun _ _ => rfl }
    · constructor <;> simp [init, sleeping, popping] <;> omega⟩

/-! ## The chain lock -/

theorem holding_of_inCrit {c : Cpu} (h : inCrit c) : holding c := by
  unfold inCrit holding at *; omega

theorem holding_of_freshSv {c : Cpu} (h : freshSv c) : holding c := by
  unfold freshSv holding at *; omega

/-- Two CPUs in chain sections for the same chain are the same CPU. -/
theorem Inv.chainMutex (h : Inv s) (c c' : Fin n) (hc : inCrit (s.cpu c))
    (hc' : inCrit (s.cpu c')) (hb : (s.cpu c).l "b" = (s.cpu c').l "b") : c = c' := by
  refine Classical.byContradiction fun hne => ?_
  have h1 := (h.lkCpu c).2.2 hc
  have h2 := (h.lkCpu c').2.2 hc'
  have := h.lkTk c c' hne (holding_of_inCrit hc) (holding_of_inCrit hc') hb
  rw [hb] at h1
  exact this (h1.trans h2.symm)

/-- `chain_exclusive`, of a state that satisfies the invariant. -/
theorem Inv.chainExclusive (h : Inv s) : ChainExclusive s :=
  fun c c' hc hc' hb => h.chainMutex c c' hc hc' hb

/-- Two CPUs in chain sections for the same lock are the same CPU. -/
theorem Inv.sameLock (h : Inv s) {W : Nat → List Nat} (hW : ∀ c, CpuOK s.g W (s.cpu c))
    (c c' : Fin n) (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  apply h.chainMutex c c' hc hc'
  rw [(hW c).bChain (by unfold inCrit at hc; omega),
    (hW c').bChain (by unfold inCrit at hc'; omega), hl]

/-! ## The roles are inside the chain section -/

theorem inCrit_of_appended {c : Cpu} (h : appended c) : inCrit c := by
  unfold appended inCrit at *; omega
theorem inCrit_of_popping {c : Cpu} (h : popping c) : inCrit c := by
  unfold popping inCrit at *; omega
theorem inCrit_of_moving {c : Cpu} (h : moving c) : inCrit c := by
  unfold moving inCrit at *; omega
theorem inCrit_of_tailStale {c : Cpu} {i : Nat} (h : tailStale c i) : inCrit c := by
  unfold tailStale inCrit at *; omega
theorem inCrit_of_prevStale {c : Cpu} {b : Nat} (h : prevStale c b) : inCrit c := by
  unfold prevStale inCrit at *; omega
theorem inCrit_of_priStale {c : Cpu} {τ : Nat} (h : priStale c τ) : inCrit c := by
  unfold priStale inCrit at *; omega
theorem inCrit_of_enrolling {c : Cpu} {τ : Nat} (h : enrolling c τ) : inCrit c := by
  unfold enrolling inCrit at *; omega
theorem inCrit_of_unlinked {c : Cpu} {τ : Nat} (h : unlinked c τ) : inCrit c := by
  unfold unlinked moving inCrit at *; omega
theorem inCrit_of_cntLow {c : Cpu} {l : Nat} (h : cntLow c l) : inCrit c := by
  unfold cntLow inCrit at *; omega
theorem inCrit_of_cntHigh {c : Cpu} {l : Nat} (h : cntHigh c l) : inCrit c := by
  unfold cntHigh moving inCrit at *; omega
theorem inCrit_of_emptyWin {c : Cpu} {l : Nat} (h : emptyWin c l) : inCrit c := by
  unfold emptyWin moving inCrit at *; omega
theorem inCrit_of_transit {c : Cpu} {l τ : Nat} (h : transit c l τ) : inCrit c := by
  unfold transit moving inCrit at *; omega
theorem inCrit_of_swapWin {c : Cpu} {l : Nat} (h : swapWin c l) : inCrit c := by
  unfold swapWin inCrit at *; omega
theorem inCrit_of_sobjWin {c : Cpu} {u : Nat} (h : sobjWin c u) : inCrit c := by
  unfold sobjWin inCrit at *; omega

/-- At most one CPU has a window open on a lock: the windows are
inside the lock's chain section. -/
theorem Inv.win_unique (h : Inv s) {W : Nat → List Nat} (hW : ∀ c, CpuOK s.g W (s.cpu c))
    {c c' : Fin n} {l : Nat} (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hl : (s.cpu c).l "l" = l) (hl' : (s.cpu c').l "l" = l) : c = c' :=
  h.sameLock hW c c' hc hc' (hl.trans hl'.symm)

/-! No `sorry` beneath the lemmas. -/

/-- info: 'Concurrency.Turnstile2.inv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_init

end Concurrency.Turnstile2
