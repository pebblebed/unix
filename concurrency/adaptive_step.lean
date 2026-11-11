-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive

/-!
# concurrency/adaptive_step.lean

The adaptive lock's step theorem and the theorems that follow from it
(concurrency/INVARIANTS.md, "Adaptive lock"). The model, the invariant,
the special lemmas and the closers are concurrency/adaptive.lean; this
module is kept apart because the step theorem is the bulk of the build
(HACKING.md, "Lean heap"), so the definitions build and probe alone.
-/

namespace Concurrency.Adaptive
open Model

variable {n : Nat} {s : Sys n}

/-! ## The step theorem

In four windows of the pc: separate theorems, so each window's proof
is released when it is done (HACKING.md, "Lean heap"). -/

set_option maxHeartbeats 4000000 in
theorem inv_step_0_20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 20) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 20 with hp
  · omega
  · adaptive_local hp   -- pc 0
  · exact Inv.init1 k v h hp   -- pc 1
  · adaptive_local hp   -- pc 2
  · adaptive_local hp   -- pc 3
  · adaptive_local hp   -- pc 4
  · adaptive_local hp   -- pc 5
  · adaptive_local hp   -- pc 6
  · adaptive_local hp   -- pc 7
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0   -- pc 8
    · step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]
      simp only [h0, ite_true]
      exact Inv.casWin k h _ (Or.inl ⟨hp, rfl⟩) h0
    · step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]
      simp only [h0, ite_false]
      adaptive_close hp
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 9
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · adaptive_local hp   -- pc 10
  · exact absurd hp (h.cpu k).dead.1   -- pc 11
  · adaptive_local hp   -- pc 12
  · by_cases hc : (s.cpu k).l "st" = RUNNING   -- pc 13
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · adaptive_local hp   -- pc 14
  · adaptive_local hp   -- pc 15
  · adaptive_local hp   -- pc 16
  · adaptive_local hp   -- pc 17
  · step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]   -- pc 18
    exact Inv.lockTake k h _ (Or.inl ⟨hp, rfl⟩)
  · adaptive_local hp   -- pc 19
  · omega

set_option maxHeartbeats 4000000 in
theorem inv_step_20_40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 20 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 40) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 20 .. 40 with hp
  · omega
  · by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"   -- pc 20
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · adaptive_local hp   -- pc 21
  · adaptive_local hp   -- pc 22
  · adaptive_local hp   -- pc 23
  · exact Inv.setFlag k v h hp   -- pc 24
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0   -- pc 25
    · step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]
      simp only [h0, ite_true]
      exact Inv.casWin k h _ (Or.inr ⟨hp, rfl⟩) h0
    · step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]
      simp only [h0, ite_false]
      adaptive_close hp
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 26
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]   -- pc 27
    exact Inv.lockServe k h _ (Or.inl ⟨hp, rfl⟩)
  · adaptive_local hp   -- pc 28
  · adaptive_local hp   -- pc 29
  · exact absurd hp (h.cpu k).dead.2.1   -- pc 30
  · exact Inv.enroll k v h hp   -- pc 31
  · exact Inv.countUp k v h hp   -- pc 32
  · adaptive_local hp   -- pc 33
  · exact Inv.publishBlocked k v h hp   -- pc 34
  · step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]   -- pc 35
    exact Inv.lockServe k h _ (Or.inr (Or.inl ⟨hp, rfl⟩))
  · adaptive_local hp   -- pc 36
  · by_cases hc : (s.cpu k).l "st2" = BLOCKED   -- pc 37
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · adaptive_local hp   -- pc 38
  · adaptive_local hp   -- pc 39
  · omega

set_option maxHeartbeats 4000000 in
theorem inv_step_40_60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 40 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 60) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 40 .. 60 with hp
  · omega
  · adaptive_local hp   -- pc 40
  · exact Inv.resume k v h hp   -- pc 41
  · adaptive_local hp   -- pc 42
  · adaptive_local hp   -- pc 43
  · adaptive_local hp   -- pc 44
  · by_cases hc : (s.cpu k).l "off" = 1   -- pc 45
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · exact Inv.goOff k v h hp   -- pc 46
  · exact Inv.comeBack k v h hp   -- pc 47
  · adaptive_local hp   -- pc 48
  · exact Inv.releaseOwner k v h hp   -- pc 49
  · adaptive_local hp   -- pc 50
  · by_cases hc : (s.cpu k).l "w" = 0   -- pc 51
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · adaptive_local hp   -- pc 52
  · exact absurd hp (h.cpu k).dead.2.2   -- pc 53
  · adaptive_local hp   -- pc 54
  · adaptive_local hp   -- pc 55
  · step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]   -- pc 56
    exact Inv.lockTake k h _ (Or.inr ⟨hp, rfl⟩)
  · adaptive_local hp   -- pc 57
  · by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"   -- pc 58
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · adaptive_local hp   -- pc 59
  · omega

set_option maxHeartbeats 4000000 in
theorem inv_step_60_82 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 60 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 82) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 82 with hp
  · omega
  · adaptive_local hp   -- pc 60
  · adaptive_local hp   -- pc 61
  · adaptive_local hp   -- pc 62
  · by_cases hc : (s.cpu k).l "cnt" = 0   -- pc 63
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · adaptive_local hp   -- pc 64
  · adaptive_local hp   -- pc 65
  · adaptive_local hp   -- pc 66
  · adaptive_local hp   -- pc 67
  · by_cases hc : (s.cpu k).l "m" = (s.cpu k).l "l"   -- pc 68
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · adaptive_local hp   -- pc 69
  · adaptive_local hp   -- pc 70
  · adaptive_local hp   -- pc 71
  · exact Inv.cntWrite k v h hp   -- pc 72
  · exact Inv.popClear k v h hp   -- pc 73
  · exact Inv.wakeCas k v h hp   -- pc 74
  · adaptive_local hp   -- pc 75
  · by_cases hc : (s.cpu k).l "more" = 0   -- pc 76
    · adaptive_branch hp hc
    · adaptive_branch hp hc
  · exact Inv.clearFlag k v h hp   -- pc 77
  · adaptive_local hp   -- pc 78
  · step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]   -- pc 79
    exact Inv.lockServe k h _ (Or.inr (Or.inr ⟨hp, rfl⟩))
  · adaptive_local hp   -- pc 80
  · adaptive_local hp   -- pc 81
  · omega

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h82 : 82 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  by_cases h20 : (s.cpu k).pc < 20
  · exact inv_step_0_20 s k v h (by omega) h20
  by_cases h40 : (s.cpu k).pc < 40
  · exact inv_step_20_40 s k v h (by omega) h40
  by_cases h60 : (s.cpu k).pc < 60
  · exact inv_step_40_60 s k v h (by omega) h60
  exact inv_step_60_82 s k v h (by omega) (by omega)

/-! ## The theorems -/

theorem inv_reach {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init hn) (fun s k v hs => inv_step s k v hs) h

/-- No two threads hold the same lock. -/
theorem mutual_exclusion {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : holds (s.cpu c)) (hc' : holds (s.cpu c')) (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' :=
  (inv_reach hn h).mutex c c' hc hc' hl

/-- No two CPUs are inside the same chain's lock section. -/
theorem chain_exclusive {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c')) (hb : (s.cpu c).l "b" = (s.cpu c').l "b") : c = c' :=
  (inv_reach hn h).chainMutex c c' hc hc' hb

/-- A waker at the wake CAS finds its thread BLOCKED and asleep on its
CPU: no lost wakeup. -/
theorem wake_finds_blocked {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 74) :
    s.g "state" ((s.cpu c).l "t") = BLOCKED ∧
    ∃ c', c'.val + 1 = (s.cpu c).l "t" ∧ spinning (s.cpu c') :=
  ⟨((inv_reach hn h).cpu c).wakeBlocked hp, (inv_reach hn h).wakerSpin c hp⟩

/-- While any thread is enrolled on a lock, the lock's flag is set. -/
theorem waiters_flagged {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (τ : Nat)
    (hτ : s.g "onts" τ ≠ 0) : s.g "waiters" (s.g "onts" τ) = 1 :=
  (inv_reach hn h).flagCovers τ hτ

/-- A BLOCKED thread is enrolled on the lock it took, or has just been
popped by a waker that is at the wake CAS for it. -/
theorem blocked_enrolled {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : 2 ≤ (s.cpu c).pc) (hb : s.g "state" (c.val + 1) = BLOCKED) :
    (s.g "onts" (c.val + 1) = (s.cpu c).l "l" ∧ (s.cpu c).l "l" ≠ 0) ∨
    ∃ c', (s.cpu c').pc = 74 ∧ (s.cpu c').l "t" = c.val + 1 := by
  have hi := inv_reach hn h
  have hc := hi.cpu c
  have hid := hi.ids c
  rw [← hid] at hb ⊢
  have hl1 := hc.lRange (by
    by_cases h5 : 5 ≤ (s.cpu c).pc
    · exact h5
    · exfalso; have := hc.running (Or.inl ⟨hpc, by omega⟩); rw [hb] at this; simp [BLOCKED, RUNNING] at this)
  by_cases h35 : (s.cpu c).pc = 35
  · left; exact ⟨hc.ontsEnr ⟨by omega, by omega⟩, by omega⟩
  by_cases hsp : spinning (s.cpu c)
  · rcases hc.spin hsp with ⟨h1, _⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, by omega⟩
    · right
      obtain ⟨c', h3, h4⟩ := hi.spinBlocked c hsp (by rw [← hid]; exact h1) (by rw [← hid]; exact hb)
      exact ⟨c', h3, by rw [h4, hid]⟩
  by_cases h41 : (s.cpu c).pc = 41
  · exfalso; have := (hc.woken h41).1; rw [hb] at this; simp [BLOCKED, WAKING] at this
  by_cases h47 : away (s.cpu c)
  · exfalso; have := hc.off h47; rw [hb] at this; simp [BLOCKED, RUNNABLE] at this
  · exfalso
    have := hc.running (by
      by_cases h34 : (s.cpu c).pc ≤ 34
      · exact Or.inl ⟨hpc, h34⟩
      · exact Or.inr ⟨by unfold spinning at hsp; omega, h47⟩)
    rw [hb] at this; simp [BLOCKED, RUNNING] at this

/-- A holder off its CPU is RUNNABLE, and its lock's owner word still
names it. -/
theorem away_owns {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hc : away (s.cpu c)) :
    s.g "state" (c.val + 1) = RUNNABLE ∧ s.g "owner" ((s.cpu c).l "l") = c.val + 1 := by
  have hi := inv_reach hn h
  have hid := hi.ids c
  rw [← hid]
  exact ⟨(hi.cpu c).off hc, (hi.cpu c).holdS (by unfold away at hc; unfold holds; omega)⟩

/-! ### Under x86 total store order

Every write in the program is a read-modify-write, so TSO reachability
reduces to SC reachability (model/TSO.lean, `ReachT_storeFree`) and
the theorems transfer. This is the protocol class the SC model alone
would get wrong: the release reads the flag after clearing the owner,
the blocker re-tests the owner after setting the flag, and with plain
stores a store buffer could hide both. -/

theorem mutual_exclusion_tso (hn : n ≤ NTHREADS) {s : SysT n} (h : ReachT prog (initT n) s) (c c' : Fin n)
    (hc : holds (s.cpu c)) (hc' : holds (s.cpu c')) (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' :=
  mutual_exclusion hn (ReachT_storeFree prog_storeFree h).1 c c' hc hc' hl

theorem wake_finds_blocked_tso (hn : n ≤ NTHREADS) {s : SysT n} (h : ReachT prog (initT n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 74) :
    s.g "state" ((s.cpu c).l "t") = BLOCKED ∧
    ∃ c', c'.val + 1 = (s.cpu c).l "t" ∧ spinning (s.cpu c') :=
  wake_finds_blocked hn (ReachT_storeFree prog_storeFree h).1 c hp

theorem waiters_flagged_tso (hn : n ≤ NTHREADS) {s : SysT n} (h : ReachT prog (initT n) s) (τ : Nat)
    (hτ : s.g "onts" τ ≠ 0) : s.g "waiters" (s.g "onts" τ) = 1 :=
  waiters_flagged hn (ReachT_storeFree prog_storeFree h).1 τ hτ

/-- info: 'Concurrency.Adaptive.mutual_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion

/-- info: 'Concurrency.Adaptive.chain_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_exclusive

/-- info: 'Concurrency.Adaptive.wake_finds_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_finds_blocked

/-- info: 'Concurrency.Adaptive.waiters_flagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiters_flagged

/-- info: 'Concurrency.Adaptive.blocked_enrolled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blocked_enrolled

/-- info: 'Concurrency.Adaptive.away_owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms away_owns

/-- info: 'Concurrency.Adaptive.mutual_exclusion_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_tso

/-- info: 'Concurrency.Adaptive.wake_finds_blocked_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_finds_blocked_tso

end Concurrency.Adaptive
