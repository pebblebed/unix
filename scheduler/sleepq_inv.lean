-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq_w1
import scheduler.sleepq_w2
import scheduler.sleepq_w3

/-!
# scheduler/sleepq_inv.lean

The step theorem over scheduler/sleepq.lean's invariant, assembled from
its windows (scheduler/sleepq_w1..3.lean), the invariant in every
reachable state of the test, and what it says, for any number of CPUs up
to the test's threads:

* `lists_ok`: each lock's list is a chain from its head through `nxt`
  without repeats, the lists are disjoint, and a thread on a list names
  that list's lock in its `sq_idx`, but for a requeue's move between its
  link on the new list and its exchange of the index.
* `wake_blocked`: every wake's compare-and-swap of a thread's state finds
  it BLOCKED (wake's, requeue's wake share's, kick's): the waker never
  wakes a thread that is not asleep.
* `kick_in_flight`: a thread on a list whose mark is set has a kick in
  flight for it, which will find it under the lock its index names; the
  property the requeue race broke (PLAN.md, Status).
* `wait_reason`: a wait returns a reason, never 0: a kick for an earlier
  wait that finds the thread in a later one leaves it alone.
* `lock_excl`: one CPU at a time holds a sleep-queue lock.

The program is the sequentially consistent one; its x86-TSO version is
owed (PLAN.md, proof backlog), as for the modules that do not yet have
theirs. The channel hash, `sched_wake`'s and `schedule`'s bodies, the
callout and the user access are abstracted as scheduler/sleepq.lean says.
-/

set_option warningAsError true

namespace Scheduler.Sleepq
open Model

variable {n : Nat}

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h0 : (s.cpu k).pc < 30
  · exact inv_step_w0 s k v h h0
  by_cases h1 : (s.cpu k).pc < 60
  · exact inv_step_w1 s k v h (by omega) h1
  by_cases h2 : (s.cpu k).pc < 90
  · exact inv_step_w2 s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 120
  · exact inv_step_w3 s k v h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 150
  · exact inv_step_w4 s k v h (by omega) h4
  by_cases h5 : (s.cpu k).pc < 180
  · exact inv_step_w5 s k v h (by omega) h5
  by_cases h6 : (s.cpu k).pc < 210
  · exact inv_step_w6 s k v h (by omega) h6
  by_cases h7 : (s.cpu k).pc < 240
  · exact inv_step_w7 s k v h (by omega) h7
  by_cases h8 : (s.cpu k).pc < 270
  · exact inv_step_w8 s k v h (by omega) h8
  by_cases h9 : (s.cpu k).pc < 300
  · exact inv_step_w9 s k v h (by omega) h9
  by_cases h10 : (s.cpu k).pc < 330
  · exact inv_step_w10 s k v h (by omega) h10
  by_cases h11 : (s.cpu k).pc < 360
  · exact inv_step_w11 s k v h (by omega) h11
  · exact inv_step_w12 s k v h (by omega)

theorem inv_reach {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init hn) (fun s k v hs => inv_step s k v hs) h

/-! ## What the invariant says -/

/-- The lists are well formed, and a thread on one names its lock. -/
theorem lists_ok {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) :
    ∃ L : Nat → List Nat,
      (∀ q, 1 ≤ q → q ≤ NQ → Chain (Nxt s.g) (s.g "head" q) (L q) ∧ (L q).Nodup) ∧
      (∀ q q' τ, τ ∈ L q → τ ∈ L q' → q = q') ∧
      (∀ q τ, τ ∈ L q → s.g "sqi" τ = q ∨
        ∃ c, sqiLag (s.cpu c) ∧ (s.cpu c).l "ut" = τ ∧ (s.cpu c).l "j" = q) := by
  obtain ⟨L, hc, _⟩ := (inv_reach hn h).lists
  refine ⟨L, fun q h1 h2 => ⟨hc.ls.chain q h1 h2, hc.ls.nodup q⟩, hc.ls.disj, fun q τ hτ => ?_⟩
  rcases hc.th.sqiOn q τ hτ with e | ⟨c, e1, e2⟩
  · exact Or.inl e
  · right
    have hr := list_range hc hτ
    have hτ0 : τ ≠ 0 := (hc.ls.chain q hr.1 hr.2).mem_ne_zero hτ
    have hs : sqiLag (s.cpu c) := Classical.byContradiction fun hn' => by
      unfold view at e1; simp [hn'] at e1; exact hτ0 e1.symm
    refine ⟨c, hs, ?_, ?_⟩
    · unfold view at e1; simpa [hs] using e1
    · unfold view at e2; simpa [hs] using e2

/-- T2: every wake's compare-and-swap finds its thread BLOCKED. -/
theorem wake_blocked {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = 141 ∨ (s.cpu c).pc = 218 ∨ (s.cpu c).pc = 276 →
      s.g "state" ((s.cpu c).l "dt") = BLOCKED) ∧
    ((s.cpu c).pc = 352 → s.g "state" ((s.cpu c).l "kt") = BLOCKED) := by
  have hi := inv_reach hn h
  obtain ⟨L, hc, _⟩ := hi.lists
  have hl := hi.loc c
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hph : (view (s.cpu c)).ph ≠ 4 := fun e => by have := view_ph4 e; omega
    have hoff : (view (s.cpu c)).off = (s.cpu c).l "dt" := by
      rw [view_off_of (by unfold pending; omega)]
      rcases hp with hp | hp | hp
      · rw [hl.uD1b (by omega), hl.dD1b (by omega)]
      · rw [hl.uD2b (by omega), hl.dD2b (by omega)]
      · rw [hl.uD3b (by omega), hl.dD3b (by omega)]
    have h0 : (view (s.cpu c)).off ≠ 0 := by
      rw [hoff]
      rcases hp with hp | hp | hp
      · rw [hl.dD1b (by omega)]; exact hl.ncNZ (by omega)
      · rw [hl.dD2b (by omega)]; exact hl.ncNZ (by omega)
      · rw [hl.dD3b (by omega)]; exact hl.ncNZ (by omega)
    have := (off_facts hi hc c h0 hph).2
    rw [hoff] at this; exact this
  · have hph : (view (s.cpu c)).ph ≠ 4 := fun e => by have := view_ph4 e; omega
    have hoff : (view (s.cpu c)).off = (s.cpu c).l "kt" := by
      rw [view_off_of (by unfold pending; omega), hl.uKb (by omega)]
    have h0 : (view (s.cpu c)).off ≠ 0 := by rw [hoff]; have := hl.kT (by omega); omega
    have := (off_facts hi hc c h0 hph).2
    rw [hoff] at this; exact this

/-- T3: a thread on a lock's list (the chain through `nxt` from its head)
with its mark set has a kick in flight for it. -/
theorem kick_in_flight {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) {q τ : Nat} {l : List Nat}
    (hq : 1 ≤ q ∧ q ≤ NQ) (hl : Chain (Nxt s.g) (s.g "head" q) l) (hτ : τ ∈ l) (hm : s.g "mark" τ ≠ 0) :
    ∃ c, kicking (s.cpu c) ∧ (s.cpu c).l "kt" = τ := by
  obtain ⟨L, hc, _⟩ := (inv_reach hn h).lists
  have e : l = L q := Chain.unique (fun _ _ _ h1 h2 => h1.symm.trans h2) hl (hc.ls.chain q hq.1 hq.2)
  subst e
  have hτ0 : τ ≠ 0 := hl.mem_ne_zero hτ
  obtain ⟨c, hk⟩ := hc.th.kickOK τ hτ0 (Or.inl ⟨q, hτ⟩) hm
  have hkk : kicking (s.cpu c) := Classical.byContradiction fun hn' => by
    unfold view at hk; simp [hn'] at hk; exact hτ0 hk.symm
  refine ⟨c, hkk, ?_⟩
  unfold view at hk; simpa [hkk] using hk

/-- T4: a wait returns a reason. -/
theorem wait_reason {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 92) : (s.cpu c).l "r" ≠ 0 :=
  ((inv_reach hn h).loc c).rRet (Or.inr (Or.inr (Or.inr hp)))

/-- A requeue moves a thread only having read its mark clear under
the list's lock (X12a (ii); X11c's (3)(a)): from the move's first
instruction to the store of the new channel, the mark the requeue
read is 0. A thread whose mark it found set it does not move: it is
in the other arm, at `dequeue_wake` (pcs 257 to 276), with the mark
it read, which is not 0, as the reason. -/
theorem requeue_moves_unmarked {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) (c : Fin n) :
    (278 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 306 → (s.cpu c).l "mk" = 0) ∧
    (257 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 274 →
      (s.cpu c).l "mk" ≠ 0 ∧ (260 ≤ (s.cpu c).pc → (s.cpu c).l "reason" = (s.cpu c).l "mk")) := by
  have hl := (inv_reach hn h).loc c
  exact ⟨hl.mk0, fun hp => ⟨hl.mkNZ hp, fun h1 => hl.rs3 ⟨h1, hp.2⟩⟩⟩

/-- One CPU at a time holds a sleep-queue lock. -/
theorem lock_excl {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) {c c' : Fin n} {q : Nat}
    (h1 : ownsQ (s.cpu c) q) (h2 : ownsQ (s.cpu c') q) : c = c' := by
  have hi := inv_reach hn h
  obtain ⟨L, hc, _⟩ := hi.lists
  exact hi.excl hc h1 h2

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Sleepq.lists_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_ok
/-- info: 'Scheduler.Sleepq.wake_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_blocked
/-- info: 'Scheduler.Sleepq.kick_in_flight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kick_in_flight
/-- info: 'Scheduler.Sleepq.wait_reason' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_reason
/-- info: 'Scheduler.Sleepq.lock_excl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_excl
/-- info: 'Scheduler.Sleepq.requeue_moves_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms requeue_moves_unmarked

end Scheduler.Sleepq
