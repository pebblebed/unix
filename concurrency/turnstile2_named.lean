-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_thm
import concurrency.turnstile2_step2

/-!
# concurrency/turnstile2_named.lean

The named theorems of concurrency/turnstile2.lean's program (PLAN.md,
B2's T.8): each statement of concurrency/turnstile2_inv.lean's "The
statements owed" and "What the walk reads", of every reachable state,
by `inv_reach` of concurrency/turnstile2_thm.lean. Nothing is proved
again; as in concurrency/turnstile_step.lean each theorem reads its
clause off `Inv`, its witness's `ListsOK` and the CPUs' `CpuOK`.

* `chain_exclusive`: `Inv.chainExclusive` (the tickets).
* `wake_finds_blocked`: `CpuOK.blockedT` at pc 92.
* `ownership`: `ownLiveT`, and `ownInj` with no CPU at the swap.
* `active_named`: `sobjOK` and `ltsInj`.
* `fifos`: `nodup`, `disj` and `cntOK`, read against any list the
  reader walks from a head (`Chain.unique`).
* `pop_unlisted`, `pop_exclusive`: `popNot`, `popU`.
* `wake_takes_best`: `found`, `tsActive` and `below` at pc 63.
* `on_under_chain`: `Inv.enrolled` of concurrency/turnstile2_step2.lean.
* `awake_off`: `onMem`, with `mem`, `popSpin`, `movSpin` and `woken`
  excluding each way a thread outside its block could be named.
* `wake_cleared`: `CpuOK.onClr`.
* `move_enrolled`: `CpuOK.onT`.

The wakers' form at pc 92 is concurrency/turnstile2_wakers.lean.
-/

set_option warningAsError true

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

theorem Nxt_functional {g : Store} {a b b' : Nat} (h1 : Nxt g a b) (h2 : Nxt g a b') : b = b' :=
  h1.symm.trans h2

/-- Any list a reader walks from a head is the witness's. -/
theorem ListsOK.chain_eq {W : Nat → List Nat} (hL : ListsOK s W) {i : Nat} {L : List Nat}
    (hc : Chain (Nxt s.g) (s.g "head" i) L) : L = W i :=
  Chain.unique (R := Nxt s.g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hc (hL.chain i)

theorem total_congr {W W' : Nat → List Nat} {u : Nat}
    (e : ∀ p, p < NPRIO → W' (u * NPRIO + p) = W (u * NPRIO + p)) : total W' u = total W u := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [e p (List.mem_range.1 hp)]

/-! ## The statements owed -/

/-- No two CPUs are inside the same chain's lock section. -/
theorem chain_exclusive (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : ChainExclusive s :=
  (inv_reach hn h).chainExclusive

/-- The wake's compare-and-swap finds its thread BLOCKED: no lost
wakeup. -/
theorem wake_finds_blocked (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) :
    WakeFindsBlocked s := by
  intro c hp
  obtain ⟨W, -, hC⟩ := (inv_reach hn h).lists
  have hb := (hC c).blockedT (Or.inr ⟨by omega, by omega⟩)
  unfold poppedT at hb
  rwa [ite_eq_right (by omega)] at hb

/-- With no swap under way the live threads' turnstiles are distinct,
and each is a live thread's. -/
theorem ownership (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Ownership s := by
  obtain ⟨W, hL, -⟩ := (inv_reach hn h).lists
  exact ⟨hL.ownLiveT, fun hno τ τ' hτ hτ' hne => hL.ownInj τ τ' hτ hτ' hne fun c hc => hno c hc.1⟩

/-- A lock's turnstile names the lock outside the store that marks it,
and no two locks name one turnstile. -/
theorem active_named (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : ActiveNamed s := by
  obtain ⟨W, hL, -⟩ := (inv_reach hn h).lists
  exact ⟨hL.sobjOK, hL.ltsInj⟩

/-- The lists are duplicate-free, a thread is on one list at most, and
with no window open a lock's count is the sum of its levels. -/
theorem fifos (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Fifos s := by
  obtain ⟨W, hL, -⟩ := (inv_reach hn h).lists
  refine ⟨fun i L hc => hL.chain_eq hc ▸ hL.nodup i, ?_, ?_⟩
  · rintro i i' τ ⟨L, hc, hm⟩ ⟨L', hc', hm'⟩
    exact hL.disj i i' τ (hL.chain_eq hc ▸ hm) (hL.chain_eq hc' ▸ hm')
  · intro l hl hlo hhi W' hW'
    rw [hL.cntOK l hl hlo hhi]
    exact (total_congr fun p hp => hL.chain_eq (hW' p hp)).symm

/-- The thread a waker has unlinked is on no list. -/
theorem pop_unlisted (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : PopUnlisted s := by
  rintro c hc i ⟨L, hch, hm⟩
  obtain ⟨W, hL, -⟩ := (inv_reach hn h).lists
  exact hL.popNot c hc i (hL.chain_eq hch ▸ hm)

/-- Two wakers have unlinked different threads. -/
theorem pop_exclusive (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : PopExclusive s := by
  obtain ⟨W, hL, -⟩ := (inv_reach hn h).lists
  exact hL.popU

/-- At the wake's unlink (pc 63) the thread is the head of level `q`
of the lock's turnstile, and every better level is empty. -/
theorem wake_takes_best (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : WakeTakesBest s := by
  intro c hp
  obtain ⟨W, hL, hC⟩ := (inv_reach hn h).lists
  obtain ⟨ht0, hq, hd⟩ := (hC c).found (by omega)
  refine ⟨hq, ((hC c).tsActive (by omega)).1.symm, ?_, (hC c).below (by omega)⟩
  obtain ⟨_, L', e, -, -⟩ := (hL.chain (iQ (s.cpu c))).uncons (by rw [hd]; exact ht0)
  refine ⟨L', ?_⟩
  rw [← hd]
  exact e ▸ hL.chain _

/-! ## What the walk reads -/

/-- Inside a lock's chain section, outside the CPU's own windows, a
thread whose `on` names the lock sleeps on it at the level its `tpri`
says. -/
theorem on_under_chain (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : OnUnderChain s := by
  intro c τ hc hon hu he hp W' hW'
  have hi := inv_reach hn h
  obtain ⟨W, hL, hC⟩ := hi.lists
  have e := hi.enrolled hL hC c hc τ hon hu he hp
  exact ⟨e.1, e.2.1, (hL.chain_eq (hW' _)) ▸ e.2.2⟩

/-- A thread outside its block (before its exchange on `on`, or
running again after its wake) sleeps on no lock. -/
theorem awake_off (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : AwakeOff s := by
  intro c hc
  have hi := inv_reach hn h
  obtain ⟨W, hL, hC⟩ := hi.lists
  have same : ∀ c' : Fin n, c'.val + 1 = c.val + 1 → c' = c := fun c' e => Fin.ext (by omega)
  have hid : (s.cpu c).id + 1 = c.val + 1 := by rw [hi.ids c]
  -- asleep, the thread is at its last pc and WAKING, not BLOCKED
  have awake : sleeping (s.cpu c) → s.g "state" (c.val + 1) ≠ BLOCKED := by
    intro hs hb
    have hw := (hC c).woken (by unfold sleeping at hs; omega)
    rw [hid, hb] at hw
    exact absurd hw (by decide)
  refine Classical.byContradiction fun hne => ?_
  by_cases hu : ∃ c'', unlinked (s.cpu c'') (c.val + 1)
  · obtain ⟨c'', ht, hp⟩ := hu
    rcases hp with hp | hp | hp
    all_goals first
      | (have hpop : popping (s.cpu c'') := by unfold popping; omega
         have hpt : poppedT (s.cpu c'') = c.val + 1 := by
           unfold poppedT; rw [ite_eq_right (by omega)]; exact ht
         obtain ⟨c', e, hs⟩ := hL.popSpin c'' hpop
         have hb := (hC c'').blockedT hpop
         rw [hpt] at e hb
         exact awake (same c' e ▸ hs) hb)
      | (obtain ⟨hb, c', e, hs, -⟩ := hL.movSpin c'' hp
         rw [ht] at e hb
         exact awake (same c' e ▸ hs) hb)
  · by_cases he : ∃ c'', enrolling (s.cpu c'') (c.val + 1)
    · obtain ⟨c'', hself, hp⟩ := he
      have e : (s.cpu c'').id + 1 = c.val + 1 := by rw [← hself, (hC c'').self (by omega)]
      rw [hi.ids c''] at e
      have := same c'' e
      subst this
      omega
    · have hm := hL.onMem (c.val + 1) hne (fun c'' hc'' => hu ⟨c'', hc''⟩)
        (fun c'' hc'' => he ⟨c'', hc''⟩)
      obtain ⟨c', e, -, hr, hb⟩ := hL.mem _ _ hm.1 hm.2.1
      have := same c' e
      subst this
      rcases hr with hr | hr
      · unfold appended at hr; omega
      · exact awake hr (hb (Or.inr hr))

/-- At the wake's compare-and-swap the thread's `on` is already 0. -/
theorem wake_cleared (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : WakeCleared s := by
  intro c hp
  obtain ⟨W, -, hC⟩ := (inv_reach hn h).lists
  exact (hC c).onClr hp

/-- Inside the move the thread stays enrolled on the lock. -/
theorem move_enrolled (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : MoveEnrolled s := by
  intro c hp
  obtain ⟨W, -, hC⟩ := (inv_reach hn h).lists
  exact (hC c).onT hp

/-- info: 'Concurrency.Turnstile2.chain_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_exclusive
/-- info: 'Concurrency.Turnstile2.wake_finds_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_finds_blocked
/-- info: 'Concurrency.Turnstile2.ownership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ownership
/-- info: 'Concurrency.Turnstile2.active_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms active_named
/-- info: 'Concurrency.Turnstile2.fifos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fifos
/-- info: 'Concurrency.Turnstile2.pop_unlisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_unlisted
/-- info: 'Concurrency.Turnstile2.pop_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_exclusive
/-- info: 'Concurrency.Turnstile2.wake_takes_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_takes_best
/-- info: 'Concurrency.Turnstile2.on_under_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms on_under_chain
/-- info: 'Concurrency.Turnstile2.awake_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms awake_off
/-- info: 'Concurrency.Turnstile2.wake_cleared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_cleared
/-- info: 'Concurrency.Turnstile2.move_enrolled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_enrolled

end Concurrency.Turnstile2
