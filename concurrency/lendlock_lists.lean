-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_view_step
import concurrency.turnstile2_named

/-!
# concurrency/lendlock_lists.lean

What the view gives of concurrency/lendlock.lean's listing, in the
listing's own words (PLAN.md, "G8b", (i)): theorems of
concurrency/turnstile2.lean's family read back across the relation
of concurrency/lendlock_view.lean. Of every state the listing
reaches on at most four CPUs (`n + n ≤ 8`: each CPU is two agents of
that program's eight threads), under SC.

* `view_reach`: the state is seen as a reachable state of
  turnstile2.lean's program, so that program's invariant holds of
  what is seen (`view_inv`): the form in which a later module takes
  any clause of `ListsOK` or `CpuOK` it needs.
* `wake_finds_blocked`: the wake's compare-and-swap (335) finds its
  thread BLOCKED.
* `queue_lists`: every level of every turnstile is a list by `tnext`
  from its head, without repeats, and no thread is on two.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-- **The view, of every reachable state.** -/
theorem view_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    View s :=
  (vinv_reach hn h).view

/-- The view with turnstile2.lean's invariant of the state seen. -/
theorem view_inv (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    ∃ s2 : Sys (n + n), Rel s s2 ∧ Concurrency.Turnstile2.Inv s2 ∧
      Reach Concurrency.Turnstile2.prog (init (n + n)) s2 := by
  obtain ⟨s2, hr, hR⟩ := view_reach hn h
  exact ⟨s2, hR, Concurrency.Turnstile2.inv_reach hn hr, hr⟩

/-- A wake's compare-and-swap finds its thread BLOCKED. -/
def WakeFindsBlocked (s : Sys n) : Prop :=
  ∀ c : Fin n, (s.cpu c).pc = 335 → s.g "state" ((s.cpu c).l "t") = BLOCKED

/-- **A wake finds its thread BLOCKED.** The thread a release popped
(259 to 299) is asleep and stays BLOCKED until the popper's
compare-and-swap: turnstile2_inv.lean's `blockedT`, of the thread's
agent at its pc 92. -/
theorem wake_finds_blocked (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) : WakeFindsBlocked s := by
  intro c hp
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu c
  have hp2 : (s2.cpu (aI c)).pc = 92 := by rw [hC.apc, hp]; rfl
  have ht : (s2.cpu (aI c)).l "t" = (s.cpu c).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hpop : Concurrency.Turnstile2.popping (s2.cpu (aI c)) := by
    unfold Concurrency.Turnstile2.popping; omega
  have hle : (s.cpu c).l "t" ≤ n := by
    have := popped_real hR hL (aI c) hpop
    simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
  have hb := (hC2 (aI c)).blockedT hpop
  simp only [Concurrency.Turnstile2.poppedT, hp2, ht] at hb
  have hb' : s2.g "state" ((s.cpu c).l "t") = 0 := hb
  rw [hR.mem.st _ hle] at hb'
  exact mask_eq_zero.1 hb'

/-- The queue's lists: a witness of every level of every turnstile. -/
def QueueLists (s : Sys n) : Prop :=
  ∃ W : Nat → List Nat,
    (∀ i, Chain (Concurrency.Turnstile2.Nxt s.g) (s.g "head" i) (W i)) ∧
    (∀ i, (W i).Nodup) ∧ ∀ i i' τ, τ ∈ W i → τ ∈ W i' → i = i'

/-- **The queue's lists.** -/
theorem queue_lists (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) : QueueLists s := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨W, hL, -⟩ := hT.lists
  have e : Concurrency.Turnstile2.Nxt s2.g = Concurrency.Turnstile2.Nxt s.g := by
    funext a b; simp only [Concurrency.Turnstile2.Nxt, hR.mem.lw "tnext" (by decide)]
  refine ⟨W, fun i => ?_, hL.nodup, hL.disj⟩
  have := hL.chain i
  rw [e, hR.mem.lw "head" (by decide)] at this
  exact this

/-- info: 'Concurrency.LendLock.wake_finds_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_finds_blocked

/-- info: 'Concurrency.LendLock.queue_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queue_lists

end Concurrency.LendLock
