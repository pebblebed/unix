-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_named

/-!
# concurrency/turnstile2_wakers.lean

The levelled turnstile's share of the wakers' discipline
(threads/thread_wakers.lean), as concurrency/turnstile_wakers.lean is
the first family's: what concurrency/turnstile2_inv.lean's invariant
says of the thread the wake holds at its compare-and-swap (pc 92), in
the form the lifetime theorem's join takes it. Nothing is proved
again: these read `ListsOK` and `CpuOK` off `inv_reach`
(concurrency/turnstile2_thm.lean), with concurrency/turnstile2_named.lean's
`wake_finds_blocked`, `pop_unlisted` and `pop_exclusive`.

* `pop_asleep`: from its unlink to the compare-and-swap, the thread a
  waker holds is some CPU's thread asleep in its block, and BLOCKED
  (`popSpin`, `blockedT`): it stays asleep until its popper wakes it.
  B1's walk reads this beside `popU` (`pop_exclusive`).
* `wake_takes_one`: at pc 92 that thread is asleep, BLOCKED, on no
  list, and no other waker at its compare-and-swap has it.
* `queued_in_block`: a thread on a level of a lock's turnstile is in
  its own block on that lock, linked or asleep, and BLOCKED once
  asleep (`mem`).
-/

set_option warningAsError true

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-- The thread a waker has unlinked is asleep in its block and BLOCKED,
up to the waker's compare-and-swap. -/
theorem pop_asleep (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hc : popping (s.cpu c)) :
    ∃ c' : Fin n, c'.val + 1 = poppedT (s.cpu c) ∧ sleeping (s.cpu c') ∧
      s.g "state" (poppedT (s.cpu c)) = BLOCKED := by
  obtain ⟨W, hL, hC⟩ := (inv_reach hn h).lists
  obtain ⟨c', e, hs⟩ := hL.popSpin c hc
  exact ⟨c', e, hs, (hC c).blockedT hc⟩

/-- The thread a wake holds at its compare-and-swap is asleep in its
block, is BLOCKED, is on no list and is in no other waker's hand
there. -/
theorem wake_takes_one (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 92) :
    (∃ c' : Fin n, c'.val + 1 = (s.cpu c).l "t" ∧ sleeping (s.cpu c')) ∧
    s.g "state" ((s.cpu c).l "t") = BLOCKED ∧
    (∀ i, ¬ onList s i ((s.cpu c).l "t")) ∧
    (∀ c' : Fin n, (s.cpu c').pc = 92 → (s.cpu c').l "t" = (s.cpu c).l "t" → c' = c) := by
  have hpop : ∀ c' : Fin n, (s.cpu c').pc = 92 → popping (s.cpu c') := fun c' hp' =>
    Or.inr ⟨by omega, by omega⟩
  have hpt : ∀ c' : Fin n, (s.cpu c').pc = 92 → poppedT (s.cpu c') = (s.cpu c').l "t" :=
    fun c' hp' => by unfold poppedT; rw [ite_eq_right (by omega)]
  obtain ⟨c', e, hs, -⟩ := pop_asleep hn h c (hpop c hp)
  rw [hpt c hp] at e
  refine ⟨⟨c', e, hs⟩, wake_finds_blocked hn h c hp, ?_, ?_⟩
  · have hu := pop_unlisted hn h c (hpop c hp)
    rwa [hpt c hp] at hu
  · intro c' hp' et
    exact pop_exclusive hn h c' c (hpop c' hp') (hpop c hp) (by rw [hpt c' hp', hpt c hp, et])

/-- A thread on a level of a lock's turnstile is some CPU's thread in
its block on that lock: linked under the chain lock, or asleep and
BLOCKED. -/
theorem queued_in_block (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) {l p τ : Nat}
    {L : List Nat} (hl : s.g "lts" l ≠ 0) (hp : p < NPRIO)
    (hc : Chain (Nxt s.g) (s.g "head" (s.g "lts" l * NPRIO + p)) L) (hτ : τ ∈ L) :
    ∃ c : Fin n, c.val + 1 = τ ∧ (s.cpu c).l "l" = l ∧
      (appended (s.cpu c) ∨ (sleeping (s.cpu c) ∧ s.g "state" τ = BLOCKED)) := by
  obtain ⟨W, hL, -⟩ := (inv_reach hn h).lists
  obtain ⟨c, e, hl', hr, hb⟩ := hL.mem l τ hl ⟨p, hp, hL.chain_eq hc ▸ hτ⟩
  rcases hr with hr | hr
  · exact ⟨c, e, hl', Or.inl hr⟩
  · exact ⟨c, e, hl', Or.inr ⟨hr, hb (Or.inr hr)⟩⟩

/-- info: 'Concurrency.Turnstile2.pop_asleep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_asleep
/-- info: 'Concurrency.Turnstile2.wake_takes_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_takes_one
/-- info: 'Concurrency.Turnstile2.queued_in_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queued_in_block

end Concurrency.Turnstile2
