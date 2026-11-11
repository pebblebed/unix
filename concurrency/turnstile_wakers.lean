-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile_step

/-!
# concurrency/turnstile_wakers.lean

The turnstile's share of the wakers' discipline
(threads/thread_wakers.lean): what concurrency/turnstile.lean's
invariant says of the thread `turnstile_wakeone` holds at its
`sched_wake` (pc 64), in the form the lifetime theorem's join takes
it. Nothing is proved again: these are `wake_finds_blocked`,
`pop_unlisted`, `pop_exclusive` and `fifos`, the theorems
concurrency/turnstile_step.lean exports.

* `wake_takes_one`: the thread popped is some CPU's thread asleep in
  `turnstile_block` (it appended itself under the chain lock and
  held that lock across its switch), it is BLOCKED, it is on no
  lock's FIFO, and no other waker has it.
* `queued_in_block`: a thread on a FIFO is in its own
  `turnstile_block`, appended or asleep; a thread that is not
  there, the caller of thread_exit among them, is on none. This is
  `fifos`' second clause, by the name the join uses.
-/

set_option warningAsError true

namespace Concurrency.Turnstile
open Model

variable {n : Nat}

/-- The thread a wake holds at its compare-and-swap is asleep in its
block, is BLOCKED, is on no FIFO and is in no other waker's hand. -/
theorem wake_takes_one {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 64) :
    (∃ c' : Fin n, c'.val + 1 = (s.cpu c).l "t" ∧ spinning (s.cpu c')) ∧
    s.g "state" ((s.cpu c).l "t") = BLOCKED ∧
    (∀ l L', Chain (Nxt s.g) (s.g "head" (s.g "lts" l)) L' → (s.cpu c).l "t" ∉ L') ∧
    (∀ c', (s.cpu c').pc = 64 → (s.cpu c').l "t" = (s.cpu c).l "t" → c' = c) := by
  obtain ⟨hb, hs⟩ := wake_finds_blocked hn h c hp
  have hpop : popping (s.cpu c) := by unfold popping; omega
  exact ⟨hs, hb, fun l _ hc => pop_unlisted hn h c hpop l hc,
    fun c' hp' e => pop_exclusive hn h c' c (by unfold popping; omega) hpop e⟩

/-- A thread on a lock's FIFO is some CPU's thread in its block on
that lock. -/
theorem queued_in_block {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) {l τ : Nat}
    {L' : List Nat} (hc : Chain (Nxt s.g) (s.g "head" (s.g "lts" l)) L') (hτ : τ ∈ L') :
    ∃ c : Fin n, c.val + 1 = τ ∧ (s.cpu c).l "l" = l ∧
      (appended (s.cpu c) ∨ spinning (s.cpu c)) := by
  obtain ⟨L, hch, hmem, -⟩ := fifos hn h
  have eq : L' = L l :=
    Chain.unique (R := Nxt s.g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hc (hch l).1
  rw [eq] at hτ
  obtain ⟨c, e, hl, hr⟩ := hmem l τ hτ
  rcases hr with hr | hr
  · exact ⟨c, e, hl, Or.inl hr⟩
  · exact ⟨c, e, hl, Or.inr hr.1⟩

/-- info: 'Concurrency.Turnstile.wake_takes_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_takes_one
/-- info: 'Concurrency.Turnstile.queued_in_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queued_in_block

end Concurrency.Turnstile
