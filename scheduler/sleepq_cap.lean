-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq_wakers
import threads.threads_max

/-!
# scheduler/sleepq_cap.lean

What the cap on threads bounds in the sleep queues (PLAN.md, X11c;
scheduler/INVARIANTS.md, "What the cap on threads bounds"): of
scheduler/sleepq.lean's program, in every reachable state a sleep
queue's list holds at most THREADS_MAX waiters (`queue_capped`).

For distinct-channel moves and for wakes, `sleepq_requeue` and `sleepq_wake`
loop over two things: their counts (`nwake`, `nmove`, `n`), a trip a
waiter woken or moved, which the caller bounds (proc/sys.c's futex
gives at most FUTEX_BATCH a call; trusted); and, inside each trip,
`next_on`'s scan of the queue's list from its head for the next
waiter on the channel, a step a waiter of the list, which is this
theorem's. A wake's trips are also at most the list: each takes a
waiter off it. So a section of the requeue is at most (the counts,
or the list) trips of (the list) steps each: quadratic in the cap
at worst, which PLAN.md's X11d and X12 should know. Stating the
trips themselves is a ranking over the program's three hundred pcs
and is not here. The same-channel move share is a single read-only walk
under the source lock, bounded in sleepq_same.lean (`count_same`).

The kick's retries were not bounded by the cap, nor by anything:
`sleepq_kick` reads its thread's queue index, takes that queue's
lock, reads the index again, and goes round if a requeue moved the
thread meanwhile (pcs 312 to 348), and until 2026-11-15 each round
was one requeue by another CPU, of the same thread, as many as
asked. The owner chose X11c's (3)(a) (PLAN.md, X12a (ii)): a requeue
no longer moves a thread whose mark is set
(sleepq_inv.lean, `requeue_moves_unmarked`); it ends that wait. On
executions a kick now goes round at most KICK_ROUNDS_MAX = 2 times
while its thread's mark stays set (scheduler/sleepq_kick_sim.py:
the old schedule gives one round against a hundred requeues, the
worst schedule found two). That count is not yet a theorem of this
program: scheduler/INVARIANTS.md, "The kick's rounds", has the
statement and what its proof needs.

The instance's size. The program's threads are 1 to n, one a CPU,
and n is at most NTH = 4 (`Inv.small`): NTH is the cap's stand-in,
compared with it in `nth_capped` and read nowhere else here.
-/

set_option warningAsError true

namespace Scheduler.Sleepq
open Model

variable {n : Nat} {s : Sys n}

/-- The instance's threads are within the cap. -/
theorem nth_capped : NTH ≤ Threads.THREADS_MAX := by decide

/-- **A sleep queue holds at most THREADS_MAX waiters.** -/
theorem queue_capped (hn : n ≤ NTH) (h : Reach prog (init n) s) {q : Nat}
    (hq : 1 ≤ q ∧ q ≤ NQ) {l : List Nat} (hl : Chain (Nxt s.g) (s.g "head" q) l) :
    l.length ≤ Threads.THREADS_MAX := by
  obtain ⟨L, hL, -, -⟩ := lists_ok hn h
  have e : l = L q :=
    Chain.unique (R := Nxt s.g) (fun _ _ _ h1 h2 => h1.symm.trans h2) hl (hL q hq.1 hq.2).1
  refine Threads.nodup_capped nth_capped (e ▸ (hL q hq.1 hq.2).2) fun τ hτ => ?_
  obtain ⟨w, hw, -, -⟩ := listed_in_wait hn h hq hl hτ
  exact ⟨Chain.mem_ne_zero hl hτ, by have := w.isLt; omega⟩

/-- info: 'Scheduler.Sleepq.queue_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queue_capped

end Scheduler.Sleepq
