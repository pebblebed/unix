-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_irq3

/-!
# scheduler/loop_mark3.lean

A CPU marked to reschedule is at its pass's entry within one arrival
(PLAN.md, G8's list (c), G8o). Of the scheduler's whole loop
(scheduler/whole3.lean) on the schedules the tick's discipline
allows (scheduler/loop_irq3.lean).

The discipline's clock of a CPU counts toward the slice `TS` and may
run fast: reaching `TS` is need-resched being set, by the tick, by a
reschedule interrupt, or by the CPU's own thread. The last is the
releaser's mark: a thread that gives back a level it was lent stores
1 in its CPU's need-resched word (scheduler/runqueue3.lean,
`sched_relevel`; runqueue3_mark.lean, `mark_set`), because its level
may have fallen below a thread's that waits on its queue.

    marked_bounded   a CPU in its thread's own code whose clock has
                     reached the slice is at its drain's exchange
                     before the CPUs it waits on have taken `WORK n`
                     steps between them

`WORK n` is one arrival with its run queue's lock and the waits for
it: the model's value for the stretch INTR_OFF_MAX and CORE_MAX bound
(scheduler/INVARIANTS.md, "The tick brings a CPU to the scheduler").
The pass then enqueues the thread switched from at its level and
claims the best thread of the CPU's queues within SCHED_MAX n
(root_live3.lean, `claim_in_pass`).

Read, not proved: that the kernel's schedule with the mark set is
this discipline's with the clock at `TS`, which is preempt_enable
honouring need-resched at the release of the chain lock the releaser
holds (concurrency/corelock_prims.h) and the return from interrupt
honouring it; and that the program's enqueue is the kernel's once the
kernel calls the run queue's third family (PLAN.md, G8o: whole3's
port).
-/

set_option warningAsError true

namespace Scheduler.Whole3
open Model

variable {n : Nat} {s : Sys n}

/-- **A marked CPU reschedules within one arrival.** -/
theorem marked_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {TS : Nat} {m0 m : Clock n}
    (hr : PReach prog (tick TS) m0 (init n) m s) (hS : ¬ inSched (s.cpu d).pc)
    (hm : TS ≤ m d) {σ : Trace n} {c : Nat} (hd : Paced prog (tick TS) m s σ)
    (ha : Awaited prog (Out d) (Aw d) s σ c) : c ≤ WORK n := by
  have h65 : (s.cpu d).pc ≤ 69 := by
    have := pc_lt hn hr.reach d; unfold inSched at hS; omega
  have hE : EMeas TS d (m d) s (wrk s (s.cpu d)) :=
    ⟨fun h => absurd h hS, fun _ => by simp [Nat.not_lt.2 hm]⟩
  exact Nat.le_trans ((enter_ranked hn TS m0 d).bound hr hE hd ha) (wrk_le h65)

/-- info: 'Scheduler.Whole3.marked_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms marked_bounded

end Scheduler.Whole3
