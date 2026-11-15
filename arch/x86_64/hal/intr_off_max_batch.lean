-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.intr_off_max
import scheduler.whole3_live

/-!
# arch/x86_64/hal/intr_off_max_batch.lean

INTR_OFF_MAX with the pass's drain in batches (PLAN.md, X12b): what
arch/x86_64/hal/intr_off_max.lean's definition becomes when the
kernel's `wakelist_drain` is scheduler/wakebatch.lean's, and the
figure at four CPUs. Beside that module, not in it: the kernel's
drain is still the whole-list drain, so `INTR_OFF_MAX` there is still
the bound of the kernel that runs, and this is the bound of the one
the third family (scheduler/whole3.lean) is about. When the family
has its twins and the emitted C is switched, `INTR_OFF_MAX_B` is
`INTR_OFF_MAX` and this module goes into that one.

    INTR_OFF_MAX_B n = max (ALONE_MAX n)
                           (HEAD_MAX n EXIT_LOSSES_MAX
                            + PASS_MAX_B n + TAIL_MAX)
    PASS_MAX_B n = SCHED_MAX n + FPU_SYNC_MAX
    SCHED_MAX n  = DRAIN_BATCH * (41 + 53 n) + 11 + B118 n

the heads, the tails and the stretches alone as they are in
intr_off_max.lean, and `SCHED_MAX` scheduler/whole3_live.lean's:
THREADS_MAX is in no term of the pass. `B118 n` is the second
family's `B108 n` (417 + 318 n: the pick's five rounds, the switch,
the finish).

The figure at n = 4 (DRAIN_BATCH = 16): 6 924 model steps, where
intr_off_max.lean's is 260 915. The pass is 5 754 of it (it was
259 745) and is the largest term; the head is 1 039 since X12c (no
masked section of the callout code walks a list, and the callout
lock's wait is a theorem), where it was 49 307 and this figure
55 192.

What this is of. `pass_b` is the pass link's theorem for the batched
loop: scheduler/whole3_live.lean's `schedule_bounded`, in steps of
the CPUs awaited, for at most NCPU CPUs, of the program with the
model's batch (2, the kernel's sixteen's stand-in). The chain's
theorem, that every masked stretch is a head, a pass and a tail or a
stretch alone, is intr_off_max.lean's `chain_bounded` and is not
restated here: its links other than the pass are unchanged, and a
chain's cost with this pass is at most `INTR_OFF_MAX_B` by the same
three lines (`chain_bounded_b`).
-/

set_option warningAsError true

namespace Arch.IntrOff
open Model

/-- The scheduler's pass with the drain in batches, and the save it
forces. -/
def PASS_MAX_B (n : Nat) : Nat := Scheduler.Whole3.SCHED_MAX n + Arch.FpuDefer.FPU_SYNC_MAX

/-- INTR_OFF_MAX with that pass. -/
def INTR_OFF_MAX_B (n : Nat) : Nat :=
  max (ALONE_MAX n) (HEAD_MAX n EXIT_LOSSES_MAX + PASS_MAX_B n + TAIL_MAX)

/-- A chain's cost with the batched pass. -/
def Shape.costB (n losses : Nat) : Shape → Nat
  | .alone a => a.cost n
  | .through h t => h.cost n losses + PASS_MAX_B n + t.cost

/-- The pass's bound is an expression in `n` and DRAIN_BATCH: the cap
on threads is not in it. -/
theorem pass_b_eq (n : Nat) : PASS_MAX_B n =
    Scheduler.WakeBatch.DRAIN_BATCH * Scheduler.Whole3.TB n + 11 + Scheduler.Whole3.B118 n +
      Arch.FpuDefer.FPU_SYNC_MAX := rfl

/-- The pass (X10's row 15) with the drain in batches:
whole3_live.lean's `schedule_bounded`, from the pass's entry, in
steps of the CPUs awaited, for at most NCPU CPUs. -/
theorem pass_b {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach Scheduler.Whole3.prog (init n) s)
    (hp : (s.cpu d).pc = 70) {σ : Trace n} {c : Nat}
    (ha : Awaited Scheduler.Whole3.prog (Scheduler.Whole3.InSched d) (Scheduler.Whole3.Aw d) s σ c) :
    c ≤ PASS_MAX_B n :=
  Nat.le_trans (Scheduler.Whole3.schedule_bounded hn d hr hp ha) (Nat.le_add_right _ _)

/-- **Every chain with the batched pass ends within INTR_OFF_MAX_B**,
given the bound on thread_exit's losses that intr_off_max.lean's
`chain_bounded` takes. -/
theorem chain_bounded_b (n : Nat) {losses : Nat} (exit_losses : losses ≤ EXIT_LOSSES_MAX)
    (c : Shape) : c.costB n losses ≤ INTR_OFF_MAX_B n := by
  cases c with
  | alone a =>
    exact Nat.le_trans (le_maxOf (List.mem_map.2 ⟨a, Alone.mem_all a, rfl⟩)) (Nat.le_max_left _ _)
  | through h t =>
    have h1 : h.cost n losses ≤ HEAD_MAX n EXIT_LOSSES_MAX :=
      Nat.le_trans (Head.cost_mono n exit_losses h)
        (le_maxOf (List.mem_map.2 ⟨h, Head.mem_all h, rfl⟩))
    have h2 : t.cost ≤ TAIL_MAX := le_maxOf (List.mem_map.2 ⟨t, Tail.mem_all t, rfl⟩)
    have : h.cost n losses + PASS_MAX_B n + t.cost ≤
        HEAD_MAX n EXIT_LOSSES_MAX + PASS_MAX_B n + TAIL_MAX := by omega
    exact Nat.le_trans this (Nat.le_max_right _ _)

/-- The figure at four CPUs with the drain in batches of sixteen, in
model steps; intr_off_max.lean's `intr_off_max_4` is 260 915. -/
theorem intr_off_max_b_4 : INTR_OFF_MAX_B 4 = 6924 := by decide +kernel

/-- Its terms at four CPUs: the pass, which was 259 745 and is now
the largest; the head; the tail. -/
theorem pass_max_b_4 : PASS_MAX_B 4 = 5754 := by decide +kernel
theorem head_max_4 : HEAD_MAX 4 EXIT_LOSSES_MAX = 1039 := by decide +kernel
theorem tail_max_is : TAIL_MAX = 131 := by decide +kernel

/-- info: 'Arch.IntrOff.pass_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pass_b

/-- info: 'Arch.IntrOff.chain_bounded_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms chain_bounded_b

end Arch.IntrOff
