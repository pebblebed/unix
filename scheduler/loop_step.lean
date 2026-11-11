-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_w1
import scheduler.loop_w2
import scheduler.loop_w3
import scheduler.loop_w4
import scheduler.loop_w5
import scheduler.loop_w6
import scheduler.loop_w7
import scheduler.loop_w8
import scheduler.loop_w9
import scheduler.loop_w10
import scheduler.loop_w11
import scheduler.loop_w12

/-!
# scheduler/loop_step.lean

The step theorem over scheduler/loop.lean's invariant, `inv_step`, and
the theorems read off it (`context_running`, `owner_unique`,
`current_running`, `preempt_one_at_switch`, `idle_honest`). The 119
instructions are proved in twelve windows of pcs, a module each
(scheduler/loop_w1.lean to loop_w12.lean, by the tactics of
scheduler/loop_tac.lean), so an edit to one case re-elaborates its
window alone and Lake builds the windows side by side; this module
joins them (HACKING.md, "Build times"). scheduler/loop_gen.lean
imports this module, so loop.c is never emitted from a model whose
proof fails.
-/

set_option warningAsError true

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {s : Sys n}

/-! ## The step theorem -/

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h119 : 119 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  by_cases h10 : (s.cpu k).pc < 10
  · exact inv_step_0_10 s k v h (by omega) h10
  by_cases h20 : (s.cpu k).pc < 20
  · exact inv_step_10_20 s k v h (by omega) h20
  by_cases h30 : (s.cpu k).pc < 30
  · exact inv_step_20_30 s k v h (by omega) h30
  by_cases h40 : (s.cpu k).pc < 40
  · exact inv_step_30_40 s k v h (by omega) h40
  by_cases h50 : (s.cpu k).pc < 50
  · exact inv_step_40_50 s k v h (by omega) h50
  by_cases h60 : (s.cpu k).pc < 60
  · exact inv_step_50_60 s k v h (by omega) h60
  by_cases h70 : (s.cpu k).pc < 70
  · exact inv_step_60_70 s k v h (by omega) h70
  by_cases h80 : (s.cpu k).pc < 80
  · exact inv_step_70_80 s k v h (by omega) h80
  by_cases h90 : (s.cpu k).pc < 90
  · exact inv_step_80_90 s k v h (by omega) h90
  by_cases h100 : (s.cpu k).pc < 100
  · exact inv_step_90_100 s k v h (by omega) h100
  by_cases h110 : (s.cpu k).pc < 110
  · exact inv_step_100_110 s k v h (by omega) h110
  exact inv_step_110_119 s k v h (by omega) (by omega)

/-! ## The theorems -/

theorem inv_reach {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init hn) (fun s k v hs => inv_step s k v hs) h

/-- A thread whose context is on a CPU (past init) is RUNNING. -/
theorem context_running {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : 4 ≤ (s.cpu c).pc) : s.g "state" (run (s.cpu c)) = RUNNING :=
  (inv_reach hn h).context_running c hpc

/-- A worker has at most one owner: the CPU running its context, the
CPU that claimed it and has not yet switched to it, or the CPU that
switched away from it and has not yet published that. -/
theorem owner_unique {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c c' : Fin n)
    (τ : Nat) (hw : isWorker τ) (h1 : owns s.g (s.cpu c) τ) (h2 : owns s.g (s.cpu c') τ) : c = c' :=
  (inv_reach hn h).owner_unique c c' τ hw h1 h2

/-- A CPU whose `current` names a thread has that thread RUNNING. -/
theorem current_running {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hne : s.g "current" c.val ≠ 0) : s.g "state" (s.g "current" c.val) = RUNNING :=
  (inv_reach hn h).current_running c hne

/-- Preemption is off (count exactly 1) at the switch. -/
theorem preempt_one_at_switch {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 90) : s.g "pcount" c.val = 1 :=
  (inv_reach hn h).preempt_one_at_switch c hpc

/-- A CPU's idle thread is RUNNING and on no queue. -/
theorem idle_honest {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : 6 ≤ (s.cpu c).pc) : s.g "state" (c.val + 1) = RUNNING ∧ s.g "inq" (c.val + 1) = 0 :=
  (inv_reach hn h).idle_honest c hpc

/-- info: 'Scheduler.Loop.context_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_running

/-- info: 'Scheduler.Loop.owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_unique

/-- info: 'Scheduler.Loop.current_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms current_running

/-- info: 'Scheduler.Loop.preempt_one_at_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preempt_one_at_switch

/-- info: 'Scheduler.Loop.idle_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idle_honest


end Scheduler.Loop
