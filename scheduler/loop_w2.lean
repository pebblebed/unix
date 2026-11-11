-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 10
to 19 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_10_20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 10 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 20) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 10 .. 20 with hp
  · omega
  · loop_local hp   -- pc 10
  · by_cases hc : (s.cpu k).l "self" = (s.cpu k).l "idl"   -- pc 11
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 12
  · loop_local hp   -- pc 13
  · loop_local hp   -- pc 14
  · loop_local hp   -- pc 15
  · loop_local hp   -- pc 16
  · loop_local hp   -- pc 17
  · loop_local hp   -- pc 18
  · loop_local hp   -- pc 19
  · omega

end Scheduler.Loop
