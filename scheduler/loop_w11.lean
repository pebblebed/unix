-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 100
to 109 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_100_110 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 100 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 110) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 100 .. 110 with hp
  · omega
  · by_cases hc : (s.cpu k).l "p" = (s.cpu k).l "idl"   -- pc 100
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 101
  · loop_local hp   -- pc 102
  · by_cases hc : (s.cpu k).l "pst" = YIELD   -- pc 103
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 104
  · exact Inv.yieldInq k v h hp   -- pc 105
  · exact Inv.yieldRunnable k v h hp   -- pc 106
  · loop_local hp   -- pc 107
  · loop_local hp   -- pc 108
  · exact Inv.blockPublish k v h hp   -- pc 109
  · omega

end Scheduler.Loop
