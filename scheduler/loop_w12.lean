-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 110
to 118 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_110_119 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 110 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 119) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 110 .. 119 with hp
  · omega
  · loop_local hp   -- pc 110
  · loop_local hp   -- pc 111
  · by_cases hc : (s.cpu k).l "lk" = 0   -- pc 112
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 113
  · loop_local hp   -- pc 114
  · loop_local hp   -- pc 115
  · loop_local hp   -- pc 116
  · loop_local hp   -- pc 117
  · loop_local hp   -- pc 118
  · omega

end Scheduler.Loop
