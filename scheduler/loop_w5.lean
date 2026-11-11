-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 40
to 49 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_40_50 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 40 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 50) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 40 .. 50 with hp
  · omega
  · loop_local hp   -- pc 40
  · loop_local hp   -- pc 41
  · loop_local hp   -- pc 42
  · loop_local hp   -- pc 43
  · by_cases hc : (s.cpu k).l "rnd" < (s.cpu k).l "lim"   -- pc 44
    · loop_branch hp hc
    · loop_branch hp hc
  · by_cases hc : (s.cpu k).l "next" = 0   -- pc 45
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 46
  · loop_local hp   -- pc 47
  · loop_local hp   -- pc 48
  · loop_local hp   -- pc 49
  · omega

end Scheduler.Loop
