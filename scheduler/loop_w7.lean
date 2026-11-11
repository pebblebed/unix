-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 60
to 69 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_60_70 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 60 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 70) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 70 with hp
  · omega
  · by_cases hc : (s.cpu k).l "rnd" = 1   -- pc 60
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 61
  · loop_local hp   -- pc 62
  · loop_local hp   -- pc 63
  · loop_local hp   -- pc 64
  · loop_local hp   -- pc 65
  · by_cases hc : (s.cpu k).l "next" = 0   -- pc 66
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 67
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- pc 68
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 69
  · omega

end Scheduler.Loop
