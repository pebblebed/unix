-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 50
to 59 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_50_60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 50 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 60) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 50 .. 60 with hp
  · omega
  · loop_local hp   -- pc 50
  · by_cases hc : (s.cpu k).l "mem" = (s.cpu k).l "pq" + 1   -- pc 51
    · loop_branch hp hc
    · loop_branch hp hc
  · exact Inv.claimCas k v h hp   -- pc 52
  · by_cases hc : (s.cpu k).l "old" = RUNNABLE   -- pc 53
    · loop_branch hp hc
    · loop_branch hp hc
  · exact Inv.claimInq k v h hp   -- pc 54
  · loop_local hp   -- pc 55
  · loop_local hp   -- pc 56
  · loop_local hp   -- pc 57
  · loop_local hp   -- pc 58
  · loop_local hp   -- pc 59
  · omega

end Scheduler.Loop
