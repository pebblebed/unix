-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 30
to 39 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_30_40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 30 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 40) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 30 .. 40 with hp
  · omega
  · exact Inv.createInq k v h hp   -- pc 30
  · exact Inv.createRunnable k v h hp   -- pc 31
  · loop_local hp   -- pc 32
  · loop_local hp   -- pc 33
  · loop_local hp   -- pc 34
  · loop_local hp   -- pc 35
  · loop_local hp   -- pc 36
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- pc 37
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 38
  · loop_local hp   -- pc 39
  · omega

end Scheduler.Loop
