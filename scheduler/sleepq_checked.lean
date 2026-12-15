-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq

set_option warningAsError true
namespace Scheduler.Sleepq
open Model

/- In the emitted program the check is between the last acquire
   and the first list operation. Failure skips the entire critical
   body. Success executes the very same wake and movement program
   as requeue, relocated by the two guard instructions. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem conditional_code :
    conditionalProg.take 24 = (compile requeue 0).take 24 ∧
    (conditionalProg.drop 24).take 2 =
      [.choose "done" (.lit (2^64)), .br (.eq (v "done") (.lit 0)) 160] ∧
    (conditionalProg.drop 26).take 133 = compile (requeueBody movement) 26 ∧
    conditionalProg[159]? = some (.jmp 160) ∧
    conditionalProg.drop 160 = compile (seqs [
      .ite (.ne (v "hi") (v "lo")) (lockRel "hi") .skip, lockRel "lo"]) 160 := by
  decide +kernel

theorem failure_skips (c : Cpu) (h : c.l "done" ≠ 0) :
    Cond.eval c (.eq (v "done") (.lit 0)) = false := by
  simp [Cond.eval, Expr.eval, v, h]

/-- A single four-byte site for WAIT and CMP_REQUEUE. In the queue
    model either a failed copy or a lost edit race is a fault. -/
def sample : Stmt := seqs [
  .fence,
  .call "left = uaccess_copy_in(value, (const void *)addr, sizeof *value)"
    (.choose "left" (.lit 5)),
  .fence,
  .call "changed = sleepq_stale(check)" (.choose "changed" (.lit 2)),
  .ite (.ne (v "changed") (.lit 0)) (.assign "left" (.lit 1)) .skip]

def sampleProg : List Instr := compile sample 0

theorem sample_code :
    sampleProg = [.fence, .choose "left" (.lit 5), .fence, .choose "changed" (.lit 2),
      .br (.ne (v "changed") (.lit 0)) 7, .assign "left" (.lit 1), .jmp 7] := by decide

theorem retry_safe (left changed : Nat) :
    (if changed ≠ 0 then 1 else left) = 0 ↔ left = 0 ∧ changed = 0 := by grind

end Scheduler.Sleepq
