-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import proc.sigtake_step

/-! The printer's entry point for proc/sigtake.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the step
module, so the C is never emitted from a failed proof. -/

namespace Proc.Sigtake
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p

/-- The thread, its group, and where the signal, its sender and its
action go. The cells' reads are assigned by their calls' texts. The
result is what became of the signal: SIG_TAKE_NONE when there is
none. -/
def takeFn : Fn :=
  { name := "sig_take", params := "struct thread *t, struct proc *p, struct sig_taken *out",
    paramNames := ["t", "p", "out"], body := takeS, retType := "uint64_t",
    retVal := some (.var "act"), extraLocals := ["pd", "bl", "h", "rh"] }

def actionFn : Fn :=
  { name := "sig_action_swap",
    params := "struct proc *p, uint64_t sig, uint64_t has_act, const struct sigact *act, struct sigact *old",
    paramNames := ["p", "sig", "has_act", "act", "old"], body := actionS, retType := "uint64_t",
    retVal := some (.var "r") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/sigtake.lean by `lake build sigtake_gen`. Do
 * not edit. The Lean files hold the taking of a pending signal and
 * rt_sigaction's change as a program (sigtake.lean), the proofs that
 * the signal taken is pending and not blocked, the lowest such, the
 * thread's own before the group's, that none is passed over, that a
 * handler is never entered for SIGKILL or SIGSTOP nor an action
 * stored for them, and that every cell touched is a signal's
 * (sigtake_step.lean), and the printer that produced this text. Both
 * functions are called with proc_lock held: the proofs take the lock
 * around each, and that the callers in proc/signal.c and proc/sys.c
 * do is trusted. The cells are proc/sigtake_prims.h's.
 */
#include <stdint.h>
#include \"proc/sigtake_prims.h\"
"

end Proc.Sigtake

def main : IO Unit :=
  IO.print (Model.emit Proc.Sigtake.ctx Proc.Sigtake.header
    [Proc.Sigtake.takeFn, Proc.Sigtake.actionFn])
