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
    retVal := some (.var "act"), extraLocals := ["pd", "bl", "h", "rh", "ini"] }

def actionFn : Fn :=
  { name := "sig_action_swap",
    params := "struct proc *p, uint64_t sig, uint64_t has_act, const struct sigact *act, struct sigact *old",
    paramNames := ["p", "sig", "has_act", "act", "old"], body := actionS, retType := "uint64_t",
    retVal := some (.var "r") }

/-- The sends: the group's (post_signal, notify_parent) and one
thread's (kill_thread). The cell's read is assigned by its call's
text. -/
def postGroupFn : Fn :=
  { name := "sig_post_group", params := "struct proc *p, uint64_t sig, struct sigsender from",
    paramNames := ["p", "sig", "from"], body := postGroupS, extraLocals := ["pd"] }

def postThreadFn : Fn :=
  { name := "sig_post_thread", params := "struct thread *t, uint64_t sig, uint32_t pid",
    paramNames := ["t", "sig", "pid"], body := postThreadS, extraLocals := ["pd"] }

/-- A fault's signal (proc_fault_signal): the action copied to `out`;
the result is 1 when the handler is to be entered, 0 when the caller
ends the group. The handler's and the mask's reads are assigned by
their calls' texts. -/
def faultFn : Fn :=
  { name := "sig_fault_action", params := "struct thread *t, struct proc *p, uint64_t sig, struct sigact *out",
    paramNames := ["t", "p", "sig", "out"], body := faultS, retType := "uint64_t",
    retVal := some (.var "hdl"), extraLocals := ["h", "bl", "rh"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/sigtake.lean by `lake build sigtake_gen`. Do
 * not edit. The Lean files hold the taking of a pending signal,
 * rt_sigaction's change, the sends and a fault's action as a program
 * (sigtake.lean),
 * the proofs that the signal taken is pending and not blocked, the
 * lowest such, the thread's own before the group's, that none is
 * passed over, that a handler is never entered for SIGKILL or SIGSTOP
 * nor an action stored for them, that a send writes the sender's
 * slot only while the signal is not pending, that a fault's signal is
 * handled only for a handler's address and an unblocked signal, never
 * SIGKILL or SIGSTOP, that the first process is given no signal's
 * default action but SIGKILL's and SIGSTOP's, and that every cell
 * touched is a signal's (sigtake_step.lean), and the printer that
 * produced this text. Every function is called with proc_lock held:
 * the proofs take the lock around each, and that the callers in
 * proc/signal.c, proc/sys.c and proc/proc.c do is trusted. The cells
 * are proc/sigtake_prims.h's.
 */
#include <stdint.h>
#include \"proc/sigtake_prims.h\"
"

end Proc.Sigtake

def main : IO Unit :=
  IO.print (Model.emit Proc.Sigtake.ctx Proc.Sigtake.header
    [Proc.Sigtake.takeFn, Proc.Sigtake.actionFn, Proc.Sigtake.postGroupFn,
     Proc.Sigtake.postThreadFn, Proc.Sigtake.faultFn])
