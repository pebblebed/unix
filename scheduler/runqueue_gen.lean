-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import scheduler.runqueue2_bound
import scheduler.runqueue2_tso

/-! The printer's entry point for scheduler/runqueue.c, kept apart from the
module so that it can be imported. It imports the bound and the
x86-TSO module, and through them the invariant's proof, so that
runqueue.c is never emitted without its proofs. It prints two of
runqueue2.lean's six functions, the pop and the pick
(`runqueue_take`, `sched_pick`); the insert, the remove, the enqueue
and the requeue had no caller in the kernel (its enqueue and requeue
are runqueue3.c's since G8p and the lending switch) and are not
printed (Linear PEB-1099, S7). They stay in the model, and whole3_q's
family is of the model's requeue.
The printer's context, functions and header live here with `main`,
not in the proof module, so an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Scheduler.RunQueue2
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "qnext" then s!"{i}->qnext"
    else if g = "qprev" then s!"{i}->qprev"
    else if g = "qof" then s!"{i}->qof"
    else if g = "qlv" then s!"{i}->qlv"
    else if g = "qhead" then s!"RQ_HEAD({i})"
    else if g = "qtail" then s!"RQ_TAIL({i})" else s!"{g}[{i}]"
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if x = "t" ∨ x = "hh" ∨ x = "tl" ∨ x = "nx" ∨ x = "pv" then "struct thread *" else "uint64_t"
  wordType  := fun x =>
    if x = "qnext" ∨ x = "qprev" ∨ x = "qhead" ∨ x = "qtail" then "struct thread *"
    else "uint64_t"
  indexType := fun x =>
    if x = "state" ∨ x = "qnext" ∨ x = "qprev" ∨ x = "qof" ∨ x = "qlv" then "struct thread *"
    else "uint64_t"

def takeFn : Fn :=
  { name := "runqueue_take", params := "uint64_t q", paramNames := ["q"], body := take,
    retType := "struct thread *", retVal := some (.var "t"), ghost := ["lvl"] }
def pickFn : Fn :=
  { name := "sched_pick", params := "uint64_t q", paramNames := ["q"], body := pick,
    retType := "struct thread *", retVal := some (.var "t"), extraLocals := ["t"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/runqueue2.lean by `lake build runqueue_gen`.
 * Do not edit. Printed: the pop and the pick, runqueue_take and
 * sched_pick. The model's insert, remove, enqueue and requeue are
 * not printed: nothing called them, the kernel's being runqueue3.c's
 * (sched_enqueue_lent, sched_requeue_lent). The Lean file holds the
 * model; beside it are the proofs, of the model with all six, that a
 * thread is on at most one list, that RUNNABLE means on a list,
 * popped or being moved, that the pop takes the oldest thread at the
 * highest non-empty priority, that every lock section is bounded,
 * and the same under x86-TSO (runqueue2_thm.lean,
 * runqueue2_bound.lean, runqueue2_tso.lean). The printer that
 * produced this text is runqueue_gen.lean. The lock calls are
 * concurrency/corelock.c inlined in the proofs; see `call` in
 * model/Lang.lean.
 */
#include <stdint.h>
#include \"scheduler/runqueue.h\"
#include \"scheduler/runqueue_prims.h\"
"

end Scheduler.RunQueue2

def main : IO Unit :=
  IO.print (Model.emit Scheduler.RunQueue2.ctx Scheduler.RunQueue2.header
    [Scheduler.RunQueue2.takeFn, Scheduler.RunQueue2.pickFn])
