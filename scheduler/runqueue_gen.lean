-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import scheduler.runqueue2_bound
import scheduler.runqueue2_tso

/-! The printer's entry point for scheduler/runqueue.c, kept apart from the
module so that it can be imported. It imports the bound and the
x86-TSO module, and through them the invariant's proof, so that
runqueue.c is never emitted without its proofs.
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

def insertFn : Fn :=
  { name := "runqueue_insert", params := "uint64_t q, struct thread *t, uint64_t p",
    paramNames := ["q", "t", "p"], body := insert }
def takeFn : Fn :=
  { name := "runqueue_take", params := "uint64_t q", paramNames := ["q"], body := take,
    retType := "struct thread *", retVal := some (.var "t"), ghost := ["lvl"] }
def removeFn : Fn :=
  { name := "runqueue_remove", params := "uint64_t q, struct thread *t",
    paramNames := ["q", "t"], body := remove }
def enqueueFn : Fn :=
  { name := "sched_enqueue", params := "uint64_t q, struct thread *t, uint64_t p",
    paramNames := ["q", "t", "p"], body := enqueue }
def pickFn : Fn :=
  { name := "sched_pick", params := "uint64_t q", paramNames := ["q"], body := pick,
    retType := "struct thread *", retVal := some (.var "t"), extraLocals := ["t"] }
def requeueFn : Fn :=
  { name := "sched_requeue", params := "struct thread *t, uint64_t p",
    paramNames := ["t", "p"], body := requeue,
    retType := "uint64_t", retVal := some (.var "rq") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/runqueue2.lean by `lake build runqueue_gen`.
 * Do not edit. The Lean file holds the model; beside it are the
 * proofs that a thread is on at most one list, that RUNNABLE means on
 * a list, popped or being moved, that the pop takes the oldest thread
 * at the highest non-empty priority, that a requeue which returns 1
 * leaves its thread on the list of the level asked, that every lock
 * section is bounded, and the same under x86-TSO
 * (runqueue2_thm.lean, runqueue2_bound.lean, runqueue2_tso.lean).
 * The printer that produced this text is runqueue_gen.lean. The lock
 * calls are concurrency/corelock.c inlined in the proofs; see `call`
 * in model/Lang.lean.
 */
#include <stdint.h>
#include \"scheduler/runqueue.h\"
#include \"scheduler/runqueue_prims.h\"
"

end Scheduler.RunQueue2

def main : IO Unit :=
  IO.print (Model.emit Scheduler.RunQueue2.ctx Scheduler.RunQueue2.header
    [Scheduler.RunQueue2.insertFn, Scheduler.RunQueue2.takeFn, Scheduler.RunQueue2.removeFn,
     Scheduler.RunQueue2.enqueueFn, Scheduler.RunQueue2.pickFn, Scheduler.RunQueue2.requeueFn])
