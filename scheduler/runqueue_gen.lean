-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import scheduler.runqueue

/-! The printer's entry point for scheduler/runqueue.c, kept apart from the
module so that it can be imported.
The printer's context, functions and header live here with `main`,
not in the proof module, so an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Scheduler.RunQueue
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "qnext" then s!"{i}->qnext"
    else if g = "qhead" then s!"RQ_HEAD({i})"
    else if g = "qtail" then s!"RQ_TAIL({i})" else s!"{g}[{i}]"
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "t" ∨ x = "hh" ∨ x = "tl" ∨ x = "nx" then "struct thread *" else "uint64_t"
  wordType  := fun x => if x = "qnext" ∨ x = "qhead" ∨ x = "qtail" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "state" ∨ x = "qnext" then "struct thread *" else "uint64_t"

def insertFn : Fn :=
  { name := "runqueue_insert", params := "uint64_t q, struct thread *t, uint64_t p",
    paramNames := ["q", "t", "p"], body := insert }
def takeFn : Fn :=
  { name := "runqueue_take", params := "uint64_t q", paramNames := ["q"], body := take,
    retType := "struct thread *", retVal := some (.var "t"), ghost := ["lvl"] }
def enqueueFn : Fn :=
  { name := "sched_enqueue", params := "uint64_t q, struct thread *t, uint64_t p",
    paramNames := ["q", "t", "p"], body := enqueue }
def pickFn : Fn :=
  { name := "sched_pick", params := "uint64_t q", paramNames := ["q"], body := pick,
    retType := "struct thread *", retVal := some (.var "t"), extraLocals := ["t"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/runqueue.lean by `lake build runqueue_gen`.
 * Do not edit. The Lean file holds the model, the proofs that a thread
 * is on at most one FIFO, that RUNNABLE means on a FIFO, that the pop
 * takes the oldest thread at the highest non-empty priority, and that
 * every lock section is bounded, and the printer that produced this
 * text. The lock calls are concurrency/corelock.c inlined in the
 * proofs; see `call` in model/Lang.lean.
 */
#include <stdint.h>
#include \"scheduler/runqueue.h\"
#include \"scheduler/runqueue_prims.h\"
"


end Scheduler.RunQueue

def main : IO Unit :=
  IO.print (Model.emit Scheduler.RunQueue.ctx Scheduler.RunQueue.header
    [Scheduler.RunQueue.insertFn, Scheduler.RunQueue.takeFn,
     Scheduler.RunQueue.enqueueFn, Scheduler.RunQueue.pickFn])
