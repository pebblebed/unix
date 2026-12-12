-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import scheduler.runqueue3_bound
import scheduler.runqueue3_tso
import scheduler.runqueue3_zero
import scheduler.runqueue3_mark
import scheduler.whole4_limit

/-! The printer's entry point for scheduler/runqueue3.c, kept apart
from the module so that it can be imported. It imports the bound, the
x86-TSO module (and through it the level's layer), the zero and the
mark modules, and through them the invariant's proof, so that
runqueue3.c is never emitted without its proofs. It imports
scheduler/whole4_limit.lean too: the pick's limit is called by the
scheduler's program, not by this module's test, and what it
computes there is that module's theorem (`limit_is`).

The pop, the pick and the pick's limit are printed here since the
pick is limited by level (Linear PEB-726): `runqueue_take(q, lw)`
and `sched_pick(q, lw)` scan the levels 0 to `lw`, and
`sched_pick_limit(cur, idl, st)` is the limit a pass computes. Until
then the pop and the pick were the second family's text, word for
word, and scheduler/runqueue.c had them; that file printed nothing
else and is gone, by the rule that made it shrink (Linear PEB-1099,
S7: a function nothing calls is not printed). The second family's
model and its proofs stand (scheduler/runqueue2*.lean; the loop
before, scheduler/whole3.lean, has its requeue beside it). -/

namespace Scheduler.RunQueue3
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
    else if g = "qback" then s!"{i}->qback"
    else if g = "prio" then s!"{i}->prio"
    else if g = "need_resched" then s!"ccb[{i}].need_resched"
    else if g = "qhead" then s!"RQ_HEAD({i})"
    else if g = "qtail" then s!"RQ_TAIL({i})" else s!"{g}[{i}]"
  prim    := fun p =>
    if p = "lend_back_panic" then "lend_back_panic(t, nb + 1)"
    else if p = "sched_mark_runner" then "sched_mark_runner(t)"
    else s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if x = "t" ∨ x = "hh" ∨ x = "tl" ∨ x = "nx" ∨ x = "pv" ∨ x = "cur" ∨ x = "idl" then
      "struct thread *"
    else "uint64_t"
  wordType  := fun x =>
    if x = "qnext" ∨ x = "qprev" ∨ x = "qhead" ∨ x = "qtail" then "struct thread *"
    else "uint64_t"
  indexType := fun x =>
    if x = "state" ∨ x = "qnext" ∨ x = "qprev" ∨ x = "qof" ∨ x = "qlv" ∨ x = "prio" ∨
       x = "qback" then
      "struct thread *"
    else "uint64_t"

def takeFn : Fn :=
  { name := "runqueue_take", params := "uint64_t q, uint64_t lw", paramNames := ["q", "lw"],
    body := take, retType := "struct thread *", retVal := some (.var "t"), ghost := ["lvl"] }
def pickFn : Fn :=
  { name := "sched_pick", params := "uint64_t q, uint64_t lw", paramNames := ["q", "lw"],
    body := pick, retType := "struct thread *", retVal := some (.var "t"), extraLocals := ["t"] }
def limitFn : Fn :=
  { name := "sched_pick_limit", params := "struct thread *cur, struct thread *idl, uint64_t st",
    paramNames := ["cur", "idl", "st"], body := limit, retType := "uint64_t",
    retVal := some (.var "lw") }
def linkFn : Fn :=
  { name := "runqueue_link", params := "uint64_t q, struct thread *t, uint64_t p",
    paramNames := ["q", "t", "p"], body := insert }
def unlinkFn : Fn :=
  { name := "runqueue_unlink", params := "uint64_t q, struct thread *t",
    paramNames := ["q", "t"], body := remove }
def enqueueFn : Fn :=
  { name := "sched_enqueue_lent", params := "uint64_t q, struct thread *t",
    paramNames := ["q", "t"], body := enqueue, extraLocals := ["p"] }
def requeueFn : Fn :=
  { name := "sched_requeue_lent", params := "struct thread *t",
    paramNames := ["t"], body := requeue, extraLocals := ["p"],
    retType := "uint64_t", retVal := some (.var "rq") }
def relevelFn : Fn :=
  { name := "sched_relevel", params := "struct thread *t, uint64_t self",
    paramNames := ["t", "self"], body := relevel, extraLocals := ["rq"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/runqueue3.lean by `lake build runqueue3_gen`.
 * Do not edit. The run queue's entry and requeue that read a thread's
 * level under the queue's lock (PLAN.md, G8o). The Lean file holds
 * the model; beside it are the proofs that a thread is on at most
 * one list, that RUNNABLE means on a list, popped or being moved,
 * that a requeue which returns 1 leaves its thread on the list of
 * the level its scan returned and one that returns 0 wrote nothing,
 * that a thread whose qof names a queue stands at the level its base
 * and its lending counts say whenever no CPU is inside a requeue or
 * an enqueue of it, that every lock section is bounded, and the same
 * under x86-TSO (runqueue3_thm.lean, runqueue3_lent_step.lean,
 * runqueue3_zero.lean, runqueue3_bound.lean, runqueue3_tso.lean,
 * runqueue3_mark.lean). The pop and the pick are here too, limited
 * by level (Linear PEB-726): runqueue_take(q, lw) and sched_pick(q,
 * lw) scan the levels 0 to lw, and sched_pick_limit is the limit a
 * pass of schedule computes: the last level for an idle or a
 * blocking thread, else the running thread's level (its base, or a
 * better level lent to it), read with no lock. What the limit is in
 * the scheduler's program, and what the pick then takes, is
 * scheduler/whole4_limit.lean's and root_live4.lean's. The printer
 * that produced this text is runqueue3_gen.lean. The lock calls are
 * concurrency/corelock.c and the scan concurrency/lend.c's
 * lend_epri, inlined in the proofs; see `call` in model/Lang.lean.
 */
#include <stdint.h>
#include \"scheduler/sched.h\"
#include \"scheduler/runqueue.h\"
#include \"scheduler/runqueue_prims.h\"
#include \"scheduler/lender_prims.h\"
#include \"concurrency/lend.h\"
"

end Scheduler.RunQueue3

def main : IO Unit :=
  IO.print (Model.emit Scheduler.RunQueue3.ctx Scheduler.RunQueue3.header
    [Scheduler.RunQueue3.takeFn, Scheduler.RunQueue3.pickFn, Scheduler.RunQueue3.limitFn,
     Scheduler.RunQueue3.linkFn, Scheduler.RunQueue3.unlinkFn, Scheduler.RunQueue3.enqueueFn,
     Scheduler.RunQueue3.requeueFn, Scheduler.RunQueue3.relevelFn])
