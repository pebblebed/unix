-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import scheduler.loop_step

/-! The printer's entry point for scheduler/loop.c, kept apart from the
module so that `scheduler.loop` can be imported (it imports
`threads.thread`, which has a printer of its own in thread_gen.lean).
The printer's context, functions and header live here with `main`,
not in the proof module, so an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

/-! ## Emitting C

`schedule` and `sched_finish` are printed; `initCpu` and the test
body are the harness. The three abstract bodies print as the calls
their text names (module docstring), the ghost statements print
nothing, and `inq` has no C. The printer's entry point is
scheduler/loop_gen.lean. -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "current" then s!"{i}->current"
    else if g = "pcount" then s!"{i}->preempt_count"
    else if g = "prev" then s!"{i}->prev"
    else if g = "prevst" then s!"{i}->prev_state"
    else if g = "next" then s!"{i}->next"
    else if g = "idle" then s!"{i}->idle"
    else if g = "need_resched" then s!"{i}->need_resched"
    else if g = "slice" then s!"{i}->slice"
    else if g = "blk" then s!"{i}->block_lock"
    else s!"{g}[{i}]"   -- inq is never printed: it lives in call bodies
  prim    := fun p => if p = "sq_serve" then "corelock_serve(SQ_LOCK(lk))" else s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "cur" ∨ x = "idl" ∨ x = "next" ∨ x = "p" ∨ x = "n" then "struct thread *"
                        else if x = "me" then "struct ccb *" else "uint64_t"
  wordType  := fun x => if x = "current" ∨ x = "prev" ∨ x = "next" ∨ x = "idle" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "state" ∨ x = "inq" then "struct thread *"
                        else if x = "current" ∨ x = "pcount" ∨ x = "prev" ∨ x = "prevst" ∨ x = "next" ∨
                                x = "idle" ∨ x = "need_resched" ∨ x = "slice" ∨ x = "blk" then "struct ccb *"
                        else "uint64_t"
def scheduleFn : Fn :=
  { name := "schedule", params := "uint64_t st", paramNames := ["st"], body := schedule ENTRY,
    extraLocals := ["nc"] }
def finishFn : Fn := { name := "sched_finish", params := "void", body := finish }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/loop.lean by `lake build loop_gen`.
 * Do not edit. The Lean file holds the scheduler loop with contexts
 * and switches in the model, the proofs that publication is late (a
 * saved continuation is never RUNNING-less), that a RUNNING thread has
 * one owner, that current names a RUNNING thread, that the preemption
 * count is 1 at the switch and that idle is honest, and the printer
 * that produced this text. sched_pick, sched_enqueue_home and
 * wakelist_drain are the proved modules this loop composes; their
 * bodies are abstracted in the proofs (see the Lean file).
 */
#include <stdint.h>
#include \"scheduler/sched.h\"
#include \"scheduler/loop_prims.h\"
"


end Scheduler.Loop

def main : IO Unit :=
  IO.print (Model.emit Scheduler.Loop.ctx Scheduler.Loop.header
    [Scheduler.Loop.scheduleFn, Scheduler.Loop.finishFn])
