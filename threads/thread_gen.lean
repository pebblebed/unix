-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import threads.thread

/-! The printer's entry point, kept apart from the module so that
scheduler/loop.lean can import `threads.thread` and have a printer of
its own without colliding on `main`.
The printer's context, functions and header live here with `main`,
not in the proof module, so an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Threads
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "current" then s!"{i}->current" else s!"{g}[{i}]"
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  wordType  := fun x => if x = "current" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "state" then "struct thread *"
                        else if x = "current" then "struct ccb *" else "uint64_t"

def claimFn : Fn :=
  { name := "thread_claim", params := "struct thread *t", paramNames := ["t"], body := claim,
    retType := "bool", returns := some (.eq (.var "old") (.lit RUNNABLE)) }
def enterFn : Fn :=
  { name := "thread_set_current", params := "struct thread *t", paramNames := ["t"], body := enter }
def leaveFn : Fn :=
  { name := "thread_switched_out", params := "struct thread *t, uint64_t st",
    paramNames := ["t", "st"], body := leave }
def wakeFn : Fn :=
  { name := "thread_wake", params := "struct thread *t", paramNames := ["t"], body := wake,
    retType := "bool", returns := some (.eq (.var "old") (.lit BLOCKED)) }
def drainedFn : Fn :=
  { name := "thread_drained", params := "struct thread *t", paramNames := ["t"], body := drained }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from threads/thread.lean by `lake build thread_gen`.
 * Do not edit. The Lean file holds the state machine, the conservation
 * proofs, and the printer that produced this text.
 */
#include <stdbool.h>
#include <stdint.h>
#include \"threads/thread.h\"
#include \"threads/thread_prims.h\"
"


end Threads

def main : IO Unit :=
  IO.print (Model.emit Threads.ctx Threads.header
    [Threads.claimFn, Threads.enterFn, Threads.leaveFn, Threads.wakeFn, Threads.drainedFn])
