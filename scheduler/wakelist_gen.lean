-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import scheduler.wakelist

/-! The printer's entry point for scheduler/wakelist.c, kept apart from the
module so that it can be imported.
The printer's context, functions and header live here with `main`,
not in the proof module, so an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Scheduler.WakeList
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "next" then s!"{i}->wake_next"
    else if g = "head" then s!"{i}->wake_head" else s!"{g}[{i}]"
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "t" ∨ x = "prev" ∨ x = "cur" ∨ x = "nxt" then "struct thread *"
                        else if x = "d" then "struct ccb *" else "uint64_t"
  wordType  := fun x => if x = "next" ∨ x = "head" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "state" ∨ x = "next" then "struct thread *"
                        else if x = "head" then "struct ccb *" else "uint64_t"

def pushFn : Fn :=
  { name := "wakelist_push", params := "struct thread *t, struct ccb *d", paramNames := ["t", "d"], body := push }
def drainFn : Fn :=
  { name := "wakelist_drain", params := "void", body := drain }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/wakelist.lean by `lake build wakelist_gen`.
 * Do not edit. The Lean file holds the model, the proofs that a thread
 * is on at most one list and every push is drained exactly once, and
 * the printer that produced this text.
 */
#include <stdint.h>
#include \"scheduler/wakelist.h\"
#include \"scheduler/wakelist_prims.h\"
"


end Scheduler.WakeList

def main : IO Unit :=
  IO.print (Model.emit Scheduler.WakeList.ctx Scheduler.WakeList.header
    [Scheduler.WakeList.pushFn, Scheduler.WakeList.drainFn])
