-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import scheduler.wakebatch

/-! The printer's entry point for the wake list's C with the drain in
batches (scheduler/wakebatch.lean; PLAN.md, X12b), kept apart from
the module so that it can be imported. It prints what
scheduler/wakelist.c becomes when the third family has its twins and
the kernel's drain is switched; until then scheduler/wakelist.c is
scheduler/wakelist_gen.lean's and no checked-in file is this
printer's (its text is tried on a boot: PLAN.md, X12b, "measured").

The remainder's word. The model's `head[cpu + MAX_CPUS]` is the
field `wake_rest` of this CPU's block (`indexedE`): the proofs see a
second word of the heads' array, the C a second field, and layout is
scheduler/ccb.h's business. -/

namespace Scheduler.WakeBatch
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "next" then s!"{i}->wake_next"
    else if g = "head" then s!"{i}->wake_head" else s!"{g}[{i}]"
  indexedE := fun g i =>
    match g, i with
    | "head", .add .cpu (.sym "MAX_CPUS" _) => some "this_ccb()->wake_rest"
    | _, _ => none
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "t" ∨ x = "prev" ∨ x = "cur" ∨ x = "nxt" ∨ x = "rst"
                        then "struct thread *"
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
 * Generated from scheduler/wakebatch.lean by `lake build wakebatch_gen`.
 * Do not edit. The Lean file holds the model, the proofs that a thread
 * is on at most one list, remainder or drainer's chain, that a drain
 * makes at most DRAIN_BATCH threads runnable and leaves the rest where
 * the next pass finds them, and the printer that produced this text.
 */
#include <stdint.h>
#include \"scheduler/wakelist.h\"
#include \"scheduler/wakelist_prims.h\"
"

end Scheduler.WakeBatch

def main : IO Unit :=
  IO.print (Model.emit Scheduler.WakeBatch.ctx Scheduler.WakeBatch.header
    [Scheduler.WakeBatch.pushFn, Scheduler.WakeBatch.drainFn])
