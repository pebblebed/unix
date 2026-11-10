-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import concurrency.xcall_irq

/-! The printer's entry point for concurrency/xcall.c, kept apart from
the proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the module
that holds the last theorems, so no C is emitted from a failed proof. -/

namespace Concurrency.XCall
open Model

/-! ## Emitting C

A request is a `struct xcall *` in the C and an id in the model; a
mailbox is a `struct ccb *` where the drain names its own and an index
where the initiator walks the CPUs. The model's word `r * STRIDE + m`
is `r->next[m]`. The `owe` words are the proof's and have no C: the
store that clears one is the body of the handler's call, and the store
that sets one is a ghost statement. -/

def reqLocals : List String := ["r", "cur", "nxt", "old"]

def base : Ctx where
  global  := fun g => if g = "head" then "xcall_head" else g
  indexed := fun g i => s!"{i}->{g}"
  prim    := fun p =>
    if p = "intr_off" then "was = intr_disable()"
    else if p = "intr_on" then "intr_set(was)"
    else if p = "send" then "smp_send_xcall(ccb_at(t))"
    else if p = "run_self" then "xcall_run_self(cpus, op, arg, arg2)"
    else s!"{p}()"
  localType := fun x =>
    if reqLocals.contains x then "struct xcall *"
    else if x = "m" then "struct ccb *"
    else if x = "op" ∨ x = "o" then "enum xcall_op"
    else if x = "was" then "bool" else "uint64_t"
  wordType := fun x =>
    if x = "head" ∨ x = "next" then "struct xcall *"
    else if x = "op" then "enum xcall_op" else "uint64_t"
  indexType := fun x => if x = "head" then "struct ccb *" else "struct xcall *"
  plain := fun w => w = "op" ∨ w = "arg" ∨ w = "arg2"

def ctx : Ctx :=
  { base with
    indexedE := fun g e =>
      if g = "next" then
        match e with
        | .add (.mul (.var x) _) i => some s!"{x}->next[{i.toCAs base "uint64_t"}]"
        | _ => none
      else none }

def drainFn : Fn := { name := "xcall_drain", params := "void", body := drain }
def issueFn : Fn :=
  { name := "xcall_issue",
    params := "struct xcall *r, enum xcall_op op, uint64_t arg, uint64_t arg2, uint64_t cpus",
    paramNames := ["r", "op", "arg", "arg2", "cpus"], body := issue,
    extraLocals := ["online", "inset", "was"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/xcall.lean by `lake build xcall_gen`.
 * Do not edit. The Lean file holds the model and the proofs (every
 * counted mailbox runs the handler once, the wait returns after the
 * last run, a request is not read after its frame); xcall_irq.lean
 * holds why the push window is masked.
 */
#include <stdbool.h>
#include <stdint.h>
#include \"concurrency/xcall.h\"
#include \"concurrency/xcall_prims.h\"
"

end Concurrency.XCall

def main : IO Unit :=
  IO.print (Model.emit Concurrency.XCall.ctx Concurrency.XCall.header
    [Concurrency.XCall.drainFn, Concurrency.XCall.issueFn])
