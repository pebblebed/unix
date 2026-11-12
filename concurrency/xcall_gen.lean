-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import concurrency.xcall2_call
import concurrency.xcall2_tso_irq

/-! The printer's entry point for concurrency/xcall.c, kept apart from
the proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the modules
that hold the last theorems (the bound, concurrency/xcall2_call.lean,
and the x86-TSO form under interrupts, xcall2_tso_irq.lean), so no C
is emitted from a failed proof.

The program printed is the second family's, concurrency/xcall2.lean
(grain C2.6): the stub's drain is xcall.lean's `drain`, unchanged; the
wait's drain is xcall2.lean's `poll`, printed as `xcall_poll`, masked
from before its exchange to the end of the chain it took; and the
issue is xcall2.lean's, which calls it. -/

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
def pollFn : Fn :=
  { name := "xcall_poll", params := "void", body := Concurrency.XCall2.poll,
    extraLocals := ["was"] }
def issueFn : Fn :=
  { name := "xcall_issue",
    params := "struct xcall *r, enum xcall_op op, uint64_t arg, uint64_t arg2, uint64_t cpus",
    paramNames := ["r", "op", "arg", "arg2", "cpus"], body := Concurrency.XCall2.issue,
    extraLocals := ["online", "inset", "was"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/xcall2.lean by `lake build xcall_gen`.
 * Do not edit. The Lean files hold the model and the proofs (every
 * counted mailbox runs the handler once, the wait returns after the
 * last run, a request is not read after its frame: xcall2.lean, read
 * back from xcall.lean); xcall2_irq.lean holds why the push window
 * and the wait's poll are masked, and xcall2_call.lean the bound on
 * a call.
 */
#include <stdbool.h>
#include <stdint.h>
#include \"concurrency/xcall.h\"
#include \"concurrency/xcall_prims.h\"
"

end Concurrency.XCall

def main : IO Unit :=
  IO.print (Model.emit Concurrency.XCall.ctx Concurrency.XCall.header
    [Concurrency.XCall.drainFn, Concurrency.XCall.pollFn, Concurrency.XCall.issueFn])
