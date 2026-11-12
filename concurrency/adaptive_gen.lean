-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import concurrency.adaptive_step
import concurrency.adaptive_spec

/-! The printer's entry point for concurrency/adaptive.c, kept apart
from the module so that it can be imported. It imports the step module
so that adaptive.c is never emitted without its proofs.
The printer's context, functions and header live here with `main`,
not in the proof module, so an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Concurrency.Adaptive
open Model

/-! ## Emitting C

`adaptive_acquire` and `adaptive_release` are printed. The chain-lock
calls print as corelock calls on SQ_LOCK(b), the turnstile calls as
calls into concurrency/turnstile.c, and the chain index as
adaptive_chain(l). The printer's entry point is adaptive_gen.lean. -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "owner" then s!"{i}->owner"
    else if g = "waiters" then s!"{i}->waiters"
    else if g = "state" then s!"{i}->state"
    else if g = "current" then s!"{i}->current"
    else s!"{g}[{i}]"   -- onts, blk and the lock words live in call bodies, never printed
  -- The thread running this code. The model reads the CPU into `me`
  -- and then `current[me]`; in C that is two loads a preemption can
  -- come between, leaving `self` the thread now running on the CPU
  -- left. thread_self() is the two under one mask
  -- (threads/thread_prims.h). `me` is then read by no emitted line.
  indexedE := fun g e =>
    if g = "current" ∧ e = .var "me" then some "thread_self()" else none
  plain   := fun g => g = "current"
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "self" ∨ x = "old" then "struct thread *"
                        else if x = "me" then "struct ccb *" else "uint64_t"
  wordType  := fun x => if x = "current" ∨ x = "owner" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "state" then "struct thread *"
                        else if x = "current" ∨ x = "blk" then "struct ccb *" else "uint64_t"

def acquireFn : Fn :=
  { name := "adaptive_acquire", params := "struct adaptive *l", paramNames := ["l"], body := acquire,
    extraLocals := ["b"], ghost := ["me"] }
def releaseFn : Fn :=
  { name := "adaptive_release", params := "struct adaptive *l", paramNames := ["l"], body := release,
    extraLocals := ["b", "more"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/adaptive.lean by `lake build adaptive_gen`.
 * Do not edit. The Lean file holds the lock's word protocol, the
 * proofs of mutual exclusion, of no lost wakeups (a waker finds its
 * thread BLOCKED; the flag is set while anyone is enrolled), their
 * x86-TSO forms (every write here is a read-modify-write), and the
 * printer that produced this text. The turnstile is
 * concurrency/turnstile.c; the chain locks are the sleepq locks.
 */
#include <stdint.h>
#include \"concurrency/adaptive.h\"
#include \"concurrency/adaptive_prims.h\"
"


end Concurrency.Adaptive

def main : IO Unit :=
  IO.print (Model.emit Concurrency.Adaptive.ctx Concurrency.Adaptive.header
    [Concurrency.Adaptive.acquireFn, Concurrency.Adaptive.releaseFn])
