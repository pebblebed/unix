-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import concurrency.turnstile_step

/-! The printer's entry point for concurrency/turnstile.c, kept apart
from the module so that it can be imported. It imports the step module
so that turnstile.c cannot be emitted from a model whose proof fails.
The printer's context, functions and header live here with `main`,
not in the proof module, so an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

-- Lending is off (PLAN.md, G8r). To switch it on once G8a's
-- theorems of concurrency/lendlock.lean are in, take this file
-- as dbc22b7 left it: import concurrency.lendlock (and its proof
-- modules) for turnstile_step, namespace Concurrency.LendLock,
-- its ctx (perLevel; base, on, ep, tprev, tpri, owner, inh) and
-- bestFn, changePriFn, walkFn before blockFn and wakeoneFn. With
-- it, dbc22b7's thread.h words, adaptive.h record, lend_gen's
-- `struct adaptive *`, lend_changed's requeue and sched.c's
-- lend_epri come back (`git show dbc22b7`).

namespace Concurrency.Turnstile
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "ts" then s!"{i}->ts"
    else if g = "tnext" then s!"{i}->tsnext"
    else if g = "lts" then s!"{i}->ts"
    else if g = "sobj" then s!"{i}->sobj"
    else if g = "head" then s!"{i}->head"
    else if g = "tail" then s!"{i}->tail"
    else if g = "cnt" then s!"{i}->waiters"
    else if g = "current" then s!"{i}->current"
    else if g = "blk" then s!"{i}->block_lock"
    else s!"{g}[{i}]"   -- the chain lock words live in the test program, never printed
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if x = "self" ∨ x = "h" ∨ x = "tl" ∨ x = "t" ∨ x = "n" then "struct thread *"
    else if x = "ts" ∨ x = "m" then "struct turnstile *"
    else if x = "l" then "struct adaptive *"
    else "uint64_t"
  wordType := fun x =>
    if x = "current" ∨ x = "head" ∨ x = "tail" ∨ x = "tnext" then "struct thread *"
    else if x = "ts" ∨ x = "lts" then "struct turnstile *"
    else if x = "sobj" then "struct adaptive *"
    else "uint64_t"
  indexType := fun x =>
    if x = "state" ∨ x = "ts" ∨ x = "tnext" then "struct thread *"
    else if x = "lts" then "struct adaptive *"
    else if x = "sobj" ∨ x = "head" ∨ x = "tail" ∨ x = "cnt" then "struct turnstile *"
    else if x = "current" ∨ x = "blk" then "struct ccb *"
    else "uint64_t"

def blockFn : Fn :=
  { name := "turnstile_block", params := "struct adaptive *l, uint64_t b", paramNames := ["l", "b"],
    body := block }
def wakeoneFn : Fn :=
  { name := "turnstile_wakeone", params := "struct adaptive *l", paramNames := ["l"],
    body := wakeone, retType := "uint64_t", retVal := some (.var "more") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/turnstile.lean by `lake build turnstile_gen`.
 * Do not edit. The Lean file holds the turnstile structure, its
 * invariant, and the printer that produced this text. The chain lock
 * is held by the caller (adaptive.c); sched_block and sched_wake are
 * turnstile_prims.h.
 */
#include <stdint.h>
#include \"concurrency/turnstile.h\"
#include \"concurrency/turnstile_prims.h\"
"


end Concurrency.Turnstile

def main : IO Unit :=
  IO.print (Model.emit Concurrency.Turnstile.ctx Concurrency.Turnstile.header
    [Concurrency.Turnstile.blockFn, Concurrency.Turnstile.wakeoneFn])
