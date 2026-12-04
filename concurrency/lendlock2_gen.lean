-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import concurrency.adaptive_lending

/-! The printer's entry point for concurrency/lendlock2.c: the
lending lock's C, printed from concurrency/lendlock2.lean's own
statements (Linear PEB-1099). It imports adaptive_lending.lean, the
leaf of the lending family (`lending_owes`), so that lendlock2.c
cannot be emitted from a model whose proofs fail. The printer's
context, functions and header live here with `main`, not in a
proof module (HACKING.md, "Build times").

Printed so far (S2): the turnstile by level, `turnstile_best`,
`turnstile_change_pri`, `turnstile_block` and `turnstile_wakeone`.
Each `Fn`'s body is the term lendlock2.lean's `acquire` and
`release` call (`bestBody "l"`, `changePriBody "l2" "o"`, `block`,
`wakeone`), so it is a stretch of lendlock2.lean's `prog`
(tools/bodycheck.py).

BUILT AND NOT LINKED until the lending switch: two of these have
the names concurrency/turnstile.c links today. concurrency/Makefile
compiles lendlock2.c in every build under the kernel's flags; the
root Makefile's link does not name it. -/

namespace Concurrency.LendLock2
open Model

/-! ## Emitting C -/

/-- The words a thread carries (`struct thread`), with their C
fields. -/
def threadWord (g : String) : Option String :=
  if g = "state" then some "state" else if g = "base" then some "prio"
  else if g = "on" then some "on" else if g = "ep" then some "ep"
  else if g = "ts" then some "ts" else if g = "tnext" then some "tsnext"
  else if g = "tprev" then some "tsprev" else if g = "tpri" then some "tpri"
  else if g = "tchain" then some "tchain" else none

/-- The lock's words (`struct adaptive`): its own and the lending
record's. -/
def lockWord (g : String) : Option String :=
  if g = "owner" then some "owner" else if g = "waiters" then some "waiters"
  else if g = "cls" then some "cls" else if g = "lts" then some "ts"
  else if g = "inh" then some "inheritor" else if g = "tepri" then some "epri" else none

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    match threadWord g, lockWord g with
    | some f, _ => s!"{i}->{f}"
    | _, some f => s!"{i}->{f}"
    | _, _ =>
      if g = "sobj" then s!"{i}->sobj"
      else if g = "cnt" then s!"{i}->waiters"
      else if g = "blk" then s!"{i}->block_lock"
      else s!"{g}[{i}]"   -- the chain locks' words live in call bodies, never printed
  -- The model's word `tq * NPRIO + level` of a turnstile's heads and
  -- tails is the C's tq->lhead[level]; and the thread running this
  -- code, which the model reads as `current[cpu]`, is thread_self(),
  -- the two loads under one mask (threads/thread_prims.h), as in
  -- adaptive_gen.lean.
  indexedE := fun g e =>
    match g, e with
    | "head", .add (.mul (.var tq) _) (.var p) => some s!"{tq}->lhead[{p}]"
    | "tail", .add (.mul (.var tq) _) (.var p) => some s!"{tq}->ltail[{p}]"
    | "current", .cpu => some "thread_self()"
    | _, _ => none
  plain   := fun g => g = "current"
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if ["self", "t", "tl", "n", "pv", "wk", "h", "i", "o"].contains x then "struct thread *"
    else if x = "tq" ∨ x = "m" then "struct turnstile *"
    else if ["l", "ts", "x", "l2", "ml"].contains x then "struct adaptive *"
    else "uint64_t"
  wordType := fun x =>
    if ["current", "head", "tail", "tnext", "tprev", "owner", "inh"].contains x then "struct thread *"
    else if x = "ts" ∨ x = "lts" then "struct turnstile *"
    else if x = "sobj" ∨ x = "on" then "struct adaptive *"
    else "uint64_t"
  indexType := fun x =>
    if (threadWord x).isSome then "struct thread *"
    else if (lockWord x).isSome then "struct adaptive *"
    else if ["sobj", "head", "tail", "cnt"].contains x then "struct turnstile *"
    else if x = "current" ∨ x = "blk" then "struct ccb *"
    else "uint64_t"

def bestFn : Fn :=
  { name := "turnstile_best", params := "struct adaptive *l, uint64_t p", paramNames := ["l", "p"],
    body := bestBody "l", retType := "uint64_t", retVal := some (.var "p") }
def changePriFn : Fn :=
  { name := "turnstile_change_pri", params := "struct adaptive *l2, struct thread *o, uint64_t p",
    paramNames := ["l2", "o", "p"], body := changePriBody "l2" "o" }
def blockFn : Fn :=
  { name := "turnstile_block", params := "struct adaptive *l, uint64_t b", paramNames := ["l", "b"],
    body := block, extraLocals := ["r", "ch"] }
def wakeoneFn : Fn :=
  { name := "turnstile_wakeone", params := "struct adaptive *l", paramNames := ["l"],
    body := wakeone, retType := "uint64_t", retVal := some (.var "more"), extraLocals := ["ok"],
    ghost := ["ok"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/lendlock2.lean by `lake build lendlock2_gen`.
 * Do not edit. The Lean file holds the lending lock's statements; its
 * family (concurrency/lendlock2_*.lean, adaptive_lending.lean) holds
 * what is proved of them, and lendlock2_gen.lean the printer's
 * context that produced this text.
 *
 * BUILT AND NOT LINKED until the lending switch (Linear PEB-1099):
 * every build compiles this file under the kernel's flags, and the
 * kernel links concurrency/turnstile.c, whose two functions' names
 * are here. The chain lock is held by the caller; sched_block,
 * sched_wake and turnstile_count are turnstile_prims.h; the lending
 * record is concurrency/lend.c.
 */
#include <stdint.h>
#include \"concurrency/lendlock2.h\"
#include \"concurrency/turnstile_prims.h\"
"

end Concurrency.LendLock2

def main : IO Unit :=
  IO.print (Model.emit Concurrency.LendLock2.ctx Concurrency.LendLock2.header
    [Concurrency.LendLock2.bestFn, Concurrency.LendLock2.changePriFn,
     Concurrency.LendLock2.blockFn, Concurrency.LendLock2.wakeoneFn])
