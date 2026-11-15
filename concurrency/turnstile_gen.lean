-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import concurrency.lendlock

/-! The printer's entry point for concurrency/turnstile.c. Since
PLAN.md's G8 the text is concurrency/lendlock.lean's: the turnstile's
queue by level with the lending calls and the walk. The first
family (turnstile.lean, turnstile_step.lean) is proof only now; it
and the second (turnstile2*.lean) are named in the Makefile's lake
line. The printer's context, functions and header live here with
`main`, not in the module, so an edit to model/Print.lean rebuilds
the generators alone (HACKING.md, "Build times"). -/

namespace Concurrency.LendLock
open Model

/-! ## Emitting C

A level's word of a turnstile, `tq * NPRIO + p` in the model, is the
C's `tq->head[p]` (`perLevel`): the same word for `p` below NPRIO,
which every level here is (a level read by lend_epri is at most the
base; `turnstile_best` returns its argument or a level below it). -/

def perLevel (name : String) : Expr → Option String
  | .add (.mul (.var tq) (.lit _)) (.var p) => some s!"{tq}->{name}[{p}]"
  | _ => some s!"#error \"{name}: not a turnstile and a level\""

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "base" then s!"{i}->prio"
    else if g = "on" then s!"{i}->ts_on"
    else if g = "ep" then s!"{i}->ts_enrols"
    else if g = "ts" then s!"{i}->ts"
    else if g = "tnext" then s!"{i}->tsnext"
    else if g = "tprev" then s!"{i}->tsprev"
    else if g = "tpri" then s!"{i}->tspri"
    else if g = "lts" then s!"{i}->ts"
    else if g = "owner" then s!"{i}->owner"
    else if g = "inh" then s!"{i}->inheritor"
    else if g = "sobj" then s!"{i}->sobj"
    else if g = "cnt" then s!"{i}->waiters"
    else if g = "current" then s!"{i}->current"
    else if g = "blk" then s!"{i}->block_lock"
    else s!"{g}[{i}]"   -- the chain lock words live in call bodies, never printed
  indexedE := fun g e =>
    if g = "head" ∨ g = "tail" then perLevel g e else none
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if x = "self" ∨ x = "t" ∨ x = "o" ∨ x = "i" ∨ x = "h" ∨ x = "tl" ∨ x = "n" ∨ x = "pv"
       ∨ x = "wk" then "struct thread *"
    else if x = "tq" ∨ x = "m" then "struct turnstile *"
    else if x = "l" ∨ x = "ts" ∨ x = "x" ∨ x = "l2" ∨ x = "ml" then "struct adaptive *"
    else "uint64_t"
  wordType := fun x =>
    if x = "current" ∨ x = "head" ∨ x = "tail" ∨ x = "tnext" ∨ x = "tprev" ∨ x = "owner"
       ∨ x = "inh" then "struct thread *"
    else if x = "ts" ∨ x = "lts" then "struct turnstile *"
    else if x = "sobj" ∨ x = "on" then "struct adaptive *"
    else "uint64_t"
  indexType := fun x =>
    if x = "state" ∨ x = "ts" ∨ x = "tnext" ∨ x = "tprev" ∨ x = "tpri" ∨ x = "on" ∨ x = "ep"
       ∨ x = "base" then "struct thread *"
    else if x = "lts" ∨ x = "owner" ∨ x = "inh" then "struct adaptive *"
    else if x = "sobj" ∨ x = "cnt" then "struct turnstile *"
    else if x = "current" ∨ x = "blk" then "struct ccb *"
    else "uint64_t"

def bestFn : Fn :=
  { name := "turnstile_best", params := "struct adaptive *l, uint64_t p", paramNames := ["l", "p"],
    body := bestBody "l", retType := "uint64_t", retVal := some (.var "p") }
def changePriFn : Fn :=
  { name := "turnstile_change_pri", params := "struct adaptive *l, struct thread *t, uint64_t p",
    paramNames := ["l", "t", "p"], body := changePriBody "l" "t" }
def walkFn : Fn :=
  { name := "lend_walk", params := "struct adaptive *l, uint64_t p",
    paramNames := ["l", "p"], body := walk, extraLocals := ["ok", "ch"] }
def blockFn : Fn :=
  { name := "turnstile_block", params := "struct adaptive *l, uint64_t b", paramNames := ["l", "b"],
    body := block, extraLocals := ["r", "ch"] }
def wakeoneFn : Fn :=
  { name := "turnstile_wakeone", params := "struct adaptive *l", paramNames := ["l"],
    body := wakeone, retType := "uint64_t", retVal := some (.var "more"), extraLocals := ["ok"],
    ghost := ["ok"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/lendlock.lean by `lake build turnstile_gen`.
 * Do not edit. The Lean file holds the program: the turnstile's queue
 * by level, the lending calls and the walk, as the adaptive lock
 * calls them. What is proved of it is said there and in
 * concurrency/INVARIANTS.md, \"Priority is lent\": the parts, each of
 * its own family's program; the whole is checked on executions. The
 * chain lock is held by the caller (adaptive.c); sched_block and
 * sched_wake are turnstile_prims.h, the record is lend.c.
 */
#include <stdint.h>
#include \"concurrency/turnstile.h\"
#include \"concurrency/turnstile_prims.h\"
"

end Concurrency.LendLock

def main : IO Unit :=
  IO.print (Model.emit Concurrency.LendLock.ctx Concurrency.LendLock.header
    [Concurrency.LendLock.bestFn, Concurrency.LendLock.changePriFn, Concurrency.LendLock.walkFn,
     Concurrency.LendLock.blockFn, Concurrency.LendLock.wakeoneFn])
