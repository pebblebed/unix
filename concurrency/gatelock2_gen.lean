-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import concurrency.gatelock2_all

/-! The printer's entry point for concurrency/gatelock2.c: the
hand-off lock's C, printed from concurrency/gatelock2.lean's own
statements (Linear PEB-1144). It imports gatelock2_all.lean, which
imports every file of the hand-off lock's family, so that
gatelock2.c cannot be emitted from a model whose proofs fail. The
printer's context, functions and header live here with `main`, not
in a proof module (HACKING.md, "Build times").

Printed: the lock's two bodies, `adaptive_acquire` and
`adaptive_release`; the chain of a lock as its three callers ask
it, `adaptive_chain`, `adaptive_chain_of`, `adaptive_chain_asleep`;
the blocker's walk, `lend_walk`, whose first read is the gate; and
the turnstile by level, `turnstile_best`, `turnstile_change_pri`,
`turnstile_block`, `turnstile_wakeone`. Each `Fn`'s body is
gatelock2.lean's own term (`acquire`, `release`, `walk`, `block`,
`wakeone`) or lendlock2.lean's, which gatelock2.lean's program uses
unchanged (`bestBody "l"`, `changePriBody "l2" "o"`, and for the
three chain functions the body of the call that names them,
`callBody`), so each is a stretch of gatelock2.lean's `prog`
(tools/bodycheck.py).

The kernel's adaptive lock since the hand-off switch (PEB-1144):
the root Makefile links gatelock2.o where it linked lendlock2.o. -/

namespace Concurrency.GateLock2.Gen
open Model Concurrency.LendLock2

/-! ## Emitting C -/

/-- The words a thread carries (`struct thread`), with their C
fields. -/
def threadWord (g : String) : Option String :=
  if g = "state" then some "state" else if g = "base" then some "prio"
  else if g = "on" then some "on" else if g = "ep" then some "ep"
  else if g = "ts" then some "ts" else if g = "tnext" then some "tsnext"
  else if g = "tprev" then some "tsprev" else if g = "tpri" then some "tpri"
  else if g = "tchain" then some "tchain" else if g = "lost" then some "lost" else none

/-- The lock's words (`struct adaptive`): its own, the gate, and the
lending record's. -/
def lockWord (g : String) : Option String :=
  if g = "owner" then some "owner" else if g = "waiters" then some "waiters"
  else if g = "gate" then some "gate"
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
  -- the two loads under one mask (threads/thread_prims.h): `me` is
  -- then read by no emitted line.
  indexedE := fun g e =>
    match g, e with
    | "head", .add (.mul (.var tq) _) (.var p) => some s!"{tq}->lhead[{p}]"
    | "tail", .add (.mul (.var tq) _) (.var p) => some s!"{tq}->ltail[{p}]"
    | "current", .cpu => some "thread_self()"
    | "current", .var "me" => some "thread_self()"
    | _, _ => none
  plain   := fun g => g = "current"
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if ["self", "old", "cs", "t", "tl", "n", "pv", "wk", "h", "i", "o", "gt"].contains x then
      "struct thread *"
    else if x = "me" then "struct ccb *"
    else if x = "tq" ∨ x = "m" ∨ x = "tw" then "struct turnstile *"
    else if ["l", "ts", "x", "l2", "ml"].contains x then "struct adaptive *"
    else "uint64_t"
  wordType := fun x =>
    if ["current", "head", "tail", "tnext", "tprev", "owner", "inh", "gate"].contains x then
      "struct thread *"
    else if x = "ts" ∨ x = "lts" then "struct turnstile *"
    else if x = "sobj" ∨ x = "on" then "struct adaptive *"
    else "uint64_t"
  indexType := fun x =>
    if (threadWord x).isSome then "struct thread *"
    else if (lockWord x).isSome then "struct adaptive *"
    else if ["sobj", "head", "tail", "cnt"].contains x then "struct turnstile *"
    else if x = "current" ∨ x = "blk" then "struct ccb *"
    else "uint64_t"

/-- The body of a call: what the proofs inline where the C has the
call's text. -/
def callBody : Stmt → Stmt
  | .call _ b => b
  | s => s

def acquireFn : Fn :=
  { name := "adaptive_acquire", params := "struct adaptive *l", paramNames := ["l"],
    body := GateLock2.acquire, extraLocals := ["b"], ghost := ["me"] }
def releaseFn : Fn :=
  { name := "adaptive_release", params := "struct adaptive *l", paramNames := ["l"],
    body := GateLock2.release, extraLocals := ["b", "more"] }
/-- `b = adaptive_chain(l)` (P2): the caller's enrolment count, its
`tchain` word, and the chain of `l`'s class. `oc` is the model's
second name for the answer. -/
def chainFn : Fn :=
  { name := "adaptive_chain", params := "struct adaptive *l", paramNames := ["l"],
    body := callBody (chainEnrol "b" "l"), retType := "uint64_t", retVal := some (.var "b"),
    ghost := ["oc"] }
/-- `ch = adaptive_chain_of(l)` (P1). -/
def chainOfFn : Fn :=
  { name := "adaptive_chain_of", params := "struct adaptive *l", paramNames := ["l"],
    body := callBody (chainOf "ch" "l"), retType := "uint64_t", retVal := some (.var "ch") }
/-- `ch = adaptive_chain_asleep(o, l)` (P3). -/
def chainAsleepFn : Fn :=
  { name := "adaptive_chain_asleep", params := "struct thread *o, struct adaptive *l",
    paramNames := ["o", "l"], body := callBody chainAsleep, retType := "uint64_t",
    retVal := some (.var "ch") }
def walkFn : Fn :=
  { name := "lend_walk", params := "struct adaptive *l, uint64_t p", paramNames := ["l", "p"],
    body := GateLock2.walk, extraLocals := ["ok", "ch"] }
def bestFn : Fn :=
  { name := "turnstile_best", params := "struct adaptive *l, uint64_t p", paramNames := ["l", "p"],
    body := bestBody "l", retType := "uint64_t", retVal := some (.var "p") }
def changePriFn : Fn :=
  { name := "turnstile_change_pri", params := "struct adaptive *l2, struct thread *o, uint64_t p",
    paramNames := ["l2", "o", "p"], body := changePriBody "l2" "o" }
def blockFn : Fn :=
  { name := "turnstile_block", params := "struct adaptive *l, uint64_t b", paramNames := ["l", "b"],
    body := GateLock2.block, extraLocals := ["r", "ch"] }
/-- `more = turnstile_wakeone(l, hg)`: `hg`, whether the release
still has the gate, is the release's local passed in; the wake's
retake writes its own copy, which the release does not read again. -/
def wakeoneFn : Fn :=
  { name := "turnstile_wakeone", params := "struct adaptive *l, uint64_t hg",
    paramNames := ["l", "hg"], body := GateLock2.wakeone, retType := "uint64_t",
    retVal := some (.var "more"), extraLocals := ["ok"], ghost := ["ok"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/gatelock2.lean by `lake build gatelock2_gen`.
 * Do not edit. The Lean file holds the hand-off lock's statements; its
 * family (concurrency/gatelock2_*.lean, adaptive_gate2.lean) holds
 * what is proved of them, and gatelock2_gen.lean the printer's
 * context that produced this text.
 *
 * The kernel's adaptive lock, its gate word, its turnstile by
 * priority level and the walk that lends, since the hand-off switch
 * (Linear PEB-1144). What is proved of this text, what is assumed
 * and what is only run: concurrency/INVARIANTS.md, \"The adaptive
 * lock's contract\" and \"Priority is lent\". The chain locks are the
 * sleep queues' (corelock.c on scheduler/sleepq.h's table);
 * sched_block, sched_wake and turnstile_count are turnstile_prims.h;
 * the lending record is concurrency/lend.c.
 */
#include <stdint.h>
#include \"concurrency/gatelock2.h\"
#include \"concurrency/turnstile_prims.h\"
"

end Concurrency.GateLock2.Gen

def main : IO Unit :=
  IO.print (Model.emit Concurrency.GateLock2.Gen.ctx Concurrency.GateLock2.Gen.header
    [Concurrency.GateLock2.Gen.acquireFn, Concurrency.GateLock2.Gen.releaseFn,
     Concurrency.GateLock2.Gen.chainFn, Concurrency.GateLock2.Gen.chainOfFn,
     Concurrency.GateLock2.Gen.chainAsleepFn, Concurrency.GateLock2.Gen.walkFn,
     Concurrency.GateLock2.Gen.bestFn, Concurrency.GateLock2.Gen.changePriFn,
     Concurrency.GateLock2.Gen.blockFn, Concurrency.GateLock2.Gen.wakeoneFn])
