-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import scheduler.sleepq_inv
import scheduler.sleepq_same
import scheduler.sleepq_checked

/-! The printer's entry point for scheduler/sleepq.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the module that
holds the theorems, so no C is emitted from a failed proof. -/

namespace Scheduler.Sleepq
open Model

/-! ## Emitting C -/

/-- A thread's sleep-queue fields. -/
def threadField (g : String) : Option String :=
  if g = "nxt" then some "chan_next" else if g = "prv" then some "chan_prev"
  else if g = "wca" then some "wchan.a" else if g = "wcb" then some "wchan.b"
  else if g = "sqi" then some "sq_idx" else if g = "mark" then some "sq_mark" else none

def threadLocals : List String := ["t", "et", "ut", "dt", "nc", "tl", "p", "nx", "kt"]

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    match threadField g with
    | some f => s!"{i}->{f}"
    | none => if g = "head" then s!"sq_head[{i}]" else if g = "tail" then s!"sq_tail[{i}]"
              else if g = "kw" then s!"{i}[0]" else s!"{g}[{i}]"
  indexedE := fun g e =>
    if g = "current" ∧ e = .cpu then some "thread_self()"
    else if g = "blk" ∧ e = .cpu then some "this_ccb()->block_lock" else none
  prim    := fun p =>
    if p = "sleepq_arm" then "callout_set(&t->sq_timer, ticks, sleepq_timer_fn, t)"
    else if p = "sleepq_disarm" then "callout_cancel(&t->sq_timer)" else s!"{p}()"
  localType := fun x =>
    if threadLocals.contains x then "struct thread *"
    else if x = "uv" then "uint32_t" else if x = "word" then "const uint64_t *" else "uint64_t"
  wordType := fun x =>
    if x = "head" ∨ x = "tail" ∨ x = "nxt" ∨ x = "prv" ∨ x = "current" then "struct thread *" else "uint64_t"
  indexType := fun x =>
    if (threadField x).isSome then "struct thread *" else if x = "kw" then "const uint64_t *" else "uint64_t"
  plain := fun w => w = "head" ∨ w = "tail" ∨ w = "nxt" ∨ w = "prv" ∨ w = "wca" ∨ w = "wcb" ∨ w = "current"

def enqueueFn : Fn :=
  { name := "enqueue", params := "uint64_t eq, struct thread *et", paramNames := ["eq", "et"], body := enqueue,
    retType := "static void" }
def unlinkFn : Fn :=
  { name := "unlink", params := "uint64_t uq, struct thread *ut", paramNames := ["uq", "ut"], body := unlink,
    retType := "static void" }
def nextOnFn : Fn :=
  { name := "next_on", params := "uint64_t nq, struct wchan c, uint32_t mask", paramNames := ["nq", "c", "mask"], body := nextOn, extraLocals := ["eligible"],
    retType := "static struct thread *", retVal := some (.var "nc") }
def dequeueWakeFn : Fn :=
  { name := "dequeue_wake", params := "uint64_t dq, struct thread *dt, uint64_t reason",
    paramNames := ["dq", "dt", "reason"], body := dequeueWake, retType := "static void" }
def sampleFn : Fn :=
  { name := "sleepq_sample", params := "uint32_t *value, uint64_t addr, struct futex_check *check",
    paramNames := ["value", "addr", "check"], body := sample, retType := "static uint64_t",
    retVal := some (.var "left"), extraLocals := ["left", "changed"] }
def waitFn : Fn :=
  { name := "sleepq_wait_any",
    params := "struct wchan c, const uint64_t *word, uint64_t uaddr, uint64_t expected, uint64_t ticks,\n" ++
              "                         uint64_t flags, struct futex_check *check",
    paramNames := ["c", "word", "uaddr", "expected", "ticks", "flags", "check"], body := wait,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["i", "fault", "uv"] }
def wakeLockedFn : Fn :=
  { name := "sleepq_wake_mask_locked", params := "struct wchan c, uint64_t n, uint32_t mask", paramNames := ["c", "n", "mask"],
    body := wakeLocked, retType := "uint64_t", retVal := some (.var "woken"), extraLocals := ["i"] }
def acquireFn : Fn :=
  { name := "sleepq_acquire", params := "struct wchan c", paramNames := ["c"], body := sqAcquire,
    extraLocals := ["i"] }
def releaseFn : Fn :=
  { name := "sleepq_release", params := "struct wchan c", paramNames := ["c"], body := sqRelease,
    extraLocals := ["i"] }
def wakeFn : Fn :=
  { name := "sleepq_wake_mask", params := "struct wchan c, uint64_t n, uint32_t mask", paramNames := ["c", "n", "mask"], body := wake,
    retType := "uint64_t", retVal := some (.var "woken"), extraLocals := ["woken"] }
def requeueFn : Fn :=
  { name := "sleepq_requeue", params := "struct wchan c, struct wchan d, uint64_t nwake, uint64_t nmove, struct futex_batch *batch",
    paramNames := ["c", "d", "nwake", "nmove", "batch"], body := conditional, retType := "uint64_t",
    retVal := some (.var "done"), extraLocals := ["done", "i", "j"] }
def kickFn : Fn :=
  { name := "sleepq_kick", params := "struct thread *kt, uint64_t kr", paramNames := ["kt", "kr"], body := kick }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/sleepq.lean. Do not edit. The Lean files
 * hold the sleep queues' operations, the proofs and the printer that
 * produced this text. The proofs are of the program that calls the
 * bodies printed here, sleepq_requeue's included, the move share by
 * the channel key (scheduler/sleepq_inv.lean: lists_ok, wake_blocked,
 * kick_in_flight, wait_reason, requeue_moves_unmarked, lock_excl;
 * sleepq_count.lean: count_moved, what a requeue to the same
 * channel adds to its answer is the number of threads on the held
 * lock's list whose channel is that one, capped at nmove). The
 * lock calls are concurrency/corelock.c inlined in the proofs; the
 * channel hash (sleepq.h), sched_wake and the block (sleepq_prims.h),
 * the callout and the user access are the model's abstractions,
 * scheduler/sleepq.lean says how.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"scheduler/sleepq.h\"
#include \"scheduler/sleepq_prims.h\"
#include \"concurrency/corelock.h\"
"

end Scheduler.Sleepq

def main : IO Unit :=
  IO.print (Model.emit Scheduler.Sleepq.ctx Scheduler.Sleepq.header
    [Scheduler.Sleepq.enqueueFn, Scheduler.Sleepq.unlinkFn, Scheduler.Sleepq.nextOnFn,
     Scheduler.Sleepq.dequeueWakeFn, Scheduler.Sleepq.sampleFn, Scheduler.Sleepq.waitFn, Scheduler.Sleepq.wakeLockedFn,
     Scheduler.Sleepq.acquireFn, Scheduler.Sleepq.releaseFn, Scheduler.Sleepq.wakeFn,
     Scheduler.Sleepq.requeueFn, Scheduler.Sleepq.kickFn])
