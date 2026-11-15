-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import time.callout_tso

/-! The printer's entry point for time/callout.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the module
that holds the theorems, so no C is emitted from a failed proof.

Emitted: `callout_set`, `callout_cancel` and `callout_run_due`, the
three bodies of time/callout.lean's program (PLAN.md, X12c: the
lists doubly linked and in no order, the pass in batches). Not emitted, and trusted
C in time/callout_glue.c: the tick stub's unlocked question
(`callout_due`, a read of any value in the program), the storage of
the locks, the running words, the cursors and the hints, the timer
thread and its creation, and `sleep_ticks`. -/

namespace Time.Callout
open Model

/-- A callout's fields. -/
def coField (g : String) : Option String :=
  if g = "dl" then some "deadline" else if g = "cfn" then some "fn"
  else if g = "carg" then some "arg" else if g = "cnext" then some "next"
  else if g = "cprev" then some "prev"
  else if g = "ccpu" then some "cpu" else if g = "armed" then some "armed" else none

def coLocals : List String := ["co", "rc", "cu", "pv", "nx", "rn", "sc"]

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    match coField g with
    | some f => s!"{i}->{f}"
    | none => if g = "chead" then s!"ccb[{i}].callouts" else if g = "ticks" then s!"ccb[{i}].ticks"
              else if g = "crun" then s!"callout_running[{i}]"
              else if g = "cscan" then s!"callout_scan[{i}]"
              else if g = "cmin" then s!"callout_min[{i}]" else s!"{g}[{i}]"
  prim    := fun p =>
    if p = "intr_disable" then "was = intr_disable()"
    else if p = "intr_restore" then "intr_set(was)"
    else if p = "callout_fn" then "f(ar)"
    else if p = "callout_bad_set" then "panic(\"callout_set: already armed\")" else s!"{p}()"
  localType := fun x =>
    if coLocals.contains x then "struct callout *"
    else if x = "was" then "bool" else if x = "fn" ∨ x = "f" then "callout_fn_t"
    else if x = "arg" ∨ x = "ar" then "void *" else "uint64_t"
  wordType := fun x =>
    if x = "chead" ∨ x = "cnext" ∨ x = "cprev" ∨ x = "crun" ∨ x = "cscan" then "struct callout *"
    else if x = "cfn" then "callout_fn_t" else if x = "carg" then "void *" else "uint64_t"
  indexType := fun x => if (coField x).isSome then "struct callout *" else "uint64_t"
  -- Plain: the words every access to which is under the list's lock,
  -- and the CPU's own tick count, read masked on that CPU. The hint
  -- is also read by the tick stub without the lock, and the cpu word
  -- by a cancel before it has the lock: atomics; the head and a
  -- deadline stay atomics as they were (the stub read them before
  -- 2026-11-15). `crun` is exchanged only (the pass names its callout
  -- under the lock and clears the word outside it) and loaded by a
  -- cancel under the lock: an atomic.
  plain := fun w => w = "cnext" ∨ w = "cprev" ∨ w = "cscan" ∨ w = "armed" ∨ w = "cfn" ∨ w = "carg" ∨
    w = "ticks"

def setFn : Fn :=
  { name := "callout_set", params := "struct callout *co, uint64_t dt, callout_fn_t fn, void *arg",
    paramNames := ["co", "dt", "fn", "arg"], body := set, extraLocals := ["was"] }
def cancelFn : Fn :=
  { name := "callout_cancel", params := "struct callout *co", paramNames := ["co"], body := cancel,
    retType := "bool", retVal := some (.var "removed"), extraLocals := ["was"] }
def runDueFn : Fn :=
  { name := "callout_run_due", params := "void", body := runDue, extraLocals := ["was"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/callout.lean by `lake build callout_gen`. Do
 * not edit. The Lean files hold the callouts' operations, the proofs
 * (time/callout_thm.lean: fn_due, fn_alone, run_named, listed,
 * cancel_sync, cancel_round, set_fresh, set_unarmed, lock_exclusive,
 * cancel_found, cursor_listed, hint_low, run_due_clean;
 * time/callout_tso.lean: the same under x86-TSO;
 * time/callout_bound.lean: no masked section examines more than
 * CALLOUT_BATCH callouts) and the printer that produced this text.
 * The lock calls are concurrency/corelock.c inlined in the proofs;
 * the mask, the panic and a callout's function are the model's
 * primitives (time/callout_prims.h), time/callout.lean says how. A
 * list is doubly linked and in no order: callout_set links at the
 * head and callout_cancel unlinks through the back link, neither
 * walks. The timer thread's pass walks, at most CALLOUT_BATCH
 * callouts in a masked section, and leaves its cursor in
 * callout_scan[cpu] between sections; a cancel that unlinks the
 * callout there moves the cursor on. A function is called after its
 * list's lock is released and the mask restored; callout_running[cpu]
 * names its callout from the pop to past the call, and callout_cancel
 * goes round while that word names its callout. The tick stub's
 * unlocked question, the timer thread, the storage of
 * callout_running, callout_scan and callout_min, and sleep_ticks are
 * time/callout_glue.c, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"time/callout.h\"
#include \"time/callout_prims.h\"
"

end Time.Callout

def main : IO Unit :=
  IO.print (Model.emit Time.Callout.ctx Time.Callout.header
    [Time.Callout.setFn, Time.Callout.cancelFn, Time.Callout.runDueFn])
