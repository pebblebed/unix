-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import time.tick

/-! The printer's entry point for time/tick.c, kept apart from the
proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the module
that holds the theorem, so no C is emitted from a failed proof.

Emitted: `tick_stub` and `ticks_read`, the two bodies of
time/tick.lean's program. The count's storage is the header's
`static`. Its fetch-and-add and its load are relaxed: the count is a
statistic and a delay's measure (hal/smp.c), and no other word's
reading depends on it; the read-modify-write's indivisibility is what
the C needs, and relaxed keeps it. -/

namespace Time.Tick
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"
  wordLoadOrder := fun w => if w = "ticks" then some "__ATOMIC_RELAXED" else none
  fetchAddOrder := "__ATOMIC_RELAXED"

def stubFn : Fn := { name := "tick_stub", params := "void", body := stub }
def readFn : Fn :=
  { name := "ticks_read", params := "void", body := read, retType := "uint64_t",
    retVal := some (.var "t") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/tick.lean by `lake build tick_gen`. Do not
 * edit. The Lean file holds the tick stub's bookkeeping, the proof
 * that the count is written by the stub's fetch-and-add alone
 * (`write_where`), and time/tick_gen.lean the printer that produced
 * this text. sched_tick and callout_tick_stub are the model's
 * primitives (time/tick_prims.h). Per time/INVARIANTS.md the stub
 * counts, gives the scheduler its tick (slice accounting,
 * need-resched) and hands off to the timer thread if a callout is
 * due; that is the whole stub.
 */
#include <stdint.h>
#include \"time/tick.h\"
#include \"time/tick_prims.h\"

/* One count across all CPUs (each CPU's own is in its CCB). RMW, so
 * CPUs do not lose each other's increments. */
static uint64_t ticks;
"

end Time.Tick

def main : IO Unit :=
  IO.print (Model.emit Time.Tick.ctx Time.Tick.header [Time.Tick.stubFn, Time.Tick.readFn])
