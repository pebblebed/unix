-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import time.epoch

/-! The printer's entry point for time/epoch.c, kept apart from the
proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the module
that holds the theorems, so no C is emitted from a failed proof.

Emitted: `epoch_seconds`, time/epoch.lean's program, a function of
its seven parameters with locals only. The epoch's storage is the
header's: written once by start_kernel (arch/x86_64/boot/start.c)
before the other CPUs start, read after by proc/sys.c. -/

namespace Time.Epoch
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"

def fn : Fn :=
  { name := "epoch_seconds",
    params := "uint64_t sec, uint64_t mnt, uint64_t hr, uint64_t mday, uint64_t mon, uint64_t yr, uint64_t regb",
    paramNames := ["sec", "mnt", "hr", "mday", "mon", "yr", "regb"], body := epochS,
    retType := "uint64_t", retVal := some (.var "t") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/epoch.lean by `lake build epoch_gen`. Do not
 * edit. The Lean file holds epoch_seconds, the CMOS clock's register
 * bytes to seconds since 1970 (BCD or binary, 12- or 24-hour, the
 * years 2000 to 2099), the proof that it computes POSIX's seconds
 * since the Epoch of a valid date (`epoch_calendar`), and
 * time/epoch_gen.lean the printer that produced this text. The bytes
 * are read by arch/x86_64/hal/rtc.c (trusted).
 */
#include <stdint.h>
#include \"time/epoch.h\"

/* Seconds since 1970 at the boot CPU's tick zero, to the second:
 * written once by start_kernel before smp_start, read after. */
uint64_t boot_epoch;
"

end Time.Epoch

def main : IO Unit :=
  IO.print (Model.emit Time.Epoch.ctx Time.Epoch.header [Time.Epoch.fn])
