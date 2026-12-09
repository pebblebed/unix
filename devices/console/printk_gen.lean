-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import devices.console.printk

/-! The printer's entry point for devices/console/console_io.c, kept
apart from the proof module (HACKING.md, "Build times"). It imports
the proof module, so the C is never emitted from a failed proof. -/

namespace Devices.Console
open Model

def ctx : Ctx where
  global := fun g => g
  prim := fun p => if p = "console_emit" then "console_emit(s[i])" else s!"{p}()"

def writeFn : Fn :=
  { name := "console_write", params := "const char *s, unsigned long n",
    paramNames := ["s", "n"], body := consoleWrite }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/console/printk.lean by `lake build printk_gen`.
 * Do not edit. The Lean file holds the program, the console's write,
 * and the proofs, of every CPU writing: one CPU at a time is between
 * the console lock's two calls, under x86-TSO too, and every byte
 * handed to console_emit is inside the caller's count. console_emit,
 * console_flush and the console lock are devices/console/printk.c's
 * (console_io_prims.h).
 */
#include <stdint.h>
#include \"devices/console/console.h\"
#include \"devices/console/console_io_prims.h\"
#include \"concurrency/corelock.h\"
"

end Devices.Console

def main : IO Unit :=
  IO.print (Model.emit Devices.Console.ctx Devices.Console.header [Devices.Console.writeFn])
