-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import devices.tty.tty_io

/-! The printer's entry point for devices/tty/tty_io.c, kept apart from
the proof module (HACKING.md, "Build times"). It imports the proof
module, so the C is never emitted from a failed proof. -/

namespace Devices.Tty.Io
open Model Concurrency.Adaptive

def ctx : Ctx where
  global := fun g => if g = "pgrp" then "t->pgrp" else g
  prim := fun p => if p = "proc_send_pgrp" then "proc_send_pgrp(pg, sg)" else s!"{p}()"

def inputFn : Fn :=
  { name := "tty_input", params := "struct tty *t, uint8_t c", paramNames := ["t", "c"],
    body := ttyInput Spec.absAcquire Spec.absRelease, extraLocals := ["wake", "sg"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/tty/tty_io.lean by `lake build tty_io_gen`.
 * Do not edit. The Lean file holds the program, the terminal's entry
 * for a byte from a device's interrupt thread, and the proofs: one
 * CPU at a time is between the lock's two calls; the call of the
 * discipline runs undisturbed and leaves the terminal well formed;
 * tty_wake_readers is called only after a call that reported a wake
 * and proc_send_pgrp only with a signal it reported and a foreground
 * group that was not 0 under the lock, both the specification's for
 * the byte (devices/tty/ldisc.lean, `Spec.input`).
 * tty_wake_readers and proc_send_pgrp are trusted (tty_io_prims.h).
 */
#include <stdint.h>
#include \"devices/tty/tty.h\"
#include \"devices/tty/ldisc.h\"
#include \"devices/tty/tty_io_prims.h\"
#include \"concurrency/adaptive.h\"
"

end Devices.Tty.Io

def main : IO Unit :=
  IO.print (Model.emit Devices.Tty.Io.ctx Devices.Tty.Io.header [Devices.Tty.Io.inputFn])
