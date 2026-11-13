-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import devices.tty.tty_io
import devices.tty.tty_rw

/-! The printer's entry point for devices/tty/tty_io.c, kept apart from
the proof module (HACKING.md, "Build times"). It imports the proof
module, so the C is never emitted from a failed proof. -/

namespace Devices.Tty.Io
open Model Concurrency.Adaptive

def ctx : Ctx where
  global := fun g =>
    if g = "pgrp" then "t->pgrp" else if g = "seq" then "t->seq"
    else if g = "cc" then "t->tio.c_cc" else g
  -- a flag's word is whether its bit is set (devices/tty/ldisc.lean,
  -- "Memory"; the open file's O_NONBLOCK likewise)
  indexedE := fun g i =>
    match i with
    | .sym name _ =>
      if g = "lfl" then some s!"((t->tio.c_lflag & {name}) != 0)"
      else if g = "ffl" then some s!"((f->flags & {name}) != 0)" else none
    | _ => none
  prim := fun p =>
    if p = "proc_send_pgrp" then "proc_send_pgrp(pg, sg)"
    else if p = "tty_get_termios" ∨ p = "tty_get_winsize" ∨ p = "tty_set_winsize" ∨
        p = "tty_fionread" then s!"{p}(t, buf)"
    else if p = "tty_out" then "tty_out(t, buf, n)"
    else s!"{p}()"
  -- the terminal's own words, read under its lock, and the open
  -- file's flags are plain reads; the foreground group is proc's
  -- word and stays one atomic load
  plain := fun g => g != "pgrp"

def inputFn : Fn :=
  { name := "tty_input", params := "struct tty *t, uint8_t c", paramNames := ["t", "c"],
    body := ttyInput Spec.absAcquire Spec.absRelease, extraLocals := ["wake", "sg"] }

def readFn : Fn :=
  { name := "tty_read", params := "struct tty *t, struct file *f, void *buf, uint64_t n",
    paramNames := ["t", "f", "buf", "n"], body := RW.ttyRead Spec.absAcquire Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := ["r", "start", "got", "rdo", "w"] }

def pollFn : Fn :=
  { name := "tty_poll", params := "struct tty *t", paramNames := ["t"],
    body := RW.ttyPoll Spec.absAcquire Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "ev"), extraLocals := ["rd"] }

def ioctlFn : Fn :=
  { name := "tty_ioctl", params := "struct tty *t, uint64_t req, uint64_t arg, void *buf",
    paramNames := ["t", "req", "arg", "buf"], body := RW.ttyIoctl Spec.absAcquire Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "r") }

def writeFn : Fn :=
  { name := "tty_write", params := "struct tty *t, const void *buf, uint64_t n",
    paramNames := ["t", "buf", "n"], body := RW.ttyWrite,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["r"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/tty/tty_io.lean and tty_rw.lean by
 * `lake build tty_io_gen`. Do not edit. The Lean files hold the
 * program, the terminal's entries for a byte from a device's
 * interrupt thread, for a read, for a poll, for an ioctl and for a
 * write, and the proofs (devices/tty/tty_rw.lean, of every CPU doing
 * any): one CPU at a time is between the lock's two calls; a call
 * of the discipline runs undisturbed and leaves the terminal well
 * formed;
 * tty_wake_readers is called only after a call that reported a wake
 * and proc_send_pgrp only with a signal it reported and a foreground
 * group that was not 0 under the lock, both the specification's for
 * the byte (devices/tty/ldisc.lean, `Spec.input`); tty_read returns
 * a count only from a call that answered the read, the answer and
 * the count the specification's for the VMIN and VTIME of its first
 * look (`Spec.take`); tty_poll and tty_ioctl make the discipline's
 * calls under the lock, and new settings are followed by a wake;
 * tty_write takes no lock, its TOSTOP read as tty.c read it.
 * The primitives are trusted (tty_io_prims.h).
 */
#include <stdint.h>
#include \"devices/tty/tty.h\"
#include \"devices/tty/ldisc.h\"
#include \"devices/tty/tty_io_prims.h\"
#include \"concurrency/adaptive.h\"
#include \"files/vfs.h\"
#include \"scheduler/sleepq.h\"
#include \"syscall/syscall.h\"
"

end Devices.Tty.Io

def main : IO Unit :=
  IO.print (Model.emit Devices.Tty.Io.ctx Devices.Tty.Io.header [Devices.Tty.Io.inputFn, Devices.Tty.Io.readFn, Devices.Tty.Io.pollFn,
     Devices.Tty.Io.ioctlFn, Devices.Tty.Io.writeFn])
