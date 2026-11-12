-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import devices.tty.ldisc_input
import devices.tty.ldisc_take

/-! The printer's entry point for devices/tty/ldisc.c, kept apart from
the proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the proof
modules, so the C is never emitted from a failed proof. -/

namespace Devices.Tty
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g =>
    if g = "head" then "t->head" else if g = "len" then "t->len" else if g = "edit" then "t->edit"
    else if g = "lh" then "t->line_head" else if g = "nl" then "t->nlines"
    else if g = "in" then "t->in" else if g = "ll" then "t->line_len"
    else if g = "cc" then "t->tio.c_cc" else if g = "sigout" then "*sig"
    else if g = "readyout" then "*ready" else g
  -- a flag's word is whether its bit is set (devices/tty/ldisc.lean, "Memory")
  indexedE := fun g i =>
    match i with
    | .sym name _ =>
      if g = "ifl" then some s!"((t->tio.c_iflag & {name}) != 0)"
      else if g = "lfl" then some s!"((t->tio.c_lflag & {name}) != 0)" else none
    | _ => none
  prim := fun p => if p = "tty_emit" then "tty_emit(t, ob)" else s!"{p}()"
  wordType := fun w =>
    if w = "in" ∨ w = "cc" ∨ w = "buf" then "uint8_t" else if w = "ll" then "uint16_t"
    else "uint64_t"
  -- every word is the terminal's, touched under its lock alone, or the
  -- caller's own: plain assignments (devices/INVARIANTS.md, "Serialisation")
  plain := fun _ => true

def inputFn : Fn :=
  { name := "tty_ldisc_input", params := "struct tty *t, uint64_t c, uint64_t *sig",
    paramNames := ["t", "c", "sig"], body := input, retType := "uint64_t",
    retVal := some (.var "wake") }
def takeFn : Fn :=
  { name := "tty_ldisc_take",
    params := "struct tty *t, uint8_t *buf, uint64_t n, uint64_t expired, uint64_t vmin, uint64_t vtime, uint64_t *ready",
    paramNames := ["t", "buf", "n", "expired", "vmin", "vtime", "ready"], body := take, retType := "uint64_t",
    retVal := some (.var "got") }
def flushFn : Fn :=
  { name := "tty_ldisc_flush", params := "struct tty *t", paramNames := ["t"], body := flush }
def modeFn : Fn :=
  { name := "tty_ldisc_mode", params := "struct tty *t, uint64_t was, uint64_t now",
    paramNames := ["t", "was", "now"], body := mode }
def readableFn : Fn :=
  { name := "tty_ldisc_readable", params := "struct tty *t", paramNames := ["t"],
    body := readable, retType := "uint64_t", retVal := some (.var "rd") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/tty/ldisc.lean by `lake build ldisc_gen`.
 * Do not edit. The Lean files hold the line discipline's program and
 * its specification, a pure function on lists (ldisc.lean), the
 * proofs that each function here, run alone from a well-formed
 * terminal, ends with memory holding exactly the specification's
 * state, results and echo, in a bounded number of instructions and
 * with every index inside its array (ldisc_ring, ldisc_input,
 * ldisc_take), and the printer that produced this text. The callers
 * hold the terminal's lock (devices/tty/tty.c, trusted); tty_emit is
 * trusted (ldisc_prims.h).
 */
#include <stdint.h>
#include \"devices/tty/tty.h\"
#include \"devices/tty/ldisc.h\"
#include \"devices/tty/ldisc_prims.h\"
#include \"syscall/syscall.h\"
"

end Devices.Tty

def main : IO Unit :=
  IO.print (Model.emit Devices.Tty.ctx Devices.Tty.header
    [Devices.Tty.inputFn, Devices.Tty.takeFn, Devices.Tty.flushFn, Devices.Tty.modeFn,
     Devices.Tty.readableFn])
