-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import proc.sigfatal

/-! The printer's entry point for proc/sigfatal.c, kept apart from the
proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the proof
module, so the C is never emitted from a failed proof. -/

namespace Proc.Sigfatal
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p

/-- The word's read is assigned by its call's text. -/
def setFn : Fn :=
  { name := "sig_fatal_set", params := "struct proc *p, uint64_t sig", paramNames := ["p", "sig"],
    body := setS, extraLocals := ["pd"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/sigfatal.lean by `lake build sigfatal_gen`. Do
 * not edit. The Lean file holds the setting of a group's fatal signal
 * as a program, the proofs that the word is written only by this
 * store, under proc_lock, while it is 0, and with a signal of 1 to
 * NSIG, so that once set it never changes (fatal_set, fatal_stays),
 * and the printer that produced this text. It is called with
 * proc_lock held: the proof takes the lock around it, and that the
 * caller in proc/signal.c does is trusted. The word is
 * proc/sigfatal_prims.h's.
 */
#include <stdint.h>
#include \"proc/sigfatal_prims.h\"
"

end Proc.Sigfatal

def main : IO Unit :=
  IO.print (Model.emit Proc.Sigfatal.ctx Proc.Sigfatal.header [Proc.Sigfatal.setFn])
