-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import proc.exitmark

/-! The printer's entry point for proc/exitmark.c, kept apart from the
proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Rules that follow"). It imports the
proof module, so the C is never emitted from a failed proof. -/

namespace Proc.Exitmark
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p

def setFn : Fn :=
  { name := "proc_released_set", params := "struct proc *p", paramNames := ["p"], body := setS }

/-- The words' reads are assigned by their calls' texts. -/
def collFn : Fn :=
  { name := "proc_collectable", params := "struct proc *p", paramNames := ["p"], body := collS,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["cs", "rl"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/exitmark.lean by `lake build exitmark_gen`. Do
 * not edit. The Lean file holds the mark a group's last thread sets
 * once the group's mm, descriptors and filesystem context are put,
 * and wait4's test of it, as a program whose exit makes the three
 * puts before it calls proc_released_set and whose wait collects
 * only where proc_collectable answers so; the proofs that a group
 * marked has its puts made and a group collected is marked
 * (released_after, collect_follows_release); and the printer that
 * produced this text. That proc/proc.c's exit and wait4 are that
 * program is trusted. Both are called with proc_lock held. The words
 * are proc/exitmark_prims.h's.
 */
#include <stdint.h>
#include \"proc/exitmark_prims.h\"
"

end Proc.Exitmark

def main : IO Unit :=
  IO.print (Model.emit Proc.Exitmark.ctx Proc.Exitmark.header
    [Proc.Exitmark.setFn, Proc.Exitmark.collFn])
