-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import proc.sigmask

/-! The printer's entry point for proc/sigmask.c, kept apart from the
proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Proc.Sigmask
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p

/-- The calls' texts assign their results (`old`, `set`, `rs`, `m`). -/
def cleanFn : Fn :=
  { name := "sigmask_clean", params := "uint64_t set", paramNames := ["set"], body := cleanS,
    retType := "uint64_t", retVal := some (.var "m") }
def setFn : Fn :=
  { name := "sigmask_set", params := "struct thread *t, uint64_t set", paramNames := ["t", "set"],
    body := setS, extraLocals := ["m"] }
def blockFn : Fn :=
  { name := "sigmask_block", params := "struct thread *t, uint64_t amask, uint64_t flags, uint64_t sig",
    paramNames := ["t", "amask", "flags", "sig"],
    body := blockS, extraLocals := ["nd", "add", "old", "set", "m"] }
def howFn : Fn :=
  { name := "sigmask_how", params := "struct thread *t, uint64_t how, uint64_t set",
    paramNames := ["t", "how", "set"], body := howS, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := ["old", "m"] }
def waitFn : Fn :=
  { name := "sigmask_wait", params := "struct thread *t, uint64_t set", paramNames := ["t", "set"],
    body := waitS, extraLocals := ["old", "m"] }
def resumeFn : Fn :=
  { name := "sigmask_resume", params := "struct thread *t", paramNames := ["t"],
    body := resumeS, extraLocals := ["rs", "set", "m"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/sigmask.lean by `lake build sigmask_gen`. Do
 * not edit. The Lean file holds every write of a thread's signal
 * mask, the proof that no value written has SIGKILL's bit or
 * SIGSTOP's and that it is otherwise the set asked for (put_clean,
 * put_rest), and the printer that produced this text.
 * (x) % (2 * B) - (x) % (B) is x & B. The primitives are
 * proc/sigmask_prims.h.
 */
#include <stdint.h>
#include \"proc/sigmask_prims.h\"
"

end Proc.Sigmask

def main : IO Unit :=
  IO.print (Model.emit Proc.Sigmask.ctx Proc.Sigmask.header
    [Proc.Sigmask.cleanFn, Proc.Sigmask.setFn, Proc.Sigmask.blockFn, Proc.Sigmask.howFn,
     Proc.Sigmask.waitFn, Proc.Sigmask.resumeFn])
