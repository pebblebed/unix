-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import proc.exec_stack

/-! The printer's entry point for proc/exec_stack.c, kept apart from
the proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Proc.ExecStack
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p
  localType := fun x =>
    if x = "sb" then "struct stack_build *" else if x = "b" then "struct exec_buf *" else "uint64_t"

/-- The stack: the build record (the load and the stack's frames), the
exec buffer with the strings, and the two counts. The calls' texts
assign their results. -/
def buildFn : Fn :=
  { name := "exec_stack_build",
    params := "struct stack_build *sb, struct exec_buf *b, uint64_t argc, uint64_t envc",
    paramNames := ["sb", "b", "argc", "envc"], body := stackBuild, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := ["ok", "n", "w"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/exec_stack.lean by `lake build exec_stack_gen`.
 * Do not edit. The Lean file holds the initial stack's layout, the
 * proofs that the counts and sizes are checked before any copy, that
 * no arithmetic wraps (no_wrap) and that every write lies inside the
 * stack's mapping with the vectors below the strings (put_within,
 * random_within, word_within, auxv_within, done_rsp), and the printer
 * that produced this text. The primitives are
 * proc/exec_stack_prims.h (proc/exec.c).
 */
#include <stdint.h>
#include \"proc/exec_stack_prims.h\"
"

end Proc.ExecStack

def main : IO Unit :=
  IO.print (Model.emit Proc.ExecStack.ctx Proc.ExecStack.header [Proc.ExecStack.buildFn])
