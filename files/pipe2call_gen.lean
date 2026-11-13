-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.pipe2call

/-! The generator for files/pipe2call.c: the printer's context and the
one `Fn`, sys_pipe2, of files/pipe2call.lean's program. -/

namespace Files.Pipe2Call
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p
  localType := fun x =>
    if x = "t" then "struct fdtable *"
    else if x = "rd" ∨ x = "wr" then "struct file *"
    else "uint64_t"

/-- sys_pipe2(flags), the result in `r`. `t`, `ok`, `rd`, `wr`, `a`
and `b` are assigned by the calls' texts (`rd` and `wr` through
pipe_create's `&rd`, `&wr`). -/
def fn : Fn :=
  { name := "sys_pipe2", params := "uint64_t flags", paramNames := ["flags"], body := shape,
    retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := ["t", "ok", "rd", "wr", "a", "b", "r"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pipe2call.lean by `lake build pipe2call_gen`. Do
 * not edit. The Lean file holds sys_pipe2 (the table, the flags, the
 * two files made, each installed or put, the first slot closed again
 * when the second install fails), the proof of its result on each way
 * out and that each file made is a slot's or put, exactly once, and
 * the printer that produced this text. The primitives are
 * files/fdtab_prims.h and files/pipe2call_prims.h (files/calls.c),
 * files/pipe.h's pipe_create
 * (files/pipe_alloc.c), files/fd.h's fd_install and fd_close (the
 * emitted files/fd.c) and files/vfs.h's file_put (the emitted
 * files/vnode.c); the dispatcher calls sys_pipe2 by name
 * (syscall/dispatch_prims.h).
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/fd.h\"
#include \"files/pipe.h\"
#include \"files/fdtab_prims.h\"
#include \"files/pipe2call_prims.h\"
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
"

end Files.Pipe2Call

def main : IO Unit :=
  IO.print (Model.emit Files.Pipe2Call.ctx Files.Pipe2Call.header [Files.Pipe2Call.fn])
