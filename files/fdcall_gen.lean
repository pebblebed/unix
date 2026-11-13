-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.fdcall

/-! The generator for files/fdcall.c: the printer's context and one
`Fn` per instance of files/fdcall.lean's shape. -/

namespace Files.FdCall
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p
  localType := fun x => if x = "f" then "struct file *" else "uint64_t"

/-- A descriptor call of the shape: the descriptor and the user range,
the result in `r`. `f` and `ok` are assigned by the calls' texts. -/
def fnOf (i : Inst) : Fn :=
  { name := i.name, params := "uint64_t fd, uint64_t p, uint64_t n",
    paramNames := ["fd", "p", "n"], body := shape i, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := ["f", "ok"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fdcall.lean by `lake build fdcall_gen`. Do not
 * edit. The Lean file holds the descriptor calls' shape (get the
 * file, check its mode, use it under its position lock, put it), the
 * proof of each instance's result, its one put and its lock, and the
 * printer that produced this text. The primitives are
 * files/fdcall_prims.h (files/calls.c) and files/rw_prims.h (the
 * emitted files/rw.c); the dispatcher calls these three by name
 * (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/fdcall_prims.h\"
#include \"files/rw_prims.h\"
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
"

end Files.FdCall

def main : IO Unit :=
  IO.print (Model.emit Files.FdCall.ctx Files.FdCall.header
    [Files.FdCall.fnOf Files.FdCall.readI, Files.FdCall.fnOf Files.FdCall.writeI,
     Files.FdCall.fnOf Files.FdCall.getdentsI])
