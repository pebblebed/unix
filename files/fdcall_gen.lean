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
    retVal := some (.var "r"), extraLocals := ["f", "pa", "ok"] }

/-- sys_lseek: the shape with its own parameter names. -/
def lseekFn : Fn :=
  { fnOf lseekI with params := "uint64_t fd, uint64_t off, uint64_t whence",
                     paramNames := ["fd", "off", "whence"] }

/-- A call of the second shape, with its parameters; `f` is assigned
by the get's text. -/
def fnOf2 (i : Inst2) (params : String) (names : List String) : Fn :=
  { name := i.name, params := params, paramNames := names, body := shape2 i,
    retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := if i.pathOk then ["f"] else ["f", "pa"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fdcall.lean by `lake build fdcall_gen`. Do not
 * edit. The Lean file holds the descriptor calls' two shapes (get the
 * file, check it, use it under its position lock, put it; and get,
 * use, put), the proof of each instance's result, its one put and its
 * lock, and the printer that produced this text. The primitives are
 * files/fdcall_prims.h (files/calls.c) and files/rw_prims.h (the
 * emitted files/rw.c); the dispatcher calls these six by name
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
    [{ Files.FdCall.fnOf Files.FdCall.readI with
       params := "uint64_t fd, uint64_t p, uint64_t n, bool vector",
       paramNames := ["fd", "p", "n", "vector"] },
     Files.FdCall.fnOf Files.FdCall.writeI,
     Files.FdCall.fnOf Files.FdCall.getdentsI, Files.FdCall.lseekFn,
     Files.FdCall.fnOf2 Files.FdCall.fstatI "uint64_t fd" ["fd"],
     Files.FdCall.fnOf2 Files.FdCall.ioctlI "uint64_t fd, uint64_t req, uint64_t arg"
       ["fd", "req", "arg"],
     Files.FdCall.fnOf2 Files.FdCall.fstatfsI "uint64_t fd" ["fd"]])
