-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.fcntl

/-! The generator for files/fcntl.c: the printer's context and the one
`Fn` of files/fcntl.lean. -/

namespace Files.Fcntl
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p
  localType := fun x =>
    if x = "f" then "struct file *" else if x = "t" then "struct fdtable *" else "uint64_t"

/-- sys_fcntl: the result in `r`; `t`, `f`, `pa` and `r` are assigned
by the calls' texts. -/
def fn : Fn :=
  { name := "sys_fcntl", params := "uint64_t fd, uint64_t cmd, uint64_t arg",
    paramNames := ["fd", "cmd", "arg"], body := fcntlS, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := ["t", "f", "pa", "r"] }

def lockFn : Fn :=
  { name := "sys_fcntl_lock", params := "uint64_t fd, uint64_t cmd",
    paramNames := ["fd", "cmd"], body := lockS, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := ["t", "f", "pa", "r"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fcntl.lean by `lake build fcntl_gen`. Do not
 * edit. The Lean file holds sys_fcntl (a dispatch on the request into
 * six arms: the two dups, the close-on-exec flag's read and store,
 * the status flags' read and store), the proof of each arm's result
 * and of the references it gets, puts and hands to a slot, and the
 * separate record lock entry after copy-in (lock_tr).
 * The primitives are
 * files/fcntl_prims.h and files/fdtab_prims.h (files/calls.c),
 * files/fd.h (the emitted files/fd.c) and files/vfs.h's file_put; the
 * dispatcher calls sys_fcntl by name (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/fd.h\"
#include \"files/fdtab_prims.h\"
#include \"files/fdcall_prims.h\"
#include \"files/fcntl_prims.h\"
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
"

end Files.Fcntl

def main : IO Unit :=
  IO.print (Model.emit Files.Fcntl.ctx Files.Fcntl.header [Files.Fcntl.fn, Files.Fcntl.lockFn])
