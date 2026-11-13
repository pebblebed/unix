-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.fdtab

/-! The generator for files/fdtab.c: the printer's context and one
`Fn` per call of files/fdtab.lean. -/

namespace Files.FdTab
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p
  localType := fun x =>
    if x = "f" then "struct file *" else if x = "t" then "struct fdtable *" else "uint64_t"

/-- A call on the table: the result in `r`; `t`, `f` and `r` are
assigned by the calls' texts. -/
def fnOf (name params : String) (ps : List String) (s : Stmt) (fs : List String) : Fn :=
  { name := name, params := params, paramNames := ps, body := s, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := fs }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fdtab.lean by `lake build fdtab_gen`. Do not
 * edit. The Lean file holds the calls on the descriptor table (close,
 * dup, dup2, dup3), the proof of each one's result and of the
 * references it gets, puts and hands to a slot, and the printer that
 * produced this text. The primitives are files/fdtab_prims.h
 * (files/calls.c), files/fd.h (the emitted files/fd.c) and
 * files/vfs.h's file_put; the dispatcher calls these four by name
 * (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/fd.h\"
#include \"files/fdtab_prims.h\"
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
"

end Files.FdTab

open Files.FdTab in
def main : IO Unit :=
  IO.print (Model.emit ctx header
    [fnOf "sys_close" "uint64_t fd" ["fd"] closeS ["t", "r"],
     fnOf "sys_dup" "uint64_t fd" ["fd"] dupS ["t", "f", "r"],
     fnOf "sys_dup2" "uint64_t oldfd, uint64_t newfd" ["oldfd", "newfd"] dup2S ["t", "f", "r"],
     fnOf "sys_dup3" "uint64_t oldfd, uint64_t newfd, uint64_t flags" ["oldfd", "newfd", "flags"]
       dup3S ["t", "r"]])
