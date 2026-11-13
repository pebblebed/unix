-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.vncall

/-! The generator for files/vncall.c: the printer's context and one
`Fn` per instance of files/vncall.lean's shape. -/

namespace Files.VnCall
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p
  localType := fun x => if x = "v" then "struct vnode *" else "uint64_t"

/-- A vnode call of the shape: its C parameters, the result in `r`.
`v`, `r` and `ok` are assigned by the calls' texts (`r` through the
get's `&r` and by the use). -/
def fnOf (i : Inst) (params : String) (paramNames : List String) : Fn :=
  { name := i.name, params := params, paramNames := paramNames, body := shape i,
    retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := (if i.pre.isSome then ["ok"] else []) ++ ["v", "r"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/vncall.lean by `lake build vncall_gen`. Do not
 * edit. The Lean file holds the vnode calls' shape (a check of the
 * arguments if any, get the vnode a path names, use it, put it), the
 * proof of each instance's result and its one put, and the printer
 * that produced this text. The primitives are files/vncall_prims.h
 * (files/calls.c) and files/vfs.h's vnode_put (the emitted
 * files/vnode.c); the dispatcher calls these three by name
 * (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/vncall_prims.h\"
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
"

end Files.VnCall

def main : IO Unit :=
  IO.print (Model.emit Files.VnCall.ctx Files.VnCall.header
    [Files.VnCall.fnOf Files.VnCall.statI "uint64_t dirfd, uint64_t atflags" ["dirfd", "atflags"],
     Files.VnCall.fnOf Files.VnCall.accessI "uint64_t dirfd, uint64_t mode, uint64_t atflags"
       ["dirfd", "mode", "atflags"],
     Files.VnCall.fnOf Files.VnCall.readlinkI "uint64_t dirfd" ["dirfd"]])
