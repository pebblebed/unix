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
  localType := fun x =>
    if x = "v" then "struct vnode *" else if x = "f" then "struct file *" else "uint64_t"

/-- A vnode call of the shape: its C parameters, the result in `r`.
`v`, `r` and `ok` are assigned by the calls' texts (`r` through the
get's `&r` and by the use). -/
def fnOf (i : Inst) (params : String) (paramNames : List String) : Fn :=
  { name := i.name, params := params, paramNames := paramNames, body := shape i,
    retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := (if i.pre.isSome then ["ok"] else []) ++ ["v", "r"] }

/-- stat and faccessat can hold either a file or a vnode. -/
def atFn (i : AtCall) (params : String) (paramNames : List String) : Fn :=
  { name := i.inst.name, params := params, paramNames := paramNames, body := atS i,
    retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := ["ok", "e", "a", "f", "v", "r"] }

/-- sys_readlinkat: the empty path first, else get, use, put; `e`, `f`,
`v` and `r` assigned by the calls' texts. -/
def readlinkFn : Fn :=
  { name := "sys_readlinkat", params := "uint64_t dirfd", paramNames := ["dirfd"],
    body := readlinkS, retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := ["e", "f", "v", "r"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/vncall.lean by `lake build vncall_gen`. Do not
 * edit. The Lean file holds the vnode calls' shape (a check of the
 * arguments, get the file or vnode, use it, put it), the
 * proof of each instance's result and its one put, and the printer
 * that produced this text. The primitives are files/vncall_prims.h
 * and files/fdcall_prims.h, files/resolve_prims.h's path tests and
 * fd_file (files/calls.c) and files/vfs.h's file_vnode_get, file_put
 * and vnode_put (the emitted files/vnode.c); the dispatcher calls
 * these by name (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/vncall_prims.h\"
#include \"files/fdcall_prims.h\"
#include \"files/resolve_prims.h\"
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
"

end Files.VnCall

def main : IO Unit :=
  IO.print (Model.emit Files.VnCall.ctx Files.VnCall.header
    [Files.VnCall.atFn Files.VnCall.statAt "uint64_t dirfd, uint64_t atflags" ["dirfd", "atflags"],
     Files.VnCall.atFn Files.VnCall.accessAt "uint64_t dirfd, uint64_t mode, uint64_t atflags"
       ["dirfd", "mode", "atflags"],
     Files.VnCall.readlinkFn,
     Files.VnCall.fnOf Files.VnCall.statfsI "uint64_t dirfd" ["dirfd"]])
