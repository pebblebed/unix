-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.opencall

/-! The generator for files/opencall.c: the printer's context and
files/opencall.lean's sys_openat. -/

namespace Files.OpenCall
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p
  localType := fun x =>
    if x = "t" then "struct fdtable *"
    else if x = "v" then "struct vnode *"
    else if x = "f" then "struct file *"
    else "uint64_t"

/-- sys_openat as the dispatcher calls it (syscall/dispatch_prims.h).
`t`, `r`, `ok` and `f` are assigned by the calls' texts. -/
def openFn : Fn :=
  { name := "sys_openat", params := "uint64_t dirfd, uint64_t flags, uint64_t mode",
    paramNames := ["dirfd", "flags", "mode"], body := openS, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := ["t", "v", "r", "ok", "f"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/opencall.lean by `lake build opencall_gen`. Do
 * not edit. The Lean file holds sys_openat (resolve the path to a
 * vnode, or have its directory's filesystem make the file; refuse a
 * create on a filesystem that makes nothing, an exclusive create of
 * a name that was there, a directory that is not one and a truncate
 * of a read-only file or of a directory; open a file over the vnode,
 * put the vnode, install the file or put it), the proof of its
 * result, of the vnode's one put and of the file's one end, the slot
 * or the put, and the printer that produced this text. The
 * primitives are files/fdtab_prims.h's fd_table
 * and files/opencall_prims.h's (files/calls.c), files/vfs.h's (emitted,
 * files/vnode.c) and files/fd.h's fd_install (emitted, files/fd.c);
 * the dispatcher calls sys_openat by name (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/fd.h\"
#include \"files/fdtab_prims.h\"
#include \"files/vncall_prims.h\"
#include \"files/opencall_prims.h\"
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
"

end Files.OpenCall

def main : IO Unit :=
  IO.print (Model.emit Files.OpenCall.ctx Files.OpenCall.header [Files.OpenCall.openFn])
