-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.resolve

/-! The generator for files/resolve.c: the printer's context and the
two `Fn`s of files/resolve.lean, start_dir and resolve. -/

namespace Files.Resolve
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p
  localType := fun x =>
    if x = "v" ∨ x = "start" then "struct vnode *"
    else if x = "f" then "struct file *" else "uint64_t"

/-- start_dir: `f`, `v` and `d` are assigned by the calls' texts, and
`*start` by its own. -/
def startDirFn : Fn :=
  { name := "start_dir", params := "uint64_t dirfd, struct vnode **start",
    paramNames := ["dirfd", "start"], body := startDirS, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := ["f", "v", "d"] }

/-- resolve: `start` (through start_dir's `&start`), `e`, `a`, `b`, `f`
and `v` are assigned by the calls' texts, `*out` by its own and
vfs_lookup's. -/
def resolveFn : Fn :=
  { name := "resolve", params := "uint64_t dirfd, uint64_t atflags, struct vnode **out",
    paramNames := ["dirfd", "atflags", "out"], body := resolveS, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := ["start", "e", "a", "b", "f", "v"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/resolve.lean by `lake build resolve_gen`. Do not
 * edit. The Lean file holds the path calls' get (start_dir: the
 * directory a dirfd names; resolve: the path buffer against it), the
 * proof of each one's result and of its references (the file got put
 * once; the start vnode handed out or put, one of the two), and the
 * printer that produced this text. The primitives are
 * files/resolve_prims.h (files/calls.c, files/vfs.c) and files/vfs.h's
 * file_put and vnode_put (the emitted files/vnode.c); calls.c calls
 * resolve (files/resolve_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/resolve_prims.h\"
#include \"syscall/syscall.h\"
"

end Files.Resolve

def main : IO Unit :=
  IO.print (Model.emit Files.Resolve.ctx Files.Resolve.header
    [Files.Resolve.startDirFn, Files.Resolve.resolveFn])
