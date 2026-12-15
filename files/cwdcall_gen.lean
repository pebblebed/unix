-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.cwdcall

/-! The generator for files/cwdcall.c: the printer's context and the
two `Fn`s of files/cwdcall.lean. -/

namespace Files.CwdCall
open Model

/-- The one word the programs store to is `len`, the caller's word
through the pointer: `*len`, a plain store (no other CPU reads it). -/
def ctx : Ctx where
  global := fun g => if g = "len" then "*len" else g
  prim   := fun p => p
  plain  := fun g => g = "len"
  localType := fun x =>
    if x = "fs" then "struct fscontext *"
    else if x = "cwd" ∨ x = "v" then "struct vnode *"
    else "uint64_t"

/-- sys_getcwd: the bound and the length's word, the result in `r`.
`fs` and `cwd` are assigned by the calls' texts. -/
def getcwdFn : Fn :=
  { name := "sys_getcwd", params := "uint64_t n, uint64_t *len", paramNames := ["n", "len"],
    body := getcwdS, retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := ["fs", "cwd"] }

/-- sys_chdir: over the path buffer, the result in `r`. `fs`, `v` and
`ok` are assigned by the calls' texts. -/
def chdirFn : Fn :=
  { name := "sys_chdir", params := "void", body := chdirS, retType := "uint64_t",
    retVal := some (.var "r"), extraLocals := ["fs", "v", "ok"] }

def fchdirFn : Fn :=
  { chdirFn with name := "sys_fchdir", params := "uint64_t fd", paramNames := ["fd"], body := fchdirS }

def chrootFn : Fn := { chdirFn with name := "sys_chroot", body := chrootS }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/cwdcall.lean by `lake build cwdcall_gen`. Do not
 * edit. The Lean file holds the directory calls
 * (getcwd: get the cwd, take its path, put it; chdir: look the path
 * up, then hand the vnode to the context or put it), the proof of
 * each one's result, its words and its references, and the printer
 * that produced this text. The primitives are files/cwdcall_prims.h
 * (files/calls.c), files/vfs.h, files/fd.h and files/pack_prims.h;
 * the dispatcher calls these by name (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/fd.h\"
#include \"files/pack_prims.h\"
#include \"files/cwdcall_prims.h\"
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
"

end Files.CwdCall

def main : IO Unit :=
  IO.print (Model.emit Files.CwdCall.ctx Files.CwdCall.header
    [Files.CwdCall.getcwdFn, Files.CwdCall.chdirFn, Files.CwdCall.fchdirFn, Files.CwdCall.chrootFn])
