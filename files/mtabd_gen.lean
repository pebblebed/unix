-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.mtabd_thm

/-! The printer's entry point for files/mtabd.c, kept apart from the
proof modules (HACKING.md, "Build times"). It imports
files/mtabd_thm.lean, and so the invariant and its step theorem: no C
is emitted from a failed proof.

What is emitted is files/mtabd.lean's four operations with the
adaptive lock's calls as their text, a call's body never printed
(the proofs are of the lock's specification,
concurrency/adaptive_spec.lean, and so are the bodies passed here:
this module imports nothing of the real lock), not its `test`. A record is `m` in the model, a number, and `struct mount *`
in the C, and a vnode likewise; a record's words are `m->root` and
`m->covered`, a vnode's `v->mnt` and `v->mounted`. No word but `mnt`,
which nothing writes after the vnode is made, is plain: each is
loaded by an atomic load and written by an exchange. -/

namespace Files.Mtabd
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "vmnt" then s!"{i}->mnt"
    else if g = "mroot" then s!"{i}->root"
    else if g = "mcov" then s!"{i}->covered"
    else if g = "vcovd" then s!"{i}->mounted"
    else s!"{g}[{i}]"
  prim    := fun p => p
  plain   := fun w => w = "vmnt"
  localType := fun x =>
    if x = "m" ∨ x = "mm" then "struct mount *"
    else if x = "r" ∨ x = "f" ∨ x = "b" then "uint64_t"
    else "struct vnode *"
  wordType := fun w => if w = "vmnt" then "struct mount *" else if w = "vcovd" then "uint64_t" else "struct vnode *"
  indexType := fun w => if w = "vmnt" ∨ w = "vcovd" then "struct vnode *" else "struct mount *"

def downFn : Fn :=
  { name := "mount_down", params := "struct mount *m, struct vnode *w", paramNames := ["m", "w"],
    body := downS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "struct vnode *", retVal := some (.var "x") }
def upFn : Fn :=
  { name := "mount_up", params := "struct mount *m, struct vnode *dir", paramNames := ["m", "dir"],
    body := upS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "struct vnode *", retVal := some (.var "x") }
def addFn : Fn :=
  { name := "mount_add", params := "struct mount *m, struct vnode *at, struct vnode *root",
    paramNames := ["m", "at", "root"],
    body := addS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "r") }
def removeFn : Fn :=
  { name := "mount_remove", params := "struct mount *m, struct vnode *root", paramNames := ["m", "root"],
    body := removeS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["b"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/mtabd.lean by `lake build mtabd_gen`. Do not
 * edit. The Lean files hold the mount table's four operations after
 * boot: a walk's crossing of a mount down and up, each taking its
 * reference under the mount lock; a claimed record's publication and
 * a mount's unpublication; the proofs (mtabd_inv, mtabd_step,
 * mtabd_thm: mount_mutex, the table's structure at every instant,
 * vnode_count, root_live, covered_live, get_live, down_sees, up_sees,
 * no_leak, and mtabd_tso, the same under x86-TSO: the program has no
 * plain store) and the printer that produced this text. The lock is
 * the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); mount_busy, the lock and the
 * records' storage are files/vfs.c's (files/mtab_prims.h), trusted.
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/vnode_prims.h\"
#include \"files/mtab_prims.h\"
#include \"syscall/syscall.h\"
"

end Files.Mtabd

def main : IO Unit :=
  IO.print (Model.emit Files.Mtabd.ctx Files.Mtabd.header
    [Files.Mtabd.downFn, Files.Mtabd.upFn, Files.Mtabd.addFn, Files.Mtabd.removeFn])
