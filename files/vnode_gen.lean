-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.vnode_inv

/-! The printer's entry point for files/vnode.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the module
that holds the theorems, so no C is emitted from a failed proof. -/

namespace Files.Vn
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "vcnt" ∨ g = "frefs" then s!"{i}->refs"
    else if g = "fv" then s!"{i}->v"
    else if g = "mroot" then s!"{i}->root"
    else if g = "mcov" then s!"{i}->covered"
    else s!"{g}[{i}]"
  prim    := fun p => p
  localType := fun x =>
    if x = "v" ∨ x = "x" ∨ x = "at" ∨ x = "root" ∨ x = "cur" ∨ x = "dir" ∨ x = "c" ∨ x = "w" ∨ x = "start"
      then "struct vnode *"
    else if x = "ws" then "struct path_walk"
    else if x = "f" ∨ x = "nf" then "struct file *"
    else if x = "m" ∨ x = "nm" then "struct mount *"
    else "uint64_t"
  wordType := fun w => if w = "fv" ∨ w = "mroot" ∨ w = "mcov" then "struct vnode *" else "uint64_t"
  indexType := fun w =>
    if w = "vcnt" then "struct vnode *"
    else if w = "frefs" ∨ w = "fv" then "struct file *"
    else if w = "mroot" ∨ w = "mcov" then "struct mount *"
    else "uint64_t"

def vnodeGetFn : Fn :=
  { name := "vnode_get", params := "struct vnode *v", paramNames := ["v"],
    body := vnodeGetS "v", retType := "struct vnode *", retVal := some (.var "v") }
def vnodePutFn : Fn :=
  { name := "vnode_put", params := "struct vnode *v", paramNames := ["v"], body := vnodePutS "v" }
def fileGetFn : Fn :=
  { name := "file_get", params := "struct file *f", paramNames := ["f"],
    body := fileGetS "f", retType := "struct file *", retVal := some (.var "f") }
def filePutFn : Fn :=
  { name := "file_put", params := "struct file *f", paramNames := ["f"], body := filePutS "f" }
def openFn : Fn :=
  { name := "file_open_vnode", params := "struct vnode *v, uint64_t flags, struct file **out",
    paramNames := ["v", "flags", "out"], body := openS, retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := ["nf", "r"] }
def fvGetFn : Fn :=
  { name := "file_vnode_get", params := "struct file *f", paramNames := ["f"],
    body := fvGetS, retType := "struct vnode *", retVal := some (.var "x") }
def mountFn : Fn :=
  { name := "mount_make",
    params := "const struct fs_type *fs, const void *source, uint64_t source_len, struct vnode *at, uint64_t *err",
    paramNames := ["fs", "source", "source_len", "at", "err"], body := mountS,
    retType := "struct mount *", retVal := some (.var "nm"), extraLocals := ["nm", "root", "r"] }
def mrootGetFn : Fn :=
  { name := "mount_root_get", params := "struct mount *m", paramNames := ["m"],
    body := mrootGetS, retType := "struct vnode *", retVal := some (.var "x") }
def mcovGetFn : Fn :=
  { name := "mount_covered_get", params := "struct mount *m", paramNames := ["m"],
    body := mcovGetS, retType := "struct vnode *", retVal := some (.var "x") }

def stepFn : Fn :=
  { name := "vfs_step",
    params := "struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out",
    paramNames := ["dir", "name", "len", "root", "out"], body := stepS,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["sk", "m", "c", "w", "r"] }
def walkFn : Fn :=
  { name := "vfs_walk",
    params := "struct vnode *start, struct vnode *root, const char *path, bool want_last, struct vnode **out, const char **name, uint64_t *namelen",
    paramNames := ["start", "root", "path", "want_last", "out", "name", "namelen"], body := walkS,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["wk", "ws", "w", "r", "nd"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/vnode.lean by `lake build vnode_gen`. Do not
 * edit. The Lean files hold the references to vnodes and to open
 * files: the get and the put of each, an open file's hold on its
 * vnode from the open to the last put, a mount's hold on its root
 * and on the vnode it covers, and the path walk's (vfs_step,
 * vfs_walk); the proofs (files/vnode_inv.lean: vnode_count,
 * freed_unnamed, named_live, mount_live, get_live, put_live,
 * lookup_holds, step_result, walk_result, file_count,
 * teardown_alone, fv_by_stake, mroot_for_good, and the same under
 * x86-TSO: every write here is a read-modify-write); and the printer
 * that produced this text. A file and a mount are made and freed by
 * files/vfs.c, a vnode by its filesystem; the calls through the
 * tables of operations, and what a path's text says, are
 * files/vnode_prims.h's.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/vnode_prims.h\"
"

end Files.Vn

def main : IO Unit :=
  IO.print (Model.emit Files.Vn.ctx Files.Vn.header
    [Files.Vn.vnodeGetFn, Files.Vn.vnodePutFn, Files.Vn.fileGetFn, Files.Vn.filePutFn, Files.Vn.openFn,
     Files.Vn.fvGetFn, Files.Vn.mountFn, Files.Vn.mrootGetFn, Files.Vn.mcovGetFn, Files.Vn.stepFn,
     Files.Vn.walkFn])
