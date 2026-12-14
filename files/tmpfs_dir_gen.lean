-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.tmpfs_dir_thm
import files.tmpfs_dir_rename_check

/-! The printer's entry point for files/tmpfs_dir.c, kept apart from
the proof modules (HACKING.md, "Build times"). It imports
files/tmpfs_dir_thm.lean, and so the invariant and its step theorem:
no C is emitted from a failed proof.

What is emitted is files/tmpfs_dir.lean's eight operations with the
adaptive lock's calls as their text, a call's body never printed
(the proofs are of the lock's specification,
concurrency/adaptive_spec.lean, and so are the bodies passed here:
this module imports nothing of the real lock), not its `test`. A record is `e` in the model, a number, and `struct tmpfs_ent
*` in the C; a directory `struct tmpfs_dir *`, a node `struct vnode
*`. No word is plain: each is loaded by an atomic load and written by
an exchange. The name `nm` of the model is the C's `name` and `len`,
which only the two primitives' texts read. -/

namespace Files.TmpfsDir
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "dhead" then s!"tmpfs_nd({i})->dir.head"
    else if g = "dnextc" then s!"tmpfs_nd({i})->dir.nextc"
    else if g = "dstate" then s!"tmpfs_nd({i})->state"
    else if g = "parent" then s!"tmpfs_nd({i})->parent"
    else if g = "mounted" then s!"tmpfs_nd({i})->v.mounted"
    else if g = "enext" then s!"{i}->next"
    else if g = "enode" then s!"{i}->node"
    else if g = "ecookie" then s!"{i}->cookie"
    else if g = "nlink" then s!"{i}->nlink"
    else if g = "vcnt" then s!"{i}->refs"
    else s!"{g}[{i}]"
  prim    := fun p => p
  localType := fun x =>
    if x = "e" ∨ x = "cur" ∨ x = "prev" ∨ x = "nx" ∨ x = "best" ∨ x = "removed" then "struct tmpfs_ent *"
    else if x = "sd" ∨ x = "dd" ∨ x = "stop" ∨ x = "q" ∨ x = "drop" ∨ x = "moved" then "struct vnode *"
    else if x = "d" ∨ x = "x" ∨ x = "x2" ∨ x = "nd" ∨ x = "vx" ∨ x = "p" then "struct vnode *"
    else "uint64_t"
  wordType := fun w =>
    if w = "dhead" ∨ w = "enext" then "struct tmpfs_ent *"
    else if w = "enode" ∨ w = "parent" then "struct vnode *"
    else "uint64_t"
  indexType := fun w =>
    if w = "dhead" ∨ w = "dnextc" ∨ w = "dstate" ∨ w = "parent" ∨ w = "nlink" ∨ w = "vcnt" ∨ w = "mounted" then "struct vnode *"
    else "struct tmpfs_ent *"

def lookupFn : Fn :=
  { name := "tmpfs_dir_lookup",
    params := "struct tmpfs *tf, struct vnode *d, const char *name, uint64_t len",
    paramNames := ["tf", "d", "name", "len"],
    body := lookupS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "struct vnode *", retVal := some (.var "x"), extraLocals := ["ok"] }
def insertFn : Fn :=
  { name := "tmpfs_dir_insert",
    params := "struct tmpfs *tf, struct vnode *d, struct tmpfs_ent *e, struct vnode *x, uint64_t kd, uint64_t nw, const char *name, uint64_t len, uint64_t *err",
    paramNames := ["tf", "d", "e", "x", "kd", "nw", "name", "len", "err"],
    body := insertS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "struct vnode *", retVal := some (.var "x2"), extraLocals := ["ok"] }
def removeFn : Fn :=
  { name := "tmpfs_dir_remove",
    params := "struct tmpfs *tf, struct vnode *d, uint64_t wd, const char *name, uint64_t len, uint64_t *err",
    paramNames := ["tf", "d", "wd", "name", "len", "err"],
    body := removeS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "struct tmpfs_ent *", retVal := some (.var "cur"), extraLocals := ["ok"] }
def renameFn : Fn :=
  { name := "tmpfs_dir_rename",
    params := "struct tmpfs *tf, struct vnode *sd, const char *sn, uint64_t sl, struct vnode *dd, const char *dn, uint64_t dl, uint64_t noreplace, uint64_t slash",
    paramNames := ["tf", "sd", "sn", "sl", "dd", "dn", "dl", "noreplace", "slash"],
    body := Rename.body, retType := "uint64_t", retVal := some (.var "er") }
def nextFn : Fn :=
  { name := "tmpfs_dir_next",
    params := "struct tmpfs *tf, struct vnode *d, uint64_t pos, struct kdirent *out",
    paramNames := ["tf", "d", "pos", "out"],
    body := nextS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "bc") }
def rootFn : Fn :=
  { name := "tmpfs_dir_root",
    params := "struct tmpfs *tf, struct vnode *x",
    paramNames := ["tf", "x"],
    body := rootS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease }
def parentFn : Fn :=
  { name := "tmpfs_dir_parent",
    params := "struct tmpfs *tf, struct vnode *x",
    paramNames := ["tf", "x"],
    body := parentS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "struct vnode *", retVal := some (.var "p") }
def orphanFn : Fn :=
  { name := "tmpfs_dir_orphan",
    params := "struct tmpfs *tf, struct vnode *x",
    paramNames := ["tf", "x"],
    body := orphanS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "struct vnode *", retVal := some (.var "p") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/tmpfs_dir.lean by `lake build tmpfs_dir_gen`.
 * Do not edit. The Lean files hold a tmpfs directory's eight
 * operations, each one section of the tmpfs's name lock: a name
 * looked up, with the reference taken inside the section; a record
 * put at the list's head under a name no record has, with the name's
 * reference to its node; a name's record taken out of the list and
 * its reference put through tmpfs_unlinked after the release (the
 * wrapper sets the exact removed node's ctime, outside the model);
 * the record of the greatest cookie below a position; the root,
 * parent and orphan; rename (tmpfs_dir_rename.lean, locked_safe
 * in tmpfs_dir_rename_check); the proofs (tmpfs_dir_inv, tmpfs_dir_step,
 * tmpfs_dir_thm: name_mutex, dir_list, vnode_count, named_live,
 * get_live, lookup_sees, insert_sees, link_unnamed, remove_sees,
 * link_count, record_once, freed_unnamed, and tmpfs_dir_tso, the same under
 * x86-TSO: the program has no plain store) and the printer that
 * produced this text. The lock is the adaptive lock through its
 * specification (concurrency/adaptive_spec.lean); a name's bytes,
 * a record's report and the records' storage are files/tmpfs.c's
 * (files/tmpfs_prims.h), trusted.
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/tmpfs.h\"
#include \"files/tmpfs_prims.h\"
"

end Files.TmpfsDir

def main : IO Unit :=
  IO.print (Model.emit Files.TmpfsDir.ctx Files.TmpfsDir.header
    [Files.TmpfsDir.lookupFn, Files.TmpfsDir.insertFn, Files.TmpfsDir.removeFn, Files.TmpfsDir.nextFn,
     Files.TmpfsDir.rootFn, Files.TmpfsDir.parentFn, Files.TmpfsDir.orphanFn,
     Files.TmpfsDir.renameFn])
