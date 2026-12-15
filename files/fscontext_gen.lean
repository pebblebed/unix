-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.fscontext_inv
import files.fscontext_set
import files.fscontext_umask

/-! The printer's entry point for files/fscontext.c, kept apart from
the proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the modules
that hold the theorems, so no C is emitted from a failed proof. -/

namespace Files.Fsc
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

/-- A context's vnode word, `c * 2` or `c * 2 + 1` in the model, is
the context's `root` or `cwd` field in C. -/
def slotC (name : String) : Expr → Option String
  | .add (.mul (.var t) _) (.lit j) =>
      if name = "slot" then some (if j = 0 then s!"{t}->root" else s!"{t}->cwd")
      else none
  | _ => none

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "refs" then s!"{i}->refs" else if g = "umask" then s!"{i}->umask" else s!"{g}[{i}]"
  indexedE := slotC
  prim    := fun p => s!"{p}()"
  localType := fun x =>
    if x = "fc" ∨ x = "src" ∨ x = "nt" then "struct fscontext *"
    else if x = "f" ∨ x = "root" ∨ x = "nv" then "struct vnode *"
    else "uint64_t"
  wordType := fun x => if x = "slot" then "struct vnode *" else "uint64_t"
  indexType := fun x => if x = "refs" ∨ x = "umask" then "struct fscontext *" else "uint64_t"

def newFn : Fn :=
  { name := "fscontext_new", params := "struct vnode *root", paramNames := ["root"],
    body := new, retType := "struct fscontext *", retVal := some (.var "nt"),
    extraLocals := ["nt"] }
def copyFn : Fn :=
  { name := "fscontext_copy", params := "struct fscontext *src", paramNames := ["src"],
    body := copy absAcquire absRelease, retType := "struct fscontext *", retVal := some (.var "nt"),
    extraLocals := ["nt"] }
def getFn : Fn :=
  { name := "fscontext_get", params := "struct fscontext *fc", paramNames := ["fc"],
    body := get, retType := "struct fscontext *", retVal := some (.var "fc") }
def putFn : Fn :=
  { name := "fscontext_put", params := "struct fscontext *fc", paramNames := ["fc"], body := put }
def cwdFn : Fn :=
  { name := "fscontext_cwd", params := "struct fscontext *fc", paramNames := ["fc"],
    body := cwd absAcquire absRelease, retType := "struct vnode *", retVal := some (.var "f") }
def rootFn : Fn :=
  { name := "fscontext_root", params := "struct fscontext *fc", paramNames := ["fc"],
    body := root absAcquire absRelease, retType := "struct vnode *", retVal := some (.var "f") }
def setRootFn : Fn :=
  { name := "fscontext_set_root", params := "struct fscontext *fc, struct vnode *nv",
    paramNames := ["fc", "nv"], body := setRoot absAcquire absRelease }

def setCwdFn : Fn :=
  { name := "fscontext_set_cwd", params := "struct fscontext *fc, struct vnode *nv",
    paramNames := ["fc", "nv"], body := setCwd absAcquire absRelease }

def umaskFn : Fn :=
  { name := "fscontext_umask", params := "struct fscontext *fc, uint64_t mask", paramNames := ["fc", "mask"],
    body := umaskS, retType := "uint64_t", retVal := some (.var "e") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fscontext.lean by `lake build fscontext_gen`.
 * Do not edit. The Lean files hold the filesystem contexts'
 * operations, the proofs (files/fscontext_inv.lean: vnode_count,
 * freed_unnamed, named_live, get_live, never_null, context_count,
 * teardown_alone; files/fscontext_tso.lean: the same under x86-TSO;
 * files/fscontext_umask.lean: the umask's exchange keeps the invariant)
 * and the printer that produced this text. The lock is the adaptive
 * lock through its specification (concurrency/adaptive_spec.lean); a
 * vnode's count moves by vfs.c's vnode_get and vnode_put; a context
 * is made and freed by files/fscontext_alloc.c.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/fd.h\"
#include \"files/vfs.h\"
#include \"concurrency/adaptive.h\"
"

end Files.Fsc

def main : IO Unit :=
  IO.print (Model.emit Files.Fsc.ctx Files.Fsc.header
    [Files.Fsc.newFn, Files.Fsc.copyFn, Files.Fsc.getFn, Files.Fsc.putFn, Files.Fsc.cwdFn,
     Files.Fsc.rootFn, Files.Fsc.setRootFn, Files.Fsc.setCwdFn, Files.Fsc.umaskFn])
