-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.fdg_tso

/-! The printer's entry point for files/fd.c, kept apart from the proof
modules so that an edit to model/Print.lean rebuilds the generators
alone (HACKING.md, "Build times"). It imports the module that holds the
theorems, so no C is emitted from a failed proof. The text is
files/fdg.lean's, the table that grows (PLAN.md, c26 and c26b), with
the storages' words (`true`): the operations of `progC`, whose
invariant, refinement and x86-TSO theorems files/fdg_tso.lean and
what it imports hold. A call of the lock prints its text and never
its body, so the bodies passed here are the abstract ones. -/

namespace Files.FdGen
open Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

/-- A storage's slot, flag or mark, `x * FD_MAX + i` in the model with
`x` the storage, is the field of the storage's `i`th entry in C (the
stride FD_MAX exceeds every index, which the program checks below the
table's size before it reaches the word; a storage is a pointer to
its entries, files/fd.h). -/
def slotC (name : String) : Expr → Option String
  | .add (.mul (.var x) _) (.var i) =>
      if name = "pslot" then some s!"{x}[{i}].file"
      else if name = "pclx" then some s!"{x}[{i}].cloexec"
      else if name = "prsv" then some s!"{x}[{i}].reserved"
      else none
  | _ => none

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "refs" then s!"{i}->refs" else if g = "stor" then s!"{i}->slots"
    else if g = "cap" then s!"{i}->size" else s!"{g}[{i}]"
  indexedE := slotC
  prim    := fun p => s!"{p}()"
  localType := fun x =>
    if x = "fdt" ∨ x = "src" ∨ x = "nt" then "struct fdtable *"
    else if x = "f" ∨ x = "s" ∨ x = "of" ∨ x = "gf" then "struct file *"
    else if x = "sl" ∨ x = "ns" ∨ x = "os" ∨ x = "nsl" then "struct fdslot *"
    else "uint64_t"
  wordType := fun x =>
    if x = "pslot" then "struct file *" else if x = "pclx" ∨ x = "prsv" then "uint8_t"
    else if x = "stor" then "struct fdslot *" else "uint64_t"
  indexType := fun x =>
    if x = "refs" ∨ x = "stor" ∨ x = "cap" then "struct fdtable *" else "uint64_t"

/-- The one growth, a function of this file alone: its callers hold
the table's lock and have found its size FD_SMALL. -/
def growFn : Fn :=
  { name := "fd_grow", params := "struct fdtable *fdt", paramNames := ["fdt"],
    body := grow true, retType := "uint64_t", retVal := some (.var "gr"),
    extraLocals := ["ns"] }
def copyFn : Fn :=
  { name := "fdtable_copy", params := "struct fdtable *src", paramNames := ["src"],
    body := copy true absAcquire absRelease, retType := "struct fdtable *", retVal := some (.var "nt"),
    extraLocals := ["nt"] }
def getFn : Fn :=
  { name := "fdtable_get", params := "struct fdtable *fdt", paramNames := ["fdt"],
    body := get, retType := "struct fdtable *", retVal := some (.var "fdt") }
def putFn : Fn :=
  { name := "fdtable_put", params := "struct fdtable *fdt", paramNames := ["fdt"], body := put true }
def closeExecFn : Fn :=
  { name := "fdtable_close_exec", params := "struct fdtable *fdt", paramNames := ["fdt"],
    body := closeExec true absAcquire absRelease }
def installFn : Fn :=
  { name := "fd_install", params := "struct fdtable *fdt, struct file *f, bool cloexec, uint64_t minfd",
    paramNames := ["fdt", "f", "cloexec", "minfd"], body := install true absAcquire absRelease,
    retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := ["gr"] }
def reserveFn : Fn :=
  { name := "fd_reserve", params := "struct fdtable *fdt, uint64_t minfd",
    paramNames := ["fdt", "minfd"], body := reserve true absAcquire absRelease,
    retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := ["gr"] }
def commitFn : Fn :=
  { name := "fd_commit", params := "struct fdtable *fdt, uint64_t fd, struct file *f, bool cloexec",
    paramNames := ["fdt", "fd", "f", "cloexec"], body := commit true absAcquire absRelease }
def unreserveFn : Fn :=
  { name := "fd_unreserve", params := "struct fdtable *fdt, uint64_t fd", paramNames := ["fdt", "fd"],
    body := unreserve true absAcquire absRelease }
def lookupFn : Fn :=
  { name := "fd_lookup", params := "struct fdtable *fdt, uint64_t fd", paramNames := ["fdt", "fd"],
    body := lookup true absAcquire absRelease, retType := "struct file *", retVal := some (.var "f") }
def closeFn : Fn :=
  { name := "fd_close", params := "struct fdtable *fdt, uint64_t fd", paramNames := ["fdt", "fd"],
    body := close true absAcquire absRelease, retType := "uint64_t", retVal := some (.var "r") }
def dup2Fn : Fn :=
  { name := "fd_dup2", params := "struct fdtable *fdt, uint64_t oldfd, uint64_t newfd, bool cloexec",
    paramNames := ["fdt", "oldfd", "newfd", "cloexec"], body := dup2 true absAcquire absRelease,
    retType := "uint64_t", retVal := some (.var "r"),
    extraLocals := ["gr"] }
def getClFn : Fn :=
  { name := "fd_get_cloexec", params := "struct fdtable *fdt, uint64_t fd", paramNames := ["fdt", "fd"],
    body := getCl true absAcquire absRelease, retType := "uint64_t", retVal := some (.var "r") }
def setClFn : Fn :=
  { name := "fd_set_cloexec", params := "struct fdtable *fdt, uint64_t fd, bool on",
    paramNames := ["fdt", "fd", "on"], body := setCl true absAcquire absRelease,
    retType := "uint64_t", retVal := some (.var "r") }

def sizeFn : Fn :=
  { name := "fd_size", params := "struct fdtable *fdt", paramNames := ["fdt"],
    body := size absAcquire absRelease, retType := "uint64_t", retVal := some (.var "r") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fdg.lean by `lake build fd_gen`. Do not edit.
 * The Lean files hold the descriptor table's operations, the table
 * one that grows once from FD_SMALL slots to FD_MAX inside a section
 * of its lock; the proofs (files/fdg_inv.lean, the invariant;
 * files/fdg_vinv.lean and files/fdg_cinv.lean, this text's states
 * beside it; files/fdg_tso.lean, under x86-TSO; files/fdg_thm.lean,
 * what is read off: freed_unnamed, c_reserved_empty, reserved_alone,
 * the storages' theorems, size_read) and the printer that produced
 * this text.
 * The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); a file's count moves by vfs.c's
 * file_get and file_put; a table and a storage are made and freed
 * by files/fd_alloc.c.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/fd.h\"
#include \"files/vfs.h\"
#include \"concurrency/adaptive.h\"
#include \"syscall/syscall.h\"
"

end Files.FdGen

def main : IO Unit :=
  IO.print (Model.emit Files.FdGen.ctx Files.FdGen.header
    [Files.FdGen.growFn, Files.FdGen.copyFn, Files.FdGen.getFn, Files.FdGen.putFn, Files.FdGen.closeExecFn, Files.FdGen.installFn,
     Files.FdGen.reserveFn, Files.FdGen.commitFn, Files.FdGen.unreserveFn, Files.FdGen.lookupFn, Files.FdGen.closeFn, Files.FdGen.dup2Fn, Files.FdGen.getClFn, Files.FdGen.setClFn,
     Files.FdGen.sizeFn])
