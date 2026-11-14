-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.fd_inv

/-! The printer's entry point for files/fd.c, kept apart from the proof
modules so that an edit to model/Print.lean rebuilds the generators
alone (HACKING.md, "Build times"). It imports the module that holds the
theorems, so no C is emitted from a failed proof. -/

namespace Files.Fd
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

/-- A slot's, a flag's or a mark's word, `t * FD_MAX + i` in the model,
is the table's field in C (the stride FD_MAX exceeds every slot index,
which the program checks below FD_MAX before it reaches the word). -/
def slotC (name : String) : Expr → Option String
  | .add (.mul (.var t) _) (.var i) =>
      if name = "slot" then some s!"{t}->fd[{i}]"
      else if name = "cloex" then some s!"{t}->cloexec[{i}]"
      else if name = "resv" then some s!"{t}->reserved[{i}]"
      else none
  | _ => none

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i => if g = "refs" then s!"{i}->refs" else s!"{g}[{i}]"
  indexedE := slotC
  prim    := fun p => s!"{p}()"
  localType := fun x =>
    if x = "fdt" ∨ x = "src" ∨ x = "nt" then "struct fdtable *"
    else if x = "f" ∨ x = "s" ∨ x = "of" then "struct file *"
    else "uint64_t"
  wordType := fun x => if x = "slot" then "struct file *" else if x = "cloex" ∨ x = "resv" then "uint8_t" else "uint64_t"
  indexType := fun x => if x = "refs" then "struct fdtable *" else "uint64_t"

def copyFn : Fn :=
  { name := "fdtable_copy", params := "struct fdtable *src", paramNames := ["src"],
    body := copy acquire release, retType := "struct fdtable *", retVal := some (.var "nt"),
    extraLocals := ["nt"] }
def getFn : Fn :=
  { name := "fdtable_get", params := "struct fdtable *fdt", paramNames := ["fdt"],
    body := get, retType := "struct fdtable *", retVal := some (.var "fdt") }
def putFn : Fn :=
  { name := "fdtable_put", params := "struct fdtable *fdt", paramNames := ["fdt"], body := put }
def closeExecFn : Fn :=
  { name := "fdtable_close_exec", params := "struct fdtable *fdt", paramNames := ["fdt"],
    body := closeExec acquire release }
def installFn : Fn :=
  { name := "fd_install", params := "struct fdtable *fdt, struct file *f, bool cloexec, uint64_t minfd",
    paramNames := ["fdt", "f", "cloexec", "minfd"], body := install acquire release,
    retType := "uint64_t", retVal := some (.var "r") }
def reserveFn : Fn :=
  { name := "fd_reserve", params := "struct fdtable *fdt, uint64_t minfd",
    paramNames := ["fdt", "minfd"], body := reserve acquire release,
    retType := "uint64_t", retVal := some (.var "r") }
def commitFn : Fn :=
  { name := "fd_commit", params := "struct fdtable *fdt, uint64_t fd, struct file *f, bool cloexec",
    paramNames := ["fdt", "fd", "f", "cloexec"], body := commit acquire release }
def unreserveFn : Fn :=
  { name := "fd_unreserve", params := "struct fdtable *fdt, uint64_t fd", paramNames := ["fdt", "fd"],
    body := unreserve acquire release }
def lookupFn : Fn :=
  { name := "fd_lookup", params := "struct fdtable *fdt, uint64_t fd", paramNames := ["fdt", "fd"],
    body := lookup acquire release, retType := "struct file *", retVal := some (.var "f") }
def closeFn : Fn :=
  { name := "fd_close", params := "struct fdtable *fdt, uint64_t fd", paramNames := ["fdt", "fd"],
    body := close acquire release, retType := "uint64_t", retVal := some (.var "r") }
def dup2Fn : Fn :=
  { name := "fd_dup2", params := "struct fdtable *fdt, uint64_t oldfd, uint64_t newfd, bool cloexec",
    paramNames := ["fdt", "oldfd", "newfd", "cloexec"], body := dup2 acquire release,
    retType := "uint64_t", retVal := some (.var "r") }
def getClFn : Fn :=
  { name := "fd_get_cloexec", params := "struct fdtable *fdt, uint64_t fd", paramNames := ["fdt", "fd"],
    body := getCl acquire release, retType := "uint64_t", retVal := some (.var "r") }
def setClFn : Fn :=
  { name := "fd_set_cloexec", params := "struct fdtable *fdt, uint64_t fd, bool on",
    paramNames := ["fdt", "fd", "on"], body := setCl acquire release,
    retType := "uint64_t", retVal := some (.var "r") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fd.lean by `lake build fd_gen`. Do not edit.
 * The Lean files hold the descriptor table's operations, the proofs
 * (files/fd_inv.lean: open_file_count, freed_unnamed, table_count,
 * teardown_alone, get_live; reserved_empty, reserved_count,
 * reserved_alone, handout_unreserved, reserved_unseen) and the
 * printer that produced this text.
 * The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); a file's count moves by vfs.c's
 * file_get and file_put; a table is made and freed by
 * files/fd_alloc.c.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/fd.h\"
#include \"files/vfs.h\"
#include \"concurrency/adaptive.h\"
#include \"syscall/syscall.h\"
"

end Files.Fd

def main : IO Unit :=
  IO.print (Model.emit Files.Fd.ctx Files.Fd.header
    [Files.Fd.copyFn, Files.Fd.getFn, Files.Fd.putFn, Files.Fd.closeExecFn, Files.Fd.installFn,
     Files.Fd.reserveFn, Files.Fd.commitFn, Files.Fd.unreserveFn, Files.Fd.lookupFn, Files.Fd.closeFn, Files.Fd.dup2Fn, Files.Fd.getClFn, Files.Fd.setClFn])
