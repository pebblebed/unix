-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import proc.exec_load

/-! The printer's entry point for proc/exec_load.c, kept apart from
the proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Proc.ExecLoad
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p
  localType := fun x =>
    if x = "L" then "struct load *"
    else if x = "eh" then "struct elf64_ehdr *" else if x = "ph" then "struct elf64_phdr *"
    else "uint64_t"

/-- The loader: the load record and the caller's buffers
for the header and for ELF_PHNUM_MAX program headers. The calls'
texts assign their results. -/
def loadFn : Fn :=
  { name := "exec_elf_load",
    params := "struct load *L, struct elf64_ehdr *eh, struct elf64_phdr *ph",
    paramNames := ["L", "eh", "ph"], body := elfLoad, retType := "uint64_t",
    retVal := some (.var "r"),
    extraLocals := ["len", "ok", "phoff", "phnum", "entry", "ptype", "pw", "px", "poff", "pva",
                    "pfsz", "pmsz", "base"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/exec_load.lean by `lake build exec_load_gen`.
 * Do not edit. The Lean file holds the loader's walk of an image, the
 * proofs that for every image no arithmetic wraps (no_wrap), every
 * header read stays in bounds (ehdr_within, phdrs_within,
 * field_index, interp_within) and each segment request describes its
 * intervals, offset and clipping (segment_interval, byte_source,
 * clipped_tail).
 * proc/exec_load_prims.h (proc/exec.c).
 */
#include <stdint.h>
#include \"proc/exec_load_prims.h\"
"

end Proc.ExecLoad

def main : IO Unit :=
  IO.print (Model.emit Proc.ExecLoad.ctx Proc.ExecLoad.header [Proc.ExecLoad.loadFn])
