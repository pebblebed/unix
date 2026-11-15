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
    if x = "L" then "struct load *" else if x = "img" then "struct vnode *"
    else if x = "eh" then "struct elf64_ehdr *" else if x = "ph" then "struct elf64_phdr *"
    else if x = "fr" then "struct frame *" else "uint64_t"

/-- The loader: the load record, the image, and the caller's buffers
for the header and for ELF_PHNUM_MAX program headers. The calls'
texts assign their results. -/
def loadFn : Fn :=
  { name := "exec_elf_load",
    params := "struct load *L, struct vnode *img, struct elf64_ehdr *eh, struct elf64_phdr *ph",
    paramNames := ["L", "img", "eh", "ph"], body := elfLoad, retType := "uint64_t",
    retVal := some (.var "r"),
    extraLocals := ["len", "ok", "phoff", "phnum", "entry", "ptype", "pw", "px", "poff", "pva",
                    "pfsz", "pmsz", "fr", "rd", "zr"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/exec_load.lean by `lake build exec_load_gen`.
 * Do not edit. The Lean file holds the loader's walk of an image, the
 * proofs that for every image no arithmetic wraps (no_wrap), every
 * read is inside the file and its buffer or frame (ehdr_within,
 * phdrs_within, field_index, fill_within) and every page asked for
 * is a page of its segment between EXEC_MIN_ADDR and the stack
 * (frame_page, tail_page), and the printer that produced this text.
 * Segments are placed as Linux's mappings place them, the pages past
 * a segment's file bytes as zero pages. The primitives are
 * proc/exec_load_prims.h (proc/exec.c).
 */
#include <stdint.h>
#include \"proc/exec_load_prims.h\"
"

end Proc.ExecLoad

def main : IO Unit :=
  IO.print (Model.emit Proc.ExecLoad.ctx Proc.ExecLoad.header [Proc.ExecLoad.loadFn])
