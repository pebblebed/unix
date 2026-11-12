-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import memory_management.boot_alloc_inv

/-! The printer's entry point for memory_management/boot_alloc.c,
kept apart from the modules so that it can be imported. The printer's
context, functions and header live here with `main`, not in the proof
modules, so an edit to model/Print.lean rebuilds the generators alone
(HACKING.md, "Build times"). It imports the theorems, so the C is
never emitted from a failed proof. -/

namespace MemoryManagement.Boot
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g =>
    if g = "nreg" then "boot_nregions" else if g = "ms" then "boot_module_start"
    else if g = "me" then "boot_module_end" else if g = "bnext" then "boot_bump_next"
    else if g = "blimit" then "boot_bump_limit" else if g = "total" then "boot_total_bytes"
    else if g = "maxend" then "boot_max_end" else g
  indexed := fun g i =>
    if g = "rs" then s!"boot_regions[{i}].start"
    else if g = "re" then s!"boot_regions[{i}].end"
    else s!"{g}[{i}]"   -- `freed` lives in a call's body, never printed
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  -- one CPU, before smp_start: every word is plain
  plain   := fun _ => True

def moduleSetFn : Fn :=
  { name := "boot_module_set", params := "uint64_t s, uint64_t e", paramNames := ["s", "e"],
    body := moduleSet }
def putFn : Fn :=
  { name := "boot_region_put", params := "uint64_t a, uint64_t b", paramNames := ["a", "b"],
    body := put }
def addFn : Fn :=
  { name := "boot_region_add", params := "uint64_t st, uint64_t en", paramNames := ["st", "en"],
    body := add, extraLocals := ["a", "b"] }
def bumpInitFn : Fn :=
  { name := "boot_bump_init", params := "uint64_t ke", paramNames := ["ke"], body := bumpInit }
def bumpFn : Fn :=
  { name := "boot_bump", params := "uint64_t np", paramNames := ["np"], body := bump,
    retType := "uint64_t", retVal := some (.var "p") }
def releaseFn : Fn :=
  { name := "boot_mem_release", params := "void", body := release,
    retType := "uint64_t", retVal := some (.var "fr") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/boot_alloc.lean by `lake build boot_alloc_gen`.
 * Do not edit. The Lean files hold the boot allocator's program, the
 * proofs that the recorded regions are page-aligned, apart from one
 * another and from the module whatever the map said, that the bump
 * stays inside one region at or above KERNEL_LMA, that no page is
 * given to the frame allocator twice, none of the image, the module
 * or a boot allocation, and every other usable page once
 * (boot_alloc_inv.lean), and the printer that produced this text.
 * One CPU, before smp_start, no lock. Reading the boot loader's
 * structures, the storage and boot_alloc_pages' zeroing are
 * boot_map.c; the primitives that do not return and
 * boot_frame_release are boot_alloc_prims.h.
 */
#include <stdint.h>
#include \"memory_management/boot_alloc.h\"
#include \"memory_management/boot_alloc_prims.h\"
"

end MemoryManagement.Boot

def main : IO Unit :=
  IO.print (Model.emit MemoryManagement.Boot.ctx MemoryManagement.Boot.header
    [MemoryManagement.Boot.moduleSetFn, MemoryManagement.Boot.putFn, MemoryManagement.Boot.addFn,
     MemoryManagement.Boot.bumpInitFn, MemoryManagement.Boot.bumpFn,
     MemoryManagement.Boot.releaseFn])
