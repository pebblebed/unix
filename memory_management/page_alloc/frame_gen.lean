-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import memory_management.page_alloc.frame

/-! The printer's entry point for memory_management/page_alloc/frame.c,
kept apart from the module so that it can be imported.
The printer's context, functions and header live here with `main`,
not in the proof module, so an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace MemoryManagement.Frame
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => if g = "fhead" then "frame_head" else if g = "nfree" then "frame_nfree" else g
  indexed := fun g i =>
    if g = "fnext" then s!"{i}->fnext"
    else if g = "fowner" then s!"{i}->owner"
    else s!"{g}[{i}]"   -- the lock's words live in the call bodies, never printed
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "f" ∨ x = "n" ∨ x = "h" then "struct frame *"
                        else if x = "l" then "struct adaptive *" else "uint64_t"
  wordType  := fun x => if x = "fnext" ∨ x = "fhead" then "struct frame *" else "uint64_t"
  indexType := fun x => if x = "fnext" ∨ x = "fowner" then "struct frame *" else "uint64_t"

def allocFn : Fn :=
  { name := "frame_alloc", params := "uint64_t owner", paramNames := ["owner"],
    body := alloc absAcquire absRelease, retType := "struct frame *", retVal := some (.var "f") }
def freeFn : Fn :=
  { name := "frame_free", params := "struct frame *f", paramNames := ["f"], body := free absAcquire absRelease }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/page_alloc/frame.lean by `lake build frame_gen`.
 * Do not edit. The Lean file holds the free list's protocol, the
 * proofs that a frame has one owner and is freed once, and the
 * printer that produced this text. The lock is the adaptive lock
 * through its specification (concurrency/adaptive_spec.lean). The
 * table, the lock and the counters are frame_table.c; the boot
 * allocator populates the list (memory_management/boot_alloc.c).
 */
#include <stdint.h>
#include \"memory_management/page_alloc/frame.h\"
#include \"memory_management/page_alloc/frame_prims.h\"
#include \"concurrency/adaptive.h\"
"


end MemoryManagement.Frame

def main : IO Unit :=
  IO.print (Model.emit MemoryManagement.Frame.ctx MemoryManagement.Frame.header
    [MemoryManagement.Frame.allocFn, MemoryManagement.Frame.freeFn])
