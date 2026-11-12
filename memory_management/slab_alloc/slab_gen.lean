-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import memory_management.slab_alloc.slab_thm

/-! The printer's entry point for memory_management/slab_alloc/slab.c,
kept apart from the modules so that it can be imported. The printer's
context, functions and header live here with `main`, not in the proof
modules, so an edit to model/Print.lean rebuilds the generators alone
(HACKING.md, "Build times"). It imports the theorems, so the C is
never emitted from a failed proof. -/

namespace MemoryManagement.Slab
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g =>
    if g = "fl" then "slab_free_list" else if g = "taken" then "slab_frames_taken" else g
  indexed := fun g i =>
    if g = "onext" then s!"((struct slab_object *){i})->next"
    else if g = "fown" then s!"{i}->owner"
    else if g = "faux" then s!"{i}->aux"
    else s!"{g}[{i}]"   -- the lock's words live in the call bodies, never printed
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "f" then "struct frame *"
                        else if x = "l" then "struct adaptive *" else "uint64_t"
  indexType := fun x => if x = "fown" ∨ x = "faux" then "struct frame *" else "uint64_t"
  -- every access to the lists is inside the lock's section; the
  -- frame's owner word is the frame allocator's and is loaded
  plain   := fun x => x = "fl" ∨ x = "taken" ∨ x = "onext" ∨ x = "faux"

def allocFn : Fn :=
  { name := "slab_alloc", params := "uint64_t size", paramNames := ["size"],
    body := alloc acquire release, retType := "uint64_t", retVal := some (.var "o"),
    extraLocals := ["f", "base"] }
def freeFn : Fn :=
  { name := "slab_free", params := "uint64_t p", paramNames := ["p"],
    body := free acquire release, extraLocals := ["f"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/slab_alloc/slab.lean by `lake build slab_gen`.
 * Do not edit. The Lean files hold the lists' protocol, the proofs
 * that no two outstanding objects overlap, that none overlaps a free
 * object's link, that a freed object returns to its class and that
 * the section is bounded (slab_thm.lean), and the printer that
 * produced this text. An object is its address, a uint64_t here;
 * kmalloc and kfree are slab.h's casts around these two. The lock is
 * the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the frame allocator is called
 * under it (frame_alloc, to the proof a frame whose owner word turns
 * from 0 to the slab's in one step). The lock, the lists and the
 * counters are slab_table.c; the conversions between a frame and its
 * address and the bad path are slab_prims.h.
 */
#include <stdint.h>
#include \"memory_management/slab_alloc/slab.h\"
#include \"memory_management/slab_alloc/slab_prims.h\"
#include \"memory_management/page_alloc/frame.h\"
#include \"concurrency/adaptive.h\"
"

end MemoryManagement.Slab

def main : IO Unit :=
  IO.print (Model.emit MemoryManagement.Slab.ctx MemoryManagement.Slab.header
    [MemoryManagement.Slab.allocFn, MemoryManagement.Slab.freeFn])
