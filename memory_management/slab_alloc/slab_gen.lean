-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import memory_management.slab_alloc.slab_tso

/-! The printer's entry point for memory_management/slab_alloc/slab.c,
kept apart from the modules so that it can be imported. The printer's
context, functions and header live here with `main`, not in the proof
modules, so an edit to model/Print.lean rebuilds the generators alone
(HACKING.md, "Build times"). It imports the theorems, so the C is
never emitted from a failed proof. -/

namespace MemoryManagement.Slab
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

/-- A frame is its table entry in the C and its address in the model
(slab_prims.h); a frame's side-table words are the fields of its
`struct slab_meta`, its class the frame table's `aux`. -/
def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "onext" then s!"((struct slab_object *){i})->next"
    else if g = "fown" then s!"{i}->owner"
    else if g = "faux" then s!"{i}->aux"
    else if g = "mhead" then s!"slab_meta_of({i})->head"
    else if g = "minuse" then s!"slab_meta_of({i})->inuse"
    else if g = "mprev" then s!"slab_meta_of({i})->prev"
    else if g = "mnext" then s!"slab_meta_of({i})->next"
    else if g = "pl" then s!"slab_partial[{i}]"
    else s!"{g}[{i}]"   -- the lock's words live in the call bodies, never printed
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "f" ∨ x = "nx" ∨ x = "pv" then "struct frame *"
                        else if x = "l" then "struct adaptive *" else "uint64_t"
  wordType := fun x => if x = "pl" ∨ x = "mprev" ∨ x = "mnext" then "struct frame *" else "uint64_t"
  indexType := fun x => if x = "fown" ∨ x = "faux" ∨ x = "mhead" ∨ x = "minuse" ∨ x = "mprev" ∨
                          x = "mnext" then "struct frame *" else "uint64_t"
  -- every access to the lists is inside the lock's section; the
  -- frame's owner word is the frame allocator's and is loaded
  plain   := fun x => regName x = true

def allocFn : Fn :=
  { name := "slab_alloc", params := "uint64_t size", paramNames := ["size"],
    body := alloc absAcquire absRelease, retType := "uint64_t", retVal := some (.var "o"),
    extraLocals := ["f", "base"] }
def freeFn : Fn :=
  { name := "slab_free", params := "uint64_t p", paramNames := ["p"],
    body := free absAcquire absRelease, extraLocals := ["f", "base"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/slab_alloc/slab.lean by `lake build slab_gen`.
 * Do not edit. The Lean files hold the lists' protocol, the proofs
 * that no two objects in hands overlap, that a pointer that is not
 * the caller's own object (a second free, an interior pointer, a
 * pointer into a frame that is not the slab's) reaches
 * slab_bad_free with no word written, that a frame goes back to the
 * frame allocator only with no object of it in a hand, and that the
 * section is bounded (slab_thm.lean; slab_tso.lean under x86-TSO),
 * and the printer that produced this text. An object is its address,
 * a uint64_t here; kmalloc and kfree are slab.h's casts around these
 * two. The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the frame allocator is called
 * under it (frame_alloc, to the proof a frame whose owner word turns
 * from 0 to the slab's in one step; frame_free, the word back to 0).
 * The lock, the class lists and the per-frame table are
 * slab_table.c; the conversions between a frame and its address, a
 * frame's entry in the table and the bad path are slab_prims.h.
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
