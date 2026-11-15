-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import vm.kva_region_step

/-! The printer's entry point for vm/kva_region.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the step
module, so the C is never emitted from a failed proof. -/

namespace VM.KvaRegion
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g =>
    if g = "head" then "kva_region_head" else if g = "pool" then "kva_region_pool"
    else if g = "nfree" then "kva_region_free_pages" else g
  -- a record is a `struct extent *` in the C and an index in the model
  indexed := fun g i =>
    if g = "next" then s!"{i}->next" else if g = "base" then s!"{i}->base"
    else if g = "np" then s!"{i}->npages" else s!"{g}[{i}]"
  prim := fun p =>
    if p = "kva_free_bad_run" ∨ p = "kva_free_bad_below" ∨ p = "kva_free_bad_above"
    then s!"{p}(va, npages)" else s!"{p}()"
  localType := fun x =>
    if x = "e" ∨ x = "prev" ∨ x = "hit" ∨ x = "nx" ∨ x = "nxn" ∨ x = "pf" then "struct extent *"
    else if x = "va" ∨ x = "end" ∨ x = "eb" ∨ x = "pb" ∨ x = "pe" ∨ x = "nb" then "uintptr_t"
    else "uint64_t"
  wordType := fun x =>
    if x = "head" ∨ x = "pool" ∨ x = "next" then "struct extent *"
    else if x = "base" then "uintptr_t" else "uint64_t"
  indexType := fun x =>
    if x = "next" ∨ x = "base" ∨ x = "np" then "struct extent *" else "uint64_t"
  -- every word is touched under kva_region_lock alone: plain
  -- assignments (vm/INVARIANTS.md, "Region allocator"; the bridge to
  -- x86-TSO is vm/kva_region_tso.lean)
  plain := fun w => w = "head" ∨ w = "pool" ∨ w = "nfree" ∨ w = "next" ∨ w = "base" ∨ w = "np"

def allocFn : Fn :=
  { name := "kva_alloc", params := "uint64_t npages", paramNames := ["npages"], body := alloc,
    retType := "uintptr_t", retVal := some (.var "va") }
def freeFn : Fn :=
  { name := "kva_free", params := "uintptr_t va, uint64_t npages", paramNames := ["va", "npages"],
    body := free }
def donateFn : Fn :=
  { name := "kva_region_donate", params := "struct extent *e", paramNames := ["e"],
    body := donate }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/kva_region.lean by `lake build kva_region_gen`.
 * Do not edit. The Lean files hold the region allocator's program
 * (kva_region.lean), the proofs that no two outstanding runs overlap,
 * that the free extents stay sorted with no two adjacent, that a
 * freed run ends inside one of them, that every lock section is
 * bounded (kva_region_list, _inv, _step; under x86-TSO, _tso) and
 * that a free never finds the record pool empty while at most
 * KVA_EXTENTS runs are out (kva_region_pool), and the printer that
 * produced this text. The lock calls are
 * concurrency/corelock.c inlined in the proofs; see `call` in
 * model/Lang.lean. The storage, kva_region_init and the bad paths
 * are trusted: kva_region_table.c, kva_region_prims.h.
 */
#include <stdint.h>
#include \"vm/kva_region.h\"
#include \"vm/kva_region_prims.h\"
#include \"concurrency/corelock.h\"
"

end VM.KvaRegion

def main : IO Unit :=
  IO.print (Model.emit VM.KvaRegion.ctx VM.KvaRegion.header
    [VM.KvaRegion.allocFn, VM.KvaRegion.freeFn, VM.KvaRegion.donateFn])
