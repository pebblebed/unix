-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import vm.mremap_sim

/-! The printer's entry point for `vm/mremap.c`, importing `vm.mremap_sim` so
no C is emitted from a failed proof. -/

namespace VM.Mremap
open Model Concurrency.Adaptive.Spec

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i => if g = "pte" then s!"{i}[0]" else s!"{g}[{i}]"
  indexedE := fun g e =>
    match g, e with
    | "move_saved", .add (.mul (.var S) (.sym "SPACE_RUN_MAX" _)) (.var i) =>
        some s!"{S}->move_saved[{i}]"
    | _, _ => none
  prim := fun p =>
    if p = "space_move_flush" then "space_move_flush(S, old_va, n)"
    else if p = "space_move_trim" then "space_move_trim(S, new_va, off)"
    else s!"{p}()"
  cpu := "cpu_id()"
  localType := fun x =>
    if x = "S" then "struct space *"
    else if x = "e" ∨ x = "d" then "pte_t *"
    else if x = "x" ∨ x = "y" then "pte_t"
    else if x = "old_va" ∨ x = "new_va" ∨ x = "base_va" ∨ x = "src_va" ∨ x = "dst_va" then "uintptr_t"
    else "uint64_t"
  wordType := fun x => if x = "pte" ∨ x = "move_saved" then "pte_t" else "uint64_t"
  indexType := fun x => if x = "pte" then "pte_t *" else "uint64_t"
  -- `S->move_saved` is touched under `S->lock` alone: plain assignments;
  -- leaf PTE entries are read concurrently by the hardware walker: relaxed.
  plain := fun w => w = "move_saved"
  wordLoadOrder  := fun w => if w = "pte" then some "__ATOMIC_RELAXED" else none
  wordStoreOrder := fun w => if w = "pte" then some "__ATOMIC_RELAXED" else none

def moveRunFn : Fn :=
  { name := "space_move_run",
    params := "struct space *S, uintptr_t old_va, uintptr_t new_va, uint64_t n",
    paramNames := ["S", "old_va", "new_va", "n"],
    body := moveRun absAcquire absRelease,
    extraLocals := ["e", "d", "x", "y", "p"] }

def movePagesFn : Fn :=
  { name := "space_move_pages",
    params := "struct space *S, uintptr_t old_va, uintptr_t new_va, uint64_t npages",
    paramNames := ["S", "old_va", "new_va", "npages"],
    body := movePages,
    retType := "uint64_t",
    retVal := some (.var "ok"),
    extraLocals := ["cur", "ok"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/mremap.lean by `lake build vm_mremap_gen`. Do not edit.
 * The Lean modules (vm/mremap.lean, vm/mremap_sim.lean, vm/mremap_lend.lean)
 * hold space_move_run and space_move_pages, the proof that every step of
 * space_move_run with the hand-off adaptive lock simulates vm/tlb.lean (so
 * every moved frame is flushed from every CPU's TLB before destination
 * publication and no CPU retains a stale TLB entry for the old virtual
 * address on return, while preserving W^X, COW, PROT_NONE, and untouched-lazy
 * entries verbatim), and the proof that space_move_pages either moves every
 * page or rolls back cleanly on mid-move OOM with zero leaked frames or stale
 * TLB entries. The trusted primitives are in vm/mremap_prims.h.
 */
#include <stddef.h>
#include <stdint.h>
#include \"vm/mremap.h\"
#include \"vm/mremap_prims.h\"
#include \"concurrency/adaptive.h\"
#include \"concurrency/xcall.h\"
#include \"arch/x86_64/hal/mmu.h\"
"

end VM.Mremap

def main : IO Unit :=
  IO.print (Model.emit VM.Mremap.ctx VM.Mremap.header [VM.Mremap.moveRunFn, VM.Mremap.movePagesFn])
