-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import vm.kva

/-! The printer's entry point for vm/kva.c, kept apart from the proof
module so that an edit to model/Print.lean rebuilds the generators
alone (HACKING.md, "Build times"). -/

namespace VM.Kva
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => if g = "opframe" then "kva_op.frame" else if g = "opn" then "kva_op.n"
                      else if g = "kcpus" then "kernel_cpus" else g
  -- the lock's words live in the call bodies; a frame's chain link is its field
  indexed := fun g i => if g = "pte" then s!"{i}[0]" else if g = "next" then s!"{i}->vnext" else s!"{g}[{i}]"
  prim    := fun p => if p = "kva_flush_run" then "xcall2(XCALL_TLB_FLUSH, va, n, members)" else s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if x = "f" ∨ x = "head" then "struct frame *"
    else if x = "l" then "struct adaptive *"
    else if x = "e" then "pte_t *"
    else if x = "x" ∨ x = "word" then "pte_t"
    else if x = "va" then "uintptr_t"
    else "uint64_t"
  wordType  := fun x => if x = "pte" then "pte_t" else if x = "opframe" ∨ x = "next" then "struct frame *" else "uint64_t"
  indexType := fun x => if x = "pte" then "pte_t *" else if x = "next" then "struct frame *" else "uint64_t"
  -- the record and the chain links are touched under kva_lock alone:
  -- plain assignments (vm/INVARIANTS.md, "Kernel virtual area",
  -- memory ordering); an entry's concurrent reader is the page walker,
  -- which needs the access indivisible (arch/x86_64/INVARIANTS.md,
  -- pte_write), not ordered: relaxed
  plain := fun w => w = "opframe" ∨ w = "opn" ∨ w = "next"
  wordLoadOrder  := fun w => if w = "pte" then some "__ATOMIC_RELAXED" else none
  wordStoreOrder := fun w => if w = "pte" then some "__ATOMIC_RELAXED" else none

def mapFn : Fn :=
  { name := "kva_map", params := "uintptr_t va, struct frame *f", paramNames := ["va", "f"],
    body := map absAcquire absRelease, extraLocals := ["e", "word"] }
def unmapRunFn : Fn :=
  { name := "kva_unmap_run", params := "uintptr_t va, uint64_t n", paramNames := ["va", "n"],
    body := unmapRun absAcquire absRelease, retType := "struct frame *", retVal := some (.var "head"),
    extraLocals := ["e", "f"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/kva.lean by `lake build kva_gen`. Do not edit.
 * The Lean file holds the map and the batched unmap protocol of the
 * kernel virtual area, the proof that each program step is a step of
 * the TLB machine of vm/tlb.lean (so every frame of the chain
 * kva_unmap_run returns is in no TLB and no table), and the printer
 * that produced this text. The
 * lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the lock and the in-flight record
 * are kva_table.c; the primitives are kva_prims.h.
 */
#include <stdint.h>
#include \"vm/kva.h\"
#include \"vm/kva_prims.h\"
#include \"vm/space.h\"
#include \"concurrency/adaptive.h\"
#include \"concurrency/xcall.h\"
#include \"arch/x86_64/hal/mmu.h\"
"

end VM.Kva

def main : IO Unit :=
  IO.print (Model.emit VM.Kva.ctx VM.Kva.header [VM.Kva.mapFn, VM.Kva.unmapRunFn])
