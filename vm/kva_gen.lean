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
  global  := fun g => if g = "opframe" then "kva_op.frame" else if g = "kcpus" then "kernel_cpus" else g
  indexed := fun g i => if g = "pte" then s!"{i}[0]" else s!"{g}[{i}]"   -- the lock's words live in the call bodies
  prim    := fun p => if p = "kva_flush" then "xcall(XCALL_TLB_FLUSH, va, members)" else s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if x = "f" then "struct frame *"
    else if x = "l" then "struct adaptive *"
    else if x = "e" then "pte_t *"
    else if x = "x" ∨ x = "word" then "pte_t"
    else if x = "va" then "uintptr_t"
    else "uint64_t"
  wordType  := fun x => if x = "pte" then "pte_t" else if x = "opframe" then "struct frame *" else "uint64_t"
  indexType := fun x => if x = "pte" then "pte_t *" else "uint64_t"

def mapFn : Fn :=
  { name := "kva_map", params := "uintptr_t va, struct frame *f", paramNames := ["va", "f"],
    body := map acquire release, extraLocals := ["e", "word"] }
def unmapFn : Fn :=
  { name := "kva_unmap", params := "uintptr_t va", paramNames := ["va"],
    body := unmap acquire release, retType := "struct frame *", retVal := some (.var "f"),
    extraLocals := ["e"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/kva.lean by `lake build kva_gen`. Do not edit.
 * The Lean file holds the map and the unmap protocol of the kernel
 * virtual area, the proof that each program step is a step of the
 * TLB machine of vm/tlb.lean (so the frame kva_unmap returns is in no
 * TLB and no table), and the printer that produced this text. The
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
  IO.print (Model.emit VM.Kva.ctx VM.Kva.header [VM.Kva.mapFn, VM.Kva.unmapFn])
