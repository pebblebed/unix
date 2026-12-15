-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import vm.space_sim

/-! The printer's entry point for vm/space.c, kept apart from the proof
module so that an edit to model/Print.lean rebuilds the generators
alone (HACKING.md, "Build times"). -/

namespace VM.Space
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  -- the lock's words live in the call bodies; an entry is `e[0]`; a
  -- frame's chain link is its field; a space's record is its field
  indexed := fun g i => if g = "pte" ∨ g = "prm" then s!"{i}[0]" else if g = "next" then s!"{i}->vnext"
                        else if g = "opn" then s!"{i}->op.n" else s!"{g}[{i}]"
  -- the record's slots: indexed in the model by space * SPACE_RUN_MAX +
  -- slot, a slot being below SPACE_RUN_MAX; in C the space's field
  indexedE := fun g e =>
    match g, e with
    | "opframe", .add (.mul (.var S) (.sym "SPACE_RUN_MAX" _)) (.var i) => some s!"{S}->op.frame[{i}]"
    | _, _ => none
  prim    := fun p => if p = "space_flush" then "xcall2(XCALL_TLB_FLUSH, va, n, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE))"
                      else if p = "space_flush_one" then "xcall2(XCALL_TLB_FLUSH, va, 1, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE))"
                      else if p = "space_flush_all" then "xcall2(XCALL_TLB_FLUSH, 0, TLB_FLUSH_RUN_MAX + 1, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE))"
                      else if p = "space_destroy_check" ∨ p = "space_root_free" ∨ p = "space_tables_free" then s!"{p}(S)"
                      -- the panic's text is by the kind of the word just read (space_prims.h)
                      else if p = "space_bad_unmap" ∨ p = "space_bad_protect" then s!"{p}(x)"
                      else s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if x = "f" ∨ x = "head" then "struct frame *"
    else if x = "l" then "struct adaptive *"
    else if x = "S" then "struct space *"
    else if x = "e" then "pte_t *"
    else if x = "x" ∨ x = "word" then "pte_t"
    else if x = "va" then "uintptr_t"
    else "uint64_t"
  wordType  := fun x => if x = "pte" ∨ x = "prm" then "pte_t" else if x = "opframe" ∨ x = "next" then "struct frame *" else "uint64_t"
  indexType := fun x => if x = "pte" ∨ x = "prm" then "pte_t *" else if x = "next" then "struct frame *"
                        else if x = "opn" then "struct space *" else "uint64_t"
  -- the record and the chain links are touched under the space's lock
  -- alone: plain assignments (vm/INVARIANTS.md, "Address spaces",
  -- memory ordering); an entry's concurrent reader is the page walker,
  -- which needs the access indivisible, not ordered: relaxed
  plain := fun w => w = "opframe" ∨ w = "opn" ∨ w = "next"
  wordLoadOrder  := fun w => if w = "pte" ∨ w = "prm" then some "__ATOMIC_RELAXED" else none
  wordStoreOrder := fun w => if w = "pte" ∨ w = "prm" then some "__ATOMIC_RELAXED" else none

def mapFn : Fn :=
  { name := "space_map", params := "struct space *S, uintptr_t va, struct frame *f, uint64_t prot",
    paramNames := ["S", "va", "f", "prot"],
    body := map absAcquire absRelease, extraLocals := ["l", "e", "word"] }
def protectFn : Fn :=
  { name := "space_protect", params := "struct space *S, uintptr_t va, uint64_t prot",
    paramNames := ["S", "va", "prot"],
    body := protect absAcquire absRelease, extraLocals := ["l", "e", "f", "old", "word", "x"] }
def unmapRunFn : Fn :=
  { name := "space_unmap_run", params := "struct space *S, uintptr_t va, uint64_t n", paramNames := ["S", "va", "n"],
    body := unmapRun absAcquire absRelease, retType := "struct frame *", retVal := some (.var "head"),
    extraLocals := ["l", "e", "f", "x"] }
def destroyFn : Fn :=
  { name := "space_destroy", params := "struct space *S", paramNames := ["S"],
    body := destroy absAcquire absRelease, extraLocals := ["l"] }
def trimFn : Fn :=
  { name := "space_trim", params := "struct space *S, uintptr_t va, uintptr_t end", paramNames := ["S", "va", "end"],
    body := trim absAcquire absRelease, extraLocals := ["l", "k"] }

def space_file_protFn : Fn :=
  { name := "space_file_prot", params := "uint64_t prot, uint64_t shared, uint64_t many",
    paramNames := ["prot", "shared", "many"], body := VM.FilePage.protect,
    retType := "uint64_t", retVal := some (.var "r") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/space.lean by `lake build space_gen`. Do not edit.
 * The Lean file holds the map, the batched unmap protocol, the
 * permission change, the destroy of a space's user half and the trim
 * of its empty page tables, the proof
 * that each program step is a step of the TLB machine of vm/tlb.lean
 * with the space's CPU set as the shootdown's members (so every frame
 * of the chain space_unmap_run returns is in no TLB and no table, a
 * page space_protect has narrowed is in no TLB with the permission it
 * lost, a table space_trim detached is in no TLB at any path and no
 * table before its frame goes back, and a destroyed space's tables and
 * frames likewise, with no
 * flush: its set is empty), and the printer that produced this text.
 * space_unmap_run and space_protect need a frame: each reads its entry
 * by kind (space_entry) and panics on one that names none, be it empty
 * or untouched (space_bad_unmap, space_bad_protect). The lock is the
 * space's adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the record is the space's; the
 * primitives are space_prims.h.
 */
#include <stdint.h>
#include \"vm/space.h\"
#include \"vm/space_prims.h\"
#include \"concurrency/adaptive.h\"
#include \"concurrency/xcall.h\"
#include \"arch/x86_64/hal/mmu.h\"
"

end VM.Space

def main : IO Unit :=
  IO.print (Model.emit VM.Space.ctx VM.Space.header [VM.Space.mapFn, VM.Space.unmapRunFn, VM.Space.protectFn, VM.Space.destroyFn, VM.Space.trimFn, VM.Space.space_file_protFn])
