-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import vm.slot_arena_step
import vm.slot_arena_tso

/-! The printer's entry point for vm/slot_arena.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the step
module and the TSO module, so the C is never emitted from a failed
proof. The bodies are printed at one instance, `A0`: the instance's
values are `.sym`s, printed by name (`a->base`, `a->size`,
`a->count`), so every instance prints the same text, which is the
text the theorems are of. -/

namespace VM.SlotArena
open Model

/-! ## Emitting C -/

/-- Any instance: the printed text does not read its values. -/
def A0 : Arena := ⟨0, 0, 0⟩

def ctx : Ctx where
  global := fun g => if g = "sa_head" then "a->head" else g
  indexed := fun g i =>
    if g = "sa_next" then s!"a->next[{i}]" else if g = "sa_in" then s!"a->in[{i}]"
    else s!"{g}[{i}]"
  prim := fun p => if p = "slot_arena_bad_free" then s!"{p}(a, i)" else s!"{p}()"
  localType := fun x => if x = "va" then "uintptr_t" else "uint64_t"
  -- every word is touched under the arena's lock alone: plain
  -- assignments (vm/INVARIANTS.md, "Slot arena"; the bridge to x86-TSO
  -- is vm/slot_arena_tso.lean)
  plain := fun w => w = "sa_head" ∨ w = "sa_next" ∨ w = "sa_in"

def allocFn : Fn :=
  { name := "slot_arena_alloc", params := "struct slot_arena *a", body := pop,
    retType := "uint64_t", retVal := some (.var "i") }
def freeFn : Fn :=
  { name := "slot_arena_free", params := "struct slot_arena *a, uint64_t i", paramNames := ["i"],
    body := push A0 }
def vaFn : Fn :=
  { name := "slot_arena_va", params := "struct slot_arena *a, uint64_t i", paramNames := ["i"],
    body := va A0, retType := "uintptr_t", retVal := some (.var "va") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/slot_arena.lean by `lake build slot_arena_gen`.
 * Do not edit. The Lean files hold the slot arena's program
 * (slot_arena.lean), the proofs, for every instance, that a slot is
 * out in at most one hand, that the free list has no repeats and
 * holds exactly the slots of the arena not out, that the bad path is
 * dead for callers that free what they were handed, that two holders'
 * addresses are apart and that every lock section is at most
 * SLOTARENA_MAX steps whatever the count (slot_arena_inv, _step;
 * under x86-TSO, _tso), and the printer that produced this text. The
 * lock calls are concurrency/corelock.c inlined in the proofs; see
 * `call` in model/Lang.lean. The instance's setup and fill and the
 * bad path are trusted: slot_arena_table.c, slot_arena_prims.h.
 */
#include <stdint.h>
#include \"vm/slot_arena.h\"
#include \"vm/slot_arena_prims.h\"
#include \"concurrency/corelock.h\"
"

end VM.SlotArena

def main : IO Unit :=
  IO.print (Model.emit VM.SlotArena.ctx VM.SlotArena.header
    [VM.SlotArena.allocFn, VM.SlotArena.freeFn, VM.SlotArena.vaFn])
