-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import vm.space_switch_thm
import vm.space_switch_masked

/-! The printer's entry point for vm/space_switch.c: `space_switch`,
`space_leave` (XCALL_SPACE_LEAVE's handler), `space_evict` and
`space_put`, the statements vm/space_switch.lean's test runs and
vm/space_switch_thm.lean's theorems are of (PLAN.md, v7c and v7c2).
Kept apart from the proof modules so that an edit to model/Print.lean
rebuilds the generators alone, and importing the theorems so that no
C is printed from a proof that fails (HACKING.md, recipe 7).

A function's body is the proved statement after two call texts that
compile to nothing: `me = this_ccb()`, the test's `me := cpu`, and,
in the switch, `bit = UINT64_C(1) << ccb_index(me)`, this CPU's bit
of a mask, which the model has as the cell `cpus[S * MAX_CPUS + me]`.
`body_switch` and `body_leave` say that the listing is the proved
one. The masking primitives print as the HAL's `intr_disable` and
`intr_set`; the test-only flags of vm/space_switch_prims.h replace
them there, and nowhere in the shipped kernel. -/

namespace VM.Switch
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  -- ccb.space is a field of the CPU's control block; no other word
  -- of the model is printed by name: the mask's cells, the copy and
  -- the cross-call's state are inside call texts
  indexed := fun g i => if g = "space" then s!"{i}->space" else s!"{g}[{i}]"
  prim    := fun p =>
    if p = "intr_off" then "was = intr_disable()"
    else if p = "intr_on" then "intr_set(was)"
    else if p = "join_kernel" then "__atomic_fetch_or(&kernel_cpus, bit, __ATOMIC_SEQ_CST)"
    else s!"{p}()"
  localType := fun x =>
    if x = "me" then "struct ccb *"
    else if x = "T" ∨ x = "old" ∨ x = "S" ∨ x = "arg" ∨ x = "cur" then "struct space *"
    else if x = "was" then "bool"
    else "uint64_t"
  wordType  := fun x => if x = "space" then "struct space *" else "uint64_t"
  indexType := fun x => if x = "space" then "struct ccb *" else "uint64_t"
  -- ccb.space is read and written by its own CPU alone, masked or
  -- with preemption off (arch/x86_64/INVARIANTS.md, vm/space_switch.c)
  plain := fun w => w = "space"

/-- `me = this_ccb()`: the test's `me := cpu`, a call text of no
instruction. -/
def meCall : Stmt := .call "me = this_ccb()" .skip
/-- This CPU's bit of a mask: the model's column `me` of the cells. -/
def bitCall : Stmt := .call "bit = UINT64_C(1) << ccb_index(me)" .skip

def switchBody : Stmt := .seq meCall (.seq bitCall switchOn)
def leaveBody : Stmt := .seq meCall leaveOn

/-- The emitted switch is the proved one: the two texts add no
instruction. -/
theorem body_switch : compile switchBody 0 = compile switchOn 0 := by decide
theorem body_leave : compile leaveBody 0 = compile leaveOn 0 := by decide

def switchFn : Fn :=
  { name := "space_switch", params := "struct space *T", paramNames := ["T"],
    body := switchBody, extraLocals := ["me", "bit", "was"] }
def leaveFn : Fn :=
  { name := "space_leave", params := "struct space *arg", paramNames := ["arg"],
    body := leaveBody, extraLocals := ["me"] }
def evictFn : Fn :=
  { name := "space_evict", params := "struct space *S", paramNames := ["S"],
    body := evict, extraLocals := ["members"] }
def putFn : Fn :=
  { name := "space_put", params := "struct space *S", paramNames := ["S"],
    body := put, extraLocals := ["n"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/space_switch.lean by `lake build space_switch_gen`.
 * Do not edit. The Lean file holds the address-space switch, the
 * eviction's handler, the eviction and the last put as programs;
 * vm/space_switch_thm.lean the theorems of this text, an instruction
 * a step, each CPU a thread level and an interrupt level: when
 * space_evict(S) has returned no CPU is in S's mask, has S's root
 * loaded or recorded, or is inside a switch to or from S, so
 * space_destroy's check does not panic (evicted, mask_empty,
 * check_dead), on every run in which a stub starts only outside the
 * switch's masked stretch; vm/space_switch_masked.lean bounds that
 * stretch. The mask's read and the cross-call are call texts whose
 * models are in the Lean file; the primitives and the test-only
 * flags are vm/space_switch_prims.h. What stays trusted:
 * arch/x86_64/INVARIANTS.md, \"vm/space_switch.c\".
 */
#include <stdbool.h>
#include <stdint.h>
#include \"vm/space.h\"
#include \"arch/x86_64/hal/mmu.h\"
#include \"vm/space_switch_prims.h\"
"

end VM.Switch

def main : IO Unit :=
  IO.print (Model.emit VM.Switch.ctx VM.Switch.header
    [VM.Switch.switchFn, VM.Switch.leaveFn, VM.Switch.evictFn, VM.Switch.putFn])
