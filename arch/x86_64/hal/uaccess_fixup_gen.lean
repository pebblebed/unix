-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import arch.x86_64.hal.uaccess_fixup

/-! The printer's entry point for arch/x86_64/hal/uaccess_fixup.c,
kept apart from the proof module so that an edit to model/Print.lean
rebuilds the generators alone (HACKING.md, "Build times"). -/

namespace Arch.UaccessFixup
open Model

/-! ## Emitting C -/

/-- The table's words are the fields of the section's entries; they
are read plainly, nothing writing them. -/
def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"
  indexed := fun name i => s!"uaccess_fixup_start[{i}].{name}"
  plain := fun _ => true

/-- `uaccess_fixup(f)`: true when the frame's rip was a site and is
now its landing. `cr2`, `rip` and `n` are assigned by the calls'
texts. -/
def fixupFn : Fn :=
  { name := "uaccess_fixup", params := "struct trap_frame *f", paramNames := ["f"],
    body := fixupBody, retType := "bool", returns := some (.eq (.var "ret") (.lit 1)),
    extraLocals := ["cr2", "rip", "n"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/uaccess_fixup.lean by `lake build
 * uaccess_fixup_gen`. Do not edit. The Lean file holds the fix-up
 * table's walk, the proof that its answer is the model's fixup over
 * the table (walk_is_fixup: the first entry whose site is the
 * frame's rip, for a fault below USER_TOP, and no other), and the
 * printer that produced this text. The table's declaration is
 * hal/uaccess_fixup_prims.h.
 */
#include <stdbool.h>
#include <stdint.h>
#include \"arch/x86_64/hal/uaccess_fixup_prims.h\"
#include \"arch/x86_64/hal/user.h\"
#include \"arch/x86_64/hal/trap.h\"
#include \"arch/x86_64/hal/cpu_prims.h\"
#include \"arch/x86_64/boot/layout.h\"
"

end Arch.UaccessFixup

def main : IO Unit :=
  IO.print (Model.emit Arch.UaccessFixup.ctx Arch.UaccessFixup.header
    [Arch.UaccessFixup.fixupFn])
