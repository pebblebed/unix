-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import arch.x86_64.hal.trap

/-! The printer's entry point for arch/x86_64/hal/trap.c, kept apart
from the proof module so that an edit to model/Print.lean rebuilds
the generators alone (HACKING.md, "Build times"). -/

namespace Arch.Trap
open Model

/-- No shared word is read or written: everything is a call's text. -/
def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"
  localType := fun x => if x = "fn" then "intr_handler_fn" else "uint64_t"

/-- `intr_dispatch(f)`, called by entry.S with the frame it built.
`ring`, `vec`, `fn` and `fixed` are assigned by the calls' texts;
`w` is the proof's and has no C. -/
def dispatchFn : Fn :=
  { name := "intr_dispatch", params := "struct trap_frame *f", paramNames := ["f"],
    body := dispatchBody, extraLocals := ["ring", "vec", "fn", "fixed"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/trap.lean by `lake build trap_gen`.
 * Do not edit. The Lean file holds the dispatch, the proof that with
 * no handler a CPU exception from ring 0 is written to only by
 * uaccess_fixup(f), at a page fault, and returns only when it landed,
 * every other one and every unregistered external vector reaching a
 * panic (kernel_fault, writer_calls, panic_held, stray_never_returns,
 * stray_panic_held), and the printer that produced this text. The
 * trusted remainder (the names, the dump, the handler table) is
 * hal/trap_glue.c, declared in hal/trap_prims.h.
 */
#include <stdint.h>
#include \"arch/x86_64/hal/trap.h\"
#include \"arch/x86_64/hal/trap_prims.h\"
#include \"arch/x86_64/hal/user.h\"
#include \"arch/x86_64/hal/smp.h\"
#include \"threads/thread_prims.h\"
#include \"devices/console/console.h\"
#include \"lib/panic.h\"
"

end Arch.Trap

def main : IO Unit :=
  IO.print (Model.emit Arch.Trap.ctx Arch.Trap.header [Arch.Trap.dispatchFn])
