-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import arch.x86_64.hal.sigreturn

/-! The printer's entry point for arch/x86_64/hal/sigreturn.c, kept
apart from the proof module so that an edit to model/Print.lean
rebuilds the generators alone (HACKING.md, "Build times"). -/

namespace Arch.Sigreturn
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => p

/-- The thread's ring-3 frame, the kernel's copy of the user's
ucontext, and where uc_sigmask goes. What the calls read is assigned
by their texts. The result is whether the frame was rewritten. -/
def restoreFn : Fn :=
  { name := "signal_frame_restore",
    params := "struct trap_frame *f, const uint8_t *uc, uint64_t *mask",
    paramNames := ["f", "uc", "mask"],
    body := restore, retType := "bool", returns := some (.ne (.var "ret") (.lit 0)),
    extraLocals := ["rip", "ucs", "uss", "ucf", "raw", "cur"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/sigreturn.lean by `lake build
 * sigreturn_gen`. Do not edit. The Lean file holds rt_sigreturn's
 * rewriting of a thread's ring-3 frame from a context the user
 * wrote, the proof that whatever that context holds the frame gets
 * an instruction pointer below USER_TOP, ring 3's selectors, and
 * flags with IF set, IOPL 0 and of the context's nothing but the
 * ten flags of Linux's FIX_EFLAGS (restore_user), that a refused
 * context changes nothing (write_checked), and the printer that
 * produced this text. (x) % (2 * F) - (x) % (F) is x & F, and
 * x - (x) % (4) is x & ~3. The reads and writes are
 * hal/sigreturn_prims.h (hal/signal.c).
 */
#include <stdbool.h>
#include <stdint.h>
#include \"arch/x86_64/hal/sigreturn_prims.h\"
"

end Arch.Sigreturn

def main : IO Unit :=
  IO.print (Model.emit Arch.Sigreturn.ctx Arch.Sigreturn.header [Arch.Sigreturn.restoreFn])
