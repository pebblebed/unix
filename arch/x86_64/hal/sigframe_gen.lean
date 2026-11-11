-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import arch.x86_64.hal.sigframe

/-! The printer's entry point for arch/x86_64/hal/sigframe.c, kept
apart from the proof module so that an edit to model/Print.lean
rebuilds the generators alone (HACKING.md, "Build times"). -/

namespace Arch.Sigframe
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"

/-- The placement and the copy: the stack pointer to build below, the
caller's buffer, and what the fill composes the frame from. `left`
is assigned by the copy's text. The result is the frame's address,
or 0. -/
def putFn : Fn :=
  { name := "signal_frame_put",
    params := "uint64_t sp, uint8_t *buf, const struct trap_frame *f, const struct thread *t, const struct signal_delivery *d",
    paramNames := ["sp", "buf", "f", "t", "d"],
    body := framePut, retType := "uint64_t", retVal := some (.var "ret"),
    extraLocals := ["left"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/sigframe.lean by `lake build
 * sigframe_gen`. Do not edit. The Lean file holds the placement of a
 * signal's frame below a stack pointer ring 3 chose, the proof that
 * no subtraction in it wraps and that the range copied out is below
 * that pointer, inside the user half and inside the kernel buffer
 * (frame_within, frame_layout), and the printer that produced this
 * text. x - (x) % (64) is x rounded down to 64. The fill is
 * hal/sigframe_prims.h (hal/signal.c).
 */
#include <stdint.h>
#include \"arch/x86_64/hal/sigframe_prims.h\"
#include \"arch/x86_64/hal/user.h\"
#include \"arch/x86_64/hal/fpu.h\"
#include \"arch/x86_64/boot/layout.h\"
"

end Arch.Sigframe

def main : IO Unit :=
  IO.print (Model.emit Arch.Sigframe.ctx Arch.Sigframe.header [Arch.Sigframe.putFn])
