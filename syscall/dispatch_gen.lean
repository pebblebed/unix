-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import syscall.dispatch

/-! The printer's entry point for syscall/dispatch.c, kept apart from
the proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Syscall.Dispatch
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  -- the one primitive takes the exit status, the first argument
  prim   := fun p => if p = "sys_exit" then "sys_exit(a0)" else s!"{p}()"

def dispatchFn : Fn :=
  { name := "syscall_dispatch",
    params := "uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2",
    paramNames := ["nr", "a0", "a1", "a2"],
    body := dispatch, retType := "uint64_t", retVal := some (.var "ret"),
    extraLocals := ["left"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from syscall/dispatch.lean by `lake build dispatch_gen`.
 * Do not edit. The Lean file holds the dispatcher, the proof that the
 * one call which touches user memory is reached only with a checked
 * range (site_checked: n <= SYS_WRITE_MAX and p + n <= USER_TOP), and
 * the printer that produced this text. The primitives are
 * syscall/dispatch_prims.h; the HAL calls syscall_dispatch from its
 * syscall entry with the user's registers (arch/x86_64/hal/user.S).
 */
#include <stdint.h>
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
#include \"arch/x86_64/boot/layout.h\"
"

end Syscall.Dispatch

def main : IO Unit :=
  IO.print (Model.emit Syscall.Dispatch.ctx Syscall.Dispatch.header [Syscall.Dispatch.dispatchFn])
