-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import syscall.dispatch_step

/-! The printer's entry point for syscall/dispatch.c, kept apart from
the proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Syscall.Dispatch
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  -- the exit primitives take the status, the first argument; the
  -- ENOSYS note takes the number
  prim   := fun p => if p = "sys_exit" ∨ p = "sys_exit_group" then s!"{p}(a0)"
                     else if p = "sys_enosys" then s!"{p}(nr)" else s!"{p}()"

/-- The dispatcher: nr and the six arguments (rax; rdi, rsi, rdx,
r10, r8, r9), the result in rax. `left` and `w` are assigned by the
sites' call texts; `st` by the wait primitive through its address,
`len` by getcwd's, `rec` by writev's record test. `src` and `dst` hold the
file references returned by range_begin until range_end. -/
def dispatchFn : Fn :=
  { name := "syscall_dispatch",
    params := "uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5",
    paramNames := ["nr", "a0", "a1", "a2", "a3", "a4", "a5"],
    body := dispatch, retType := "uint64_t", retVal := some (.var "ret"),
    extraLocals := ["left", "w", "st", "len", "rec", "src", "dst"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from syscall/dispatch.lean by `lake build dispatch_gen`.
 * Do not edit. The Lean file holds the dispatcher, the proof that each
 * call which touches user memory is reached only with a checked range
 * inside the user half (sites_checked), and the printer
 * that produced this text. The primitives are syscall/dispatch_prims.h;
 * the HAL calls syscall_dispatch from its syscall entry with the user's
 * registers (arch/x86_64/hal/user_entry.S).
 */
#include <stdint.h>
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
#include \"arch/x86_64/boot/layout.h\"
"

end Syscall.Dispatch

def main : IO Unit :=
  IO.print (Model.emit Syscall.Dispatch.ctx Syscall.Dispatch.header [Syscall.Dispatch.dispatchFn])
