-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import arch.x86_64.hal.fpu_tso

/-! The printer's entry point for arch/x86_64/hal/fpu.c: the save at
an entry from ring 3, the load at a return, and the two writes of an
area. Kept apart from the proof module, which never imports
model/Print.lean (HACKING.md, "Build times"); it imports the
theorems (hal/fpu_tso.lean, which imports hal/fpu_entry.lean), so the
C is never emitted from a proof that fails.

Each function is one statement of hal/fpu_entry.lean's program, the
statement the program itself runs at that place (`save` at 18,
`restore` at 52, `areaInit` at 34, `areaCopy` at 42), so the text
printed here and the instructions the refinement is proved of come
from one term. Each is a `call`: the C is the primitive its text
names (hal/fpu_prims.h), the proof sees the primitive's effect on
`reg` and `area`. The harness around them (ring 3, the crossings, the
stand-in scheduler, the choices) has no C. -/

namespace Arch.FpuEntry
open Model

def ctx : Ctx where
  global := id
  prim   := fun p => s!"{p}()"

def enteredFn : Fn := { name := "fpu_user_entered", params := "void", body := save }
def returnFn : Fn :=
  { name := "fpu_user_return", params := "struct thread *t", paramNames := ["t"], body := restore }
def initFn : Fn :=
  { name := "fpu_area_init", params := "void *area", paramNames := ["area"], body := areaInit }
def copyFn : Fn :=
  { name := "fpu_area_copy", params := "void *dst, const void *src", paramNames := ["dst", "src"],
    body := areaCopy }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/fpu_entry.lean by `lake build fpu_gen`.
 * Do not edit. The Lean file holds the entry and return code as a
 * program with these four bodies in it, and the proof that every
 * state it reaches is a state of hal/fpu.lean's machine: a thread in
 * ring 3 has its own registers, on whichever CPU, whatever ran
 * between (user_registers_prog).
 */
#include <stdint.h>
#include \"arch/x86_64/hal/fpu.h\"
#include \"arch/x86_64/hal/fpu_prims.h\"
"

end Arch.FpuEntry

def main : IO Unit :=
  IO.print (Model.emit Arch.FpuEntry.ctx Arch.FpuEntry.header
    [Arch.FpuEntry.enteredFn, Arch.FpuEntry.returnFn, Arch.FpuEntry.initFn, Arch.FpuEntry.copyFn])
