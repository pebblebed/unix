-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import arch.x86_64.hal.fpu_lazy_tso

/-! The printer's entry point for arch/x86_64/hal/fpu.c: the save at
an entry from ring 3, the load at a return unless the registers are
the thread's already, and the two writes of an area. Kept apart from
the proof modules, which never import model/Print.lean (HACKING.md,
"Build times"); it imports the theorems (hal/fpu_lazy_tso.lean, which
imports hal/fpu_lazy.lean, hal/fpu_tso.lean and hal/fpu_entry.lean),
so the C is never emitted from a proof that fails.

Each function is one statement of hal/fpu_lazy.lean's program, the
statement the program itself runs at that place (fpu_entry.lean's
`save` at 18; `restore` at 55, `areaInit` at 34 and `areaCopy` at 43
of fpu_lazy.lean), so the text printed here and the instructions the
refinements are proved of come from one term. The registers and the
areas move by `call`s: the C is the primitive each call's text names
(hal/fpu_prims.h), the proof sees its effect on `reg` and `area`. The
owner word and the mark are plain C: `owner[c]` is this CPU's slot of
`fpu_owner`, `fcpu[t]` the word `fpu_mark(t)` points to, past the
image in the thread's area frame; `self` is a C local, the current
thread (fpu_user_return's parameter, which user_return_prepare
passes it). The harness around them (ring 3, the crossings, the
stand-in scheduler, the choices, a new thread's mark) has no C. -/

namespace Arch.FpuLazy
open Model

def ctx : Ctx where
  global := id
  indexed := fun g i =>
    if g = "owner" then s!"fpu_owner[{i}].t"
    else if g = "fcpu" then s!"*fpu_mark({i})"
    else s!"{g}[{i}]"
  prim := fun p => s!"{p}()"
  plain := fun g => g = "owner" || g = "fcpu"
  localType := fun x => if x = "o" ∨ x = "self" then "struct thread *" else "uint64_t"
  wordType := fun x => if x = "owner" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "fcpu" then "struct thread *" else "uint64_t"

def enteredFn : Fn := { name := "fpu_user_entered", params := "void", body := FpuEntry.save }
def returnFn : Fn :=
  { name := "fpu_user_return", params := "struct thread *self", paramNames := ["self"],
    body := restore }
def initFn : Fn :=
  { name := "fpu_area_init", params := "void *area", paramNames := ["area"], body := areaInit,
    extraLocals := ["self"] }
def copyFn : Fn :=
  { name := "fpu_area_copy", params := "void *dst, const void *src", paramNames := ["dst", "src"],
    body := areaCopy, extraLocals := ["self"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/fpu_lazy.lean (and fpu_entry.lean) by
 * `lake build fpu_gen`. Do not edit. The Lean files hold the entry
 * and return code as a program with these four bodies in it, the
 * proof that it refines the program that loads at every return
 * (lazy_refines), and the proof that that one is hal/fpu.lean's
 * machine: a thread in ring 3 has its own registers, on whichever
 * CPU, whatever ran between (user_registers_lazy).
 */
#include <stdint.h>
#include \"arch/x86_64/hal/fpu.h\"
#include \"arch/x86_64/hal/fpu_prims.h\"
"

end Arch.FpuLazy

def main : IO Unit :=
  IO.print (Model.emit Arch.FpuLazy.ctx Arch.FpuLazy.header
    [Arch.FpuLazy.enteredFn, Arch.FpuLazy.returnFn, Arch.FpuLazy.initFn, Arch.FpuLazy.copyFn])
