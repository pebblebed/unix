-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import arch.x86_64.hal.fpu_lazy_tso
import arch.x86_64.hal.fpu_defer_tso

/-! The printer's entry point for arch/x86_64/hal/fpu.c: the forced
save, the load at a return unless the registers are the thread's
already, and the two writes of an area. Kept apart from the proof
modules, which never import model/Print.lean (HACKING.md, "Build
times"); it imports the theorems (hal/fpu_defer_tso.lean, which
imports hal/fpu_defer_thm.lean and the modules beneath it, and
hal/fpu_lazy_tso.lean for the return's test), so the C is never
emitted from a proof that fails.

Each function is one statement of hal/fpu_defer.lean's program, the
statement the program itself runs at that place: `sync` (of `self` at
13, 25 and 36, of `cur` at 239; printed once, of its parameter `t`),
hal/fpu_lazy.lean's `restore` at 48, `areaInit` at 13 and `areaCopy`
at 25 and 36. So the text printed here and the instructions the
invariant is proved of come from one term. The registers and the
areas move by `call`s: the C is the primitive each call's text names
(hal/fpu_prims.h), the proof sees its effect on `reg` and `area`. The
owner word and the mark are plain C: `owner[c]` is this CPU's slot of
`fpu_owner`, `fcpu[t]` the word `fpu_mark(t)` points to, past the
image in the thread's area frame (read in fpu_sync through
`fpu_mark_peek`, which is 0 for a thread with no area); `self` is a C
local, the current thread (fpu_user_return's parameter, which
user_return_prepare passes it). fpu_sync's test and save are masked
(the calls' texts): the model takes no switch between them. The
harness around them (ring 3, the crossings, the loop, the choices)
has no C; the hook's call before the switch is printed by
scheduler/loop_gen.lean. -/

namespace Arch.FpuDefer
open Model

def ctx : Ctx where
  global := id
  indexed := fun g i =>
    if g = "owner" then s!"fpu_owner[{i}].t"
    else if g = "fcpu" then s!"*fpu_mark({i})"
    else s!"{g}[{i}]"
  prim := fun p => s!"{p}()"
  plain := fun g => g = "owner" || g = "fcpu"
  localType := fun x => if x = "o" ∨ x = "so" ∨ x = "self" ∨ x = "t" then "struct thread *"
                        else if x = "was" then "bool" else "uint64_t"
  wordType := fun x => if x = "owner" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "fcpu" then "struct thread *" else "uint64_t"

def syncFn : Fn :=
  { name := "fpu_sync", params := "struct thread *t", paramNames := ["t"], body := sync "t",
    extraLocals := ["was", "sf"] }
def returnFn : Fn :=
  { name := "fpu_user_return", params := "struct thread *self", paramNames := ["self"],
    body := FpuLazy.restore }
def initFn : Fn :=
  { name := "fpu_area_init", params := "void *area", paramNames := ["area"], body := areaInit,
    extraLocals := ["self"] }
def copyFn : Fn :=
  { name := "fpu_area_copy", params := "void *dst, const void *src", paramNames := ["dst", "src"],
    body := areaCopy imageOut, extraLocals := ["self"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/fpu_defer.lean (and fpu_lazy.lean) by
 * `lake build fpu_gen`. Do not edit. The Lean files hold these four
 * bodies in the scheduler loop's own program, with fpu_sync before
 * its switch; the proof that a thread in ring 3 has its own registers
 * and the CPU no other thread's, though nothing is saved at the entry
 * from ring 3 (user_registers_defer, no_other_in_ring3); that a kernel
 * read of a thread's area reads its state (read_is_state); and that a
 * thread that is not running has its state in its area
 * (off_cpu_saved; under x86-TSO, fpu_defer_tso.lean).
 */
#include <stdbool.h>
#include <stdint.h>
#include \"arch/x86_64/hal/fpu.h\"
#include \"arch/x86_64/hal/fpu_prims.h\"
"

end Arch.FpuDefer

def main : IO Unit :=
  IO.print (Model.emit Arch.FpuDefer.ctx Arch.FpuDefer.header
    [Arch.FpuDefer.syncFn, Arch.FpuDefer.returnFn, Arch.FpuDefer.initFn, Arch.FpuDefer.copyFn])
