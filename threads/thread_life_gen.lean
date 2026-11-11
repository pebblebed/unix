-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import threads.thread_life_thm

/-! The printer's entry point for threads/thread_life.c: `thread_exit`
and `thread_reap`. Kept apart from the proof modules, which never
import model/Print.lean (HACKING.md, "Build times"); it imports the
theorems, so the C is never emitted from a proof that fails. -/

namespace Threads.Life
open Model

/-! ## Emitting C

The two functions are printed; the loop around them, loop.lean's
init and the choices are the harness. `schedule(st)` and
`thread_free(rz)` print as the calls their text names (module
docstring of thread_life.lean), the mark has no C, and `sq` is the
exit's "no sleep-queue lock held", a zero stored in ccb.block_lock. -/

def ctx : Ctx where
  global  := fun g =>
    if g = "zombies" then "thread_zombies"
    else if g = "reaping" then "thread_reaping"
    else if g = "reap_busy" then "thread_reap_busy" else g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "current" then s!"{i}->current"
    else if g = "reap_next" then s!"{i}->reap_next"
    else if g = "blk" then s!"{i}->block_lock"
    else s!"{g}[{i}]"
  prim    := fun p => if p = "intr_disable" then "(void)intr_disable()" else s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "xt" ∨ x = "xold" ∨ x = "xseen" ∨ x = "rz" ∨ x = "rn"
                        then "struct thread *" else "uint64_t"
  wordType  := fun x => if x = "current" ∨ x = "zombies" ∨ x = "reaping" ∨ x = "reap_next"
                        then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "state" ∨ x = "reap_next" then "struct thread *"
                        else if x = "current" ∨ x = "blk" then "struct ccb *" else "uint64_t"

def exitFn : Fn := { name := "thread_exit", params := "void", body := threadExit ENTRY }
def reapFn : Fn :=
  { name := "thread_reap", params := "void", body := threadReap, retType := "bool",
    returns := some (.eq (.var "rmore") (.lit 1)) }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from threads/thread_life.lean by `lake build thread_life_gen`.
 * Do not edit. The Lean files hold the exit path and the reaper's
 * pass as a program around the scheduler loop, the simulation that
 * brings scheduler/loop.lean's invariant to it, and the lifetime
 * theorem (threads/thread_life_thm.lean): a record reaches
 * thread_free only after its thread's final switch-out is published,
 * off every run queue, owned by no CPU, in no wake, and once.
 */
#include <stdbool.h>
#include <stdint.h>
#include \"threads/thread.h\"
#include \"threads/thread_life_prims.h\"
"

end Threads.Life

def main : IO Unit :=
  IO.print (Model.emit Threads.Life.ctx Threads.Life.header
    [Threads.Life.exitFn, Threads.Life.reapFn])
