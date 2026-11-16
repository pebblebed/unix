-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import threads.thread_alloc_step
import threads.thread_alloc_cap

/-! The printer's entry point for threads/thread_alloc.c, kept apart
from the modules so that it can be imported. The printer's context,
functions and header live here with `main`, not in the proof modules,
so an edit to model/Print.lean rebuilds the generators alone
(HACKING.md, "Build times"). It imports the step module and the cap's,
which have the theorems, so the C is never emitted from a failed
proof. -/

namespace Threads.Alloc
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g =>
    if g = "chead" then "thread_cache_head" else if g = "cfree" then "thread_cache_free"
    else if g = "reaped" then "thread_reaped" else if g = "clive" then "thread_live" else g
  indexed := fun g i =>
    if g = "cnext" then s!"{i}->reap_next"
    else s!"{g}[{i}]"   -- the lock's words live in the call bodies, never printed
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "t" ∨ x = "h" then "struct thread *" else "uint64_t"
  wordType  := fun x => if x = "chead" ∨ x = "cnext" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "cnext" then "struct thread *" else "uint64_t"
  -- every access to the cache's words is inside the lock's section
  plain   := fun x => x = "chead" ∨ x = "cnext" ∨ x = "cfree" ∨ x = "clive"

def pushFn : Fn :=
  { name := "thread_cache_push", params := "struct thread *t", paramNames := ["t"], body := push }
def popFn : Fn :=
  { name := "thread_cache_pop", params := "void", body := pop, retType := "struct thread *",
    retVal := some (.var "t") }
/-- The cap as the C has it: the word `thread_cap`. The printer writes
a constant's name and never its value (model/Print.lean), so the
text is that of `prog cap` for every `cap`; 0 stands here. -/
def capWord : Expr := cCAP 0

def takeFn : Fn :=
  { name := "thread_live_take", params := "void", body := takeOf capWord, retType := "uint64_t",
    retVal := some (.var "nl") }
def dropFn : Fn :=
  { name := "thread_live_drop", params := "void", body := drop }
def allocFn : Fn :=
  { name := "thread_alloc", params := "void", body := allocOf capWord, retType := "struct thread *",
    retVal := some (.var "t"), extraLocals := ["t", "mb", "nl"] }
def freeFn : Fn :=
  { name := "thread_free", params := "struct thread *t", paramNames := ["t"], body := freeCap }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from threads/thread_alloc.lean by `lake build thread_alloc_gen`.
 * Do not edit. The Lean files hold the thread cache's protocol, the
 * proofs that a record is handed out once and is not on the cache
 * while it is out, that the count is the list and that thread_alloc
 * makes a unit only for a caller that may block
 * (thread_alloc_step.lean), that the live threads are at most
 * thread_cap, whatever number the boot stored there
 * (thread_alloc_cap.lean), and the printer that produced this text.
 * The lock is the core lock (concurrency/corelock.lean), inlined in
 * the proofs and called here. Making a unit, resetting one, the
 * storage and the reaper's loop are thread_alloc_unit.c and
 * thread_alloc_prims.h, trusted.
 */
#include <stdint.h>
#include \"threads/thread.h\"
#include \"threads/thread_alloc_prims.h\"
#include \"concurrency/corelock.h\"
"

end Threads.Alloc

def main : IO Unit :=
  IO.print (Model.emit Threads.Alloc.ctx Threads.Alloc.header
    [Threads.Alloc.pushFn, Threads.Alloc.popFn, Threads.Alloc.takeFn, Threads.Alloc.dropFn,
     Threads.Alloc.allocFn, Threads.Alloc.freeFn])
