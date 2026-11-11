-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import proc.proc_table_step

/-! The printer's entry point for proc/proc_table.c, kept apart from
the proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the step
module, so the C is never emitted from a failed proof. -/

namespace Proc.Table
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g =>
    if g = "all" then "all_procs" else if g = "npid" then "next_pid" else g
  -- a group is a `struct proc *` in the C and an index in the model
  indexed := fun g i =>
    if g = "pid" then s!"{i}->pid" else if g = "nall" then s!"{i}->next_all" else s!"{g}[{i}]"
  prim := fun p => if p = "proc_table_bad_remove" then "proc_table_bad_remove(z)" else s!"{p}()"
  localType := fun x =>
    if x = "p" ∨ x = "z" ∨ x = "q" ∨ x = "prev" ∨ x = "zn" ∨ x = "h" then "struct proc *"
    else "uint64_t"
  wordType := fun x => if x = "all" ∨ x = "nall" then "struct proc *" else "uint64_t"
  indexType := fun x => if x = "pid" ∨ x = "nall" then "struct proc *" else "uint64_t"
  -- every word is touched under proc_lock alone: plain assignments
  -- (proc/INVARIANTS.md, "The table")
  plain := fun w => w = "all" ∨ w = "npid" ∨ w = "pid" ∨ w = "nall"

def nextIdFn : Fn :=
  { name := "proc_table_next_id", params := "void", body := nextIdS,
    retType := "uint64_t", retVal := some (.var "id") }
def enterFn : Fn :=
  { name := "proc_table_enter", params := "struct proc *p", paramNames := ["p"], body := enterS,
    retType := "uint64_t", retVal := some (.var "id") }
def removeFn : Fn :=
  { name := "proc_table_remove", params := "struct proc *z", paramNames := ["z"], body := removeS }
def findFn : Fn :=
  { name := "proc_table_find", params := "uint64_t want", paramNames := ["want"], body := findS,
    retType := "struct proc *", retVal := some (.var "q") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/proc_table.lean by `lake build proc_table_gen`.
 * Do not edit. The Lean files hold the table of thread groups as a
 * program (proc_table.lean), the proofs that the table is a list with
 * no group twice, that pids are distinct and an id is handed out
 * once, that a lookup returns the group with the pid or NULL when
 * none has it, that no removal is of a group off the table, and that
 * every section is bounded (proc_table_inv, proc_table_step), and the
 * printer that produced this text. Every function here is called with
 * proc_lock held: the proofs take the lock around each, and that the
 * callers in proc/proc.c do is trusted. The storage and the bad path
 * are proc/proc_table_prims.h's.
 */
#include <stddef.h>
#include <stdint.h>
#include \"proc/proc_table.h\"
#include \"proc/proc_table_prims.h\"
"

end Proc.Table

def main : IO Unit :=
  IO.print (Model.emit Proc.Table.ctx Proc.Table.header
    [Proc.Table.nextIdFn, Proc.Table.enterFn, Proc.Table.removeFn, Proc.Table.findFn])
