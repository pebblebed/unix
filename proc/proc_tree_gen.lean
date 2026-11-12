-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import proc.proc_tree_tso

/-! The printer's entry point for proc/proc_tree.c, kept apart from
the proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the proof's
last module, so the C is never emitted from a failed proof. -/

namespace Proc.Tree
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => if g = "initp" then "init_proc" else g
  -- a group is a `struct proc *` in the C, a thread a `struct thread *`,
  -- and each an index in the model
  indexed := fun g i =>
    if g = "st" then s!"{i}->state" else if g = "nthr" then s!"{i}->nthreads"
    else if g = "thr" then s!"{i}->threads" else if g = "gnext" then s!"{i}->group_next"
    else if g = "par" then s!"{i}->parent" else if g = "kids" then s!"{i}->children"
    else if g = "sib" then s!"{i}->sibling" else s!"{g}[{i}]"
  prim := fun p =>
    if p = "proc_tree_bad_child" then "proc_tree_bad_child(p, z)"
    else if p = "proc_tree_bad_thread" then "proc_tree_bad_thread(p, tj)"
    else if p = "proc_tree_orphaned" then "proc_tree_orphaned(c, p)"
    else s!"{p}()"
  localType := fun x =>
    if x = "p" ∨ x = "parent" ∨ x = "z" ∨ x = "q" ∨ x = "prev" ∨ x = "zn" ∨ x = "h" ∨ x = "ip" ∨
        x = "c" ∨ x = "nx" then "struct proc *"
    else if x = "tj" ∨ x = "tf" ∨ x = "tn" ∨ x = "tprev" ∨ x = "tq" then "struct thread *"
    else "uint64_t"
  wordType := fun x =>
    if x = "par" ∨ x = "kids" ∨ x = "sib" ∨ x = "initp" then "struct proc *"
    else if x = "thr" ∨ x = "gnext" then "struct thread *"
    else "uint64_t"
  indexType := fun x => if x = "gnext" then "struct thread *" else "struct proc *"
  -- every word is touched under proc_lock alone: plain assignments
  -- (proc/INVARIANTS.md; proc_tree_tso.lean has them the protected
  -- words of the sections)
  plain := fun w => lockWord w = true

def enterFn : Fn :=
  { name := "proc_tree_enter", params := "struct proc *p, struct proc *parent",
    paramNames := ["p", "parent"], body := enterS, retType := "uint64_t", retVal := some (.var "id"),
    extraLocals := ["id"] }
def threadInFn : Fn :=
  { name := "proc_tree_thread_in", params := "struct proc *p", paramNames := ["p"],
    body := threadInS, retType := "uint64_t", retVal := some (.var "id"), extraLocals := ["id"] }
def joinFn : Fn :=
  { name := "proc_tree_thread_join", params := "struct proc *p, struct thread *tj",
    paramNames := ["p", "tj"], body := joinS }
def leaveFn : Fn :=
  { name := "proc_tree_thread_leave", params := "struct proc *p, struct thread *tj",
    paramNames := ["p", "tj"], body := leaveS }
def threadOutFn : Fn :=
  { name := "proc_tree_thread_out", params := "struct proc *p", paramNames := ["p"],
    body := threadOutS, retType := "uint64_t", retVal := some (.var "nt") }
def exitFn : Fn :=
  { name := "proc_tree_exit", params := "struct proc *p", paramNames := ["p"], body := exitS,
    retType := "struct proc *", retVal := some (.var "parent") }
def reapFn : Fn :=
  { name := "proc_tree_reap", params := "struct proc *p, struct proc *z", paramNames := ["p", "z"],
    body := reapS }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/proc_tree.lean by `lake build proc_tree_gen`.
 * Do not edit. The Lean files hold the parentage tree and the groups'
 * threads as a program (proc_tree.lean), the proofs that the parent
 * words make a forest with every child on its parent's list once,
 * that a group's list is its threads and its count their number, that
 * it is live exactly while the count is not 0, and that a record in
 * hand is off the table and no other CPU's (proc_tree_thm, and
 * proc_tree_tso for x86-TSO), and the printer that produced this
 * text. Every function here is called with proc_lock held: the proofs
 * take the lock around each, and that the callers in proc/proc.c do
 * is trusted. The storage's names, the bad paths and the two calls
 * the exit makes out of the model (the orphaned-group check and the
 * free) are proc/proc_tree_prims.h's.
 */
#include <stddef.h>
#include <stdint.h>
#include \"proc/proc_table.h\"
#include \"proc/proc_tree.h\"
#include \"proc/proc_tree_prims.h\"
"

end Proc.Tree

def main : IO Unit :=
  IO.print (Model.emit Proc.Tree.ctx Proc.Tree.header
    [Proc.Tree.enterFn, Proc.Tree.threadInFn, Proc.Tree.joinFn, Proc.Tree.leaveFn,
     Proc.Tree.threadOutFn, Proc.Tree.exitFn, Proc.Tree.reapFn])
