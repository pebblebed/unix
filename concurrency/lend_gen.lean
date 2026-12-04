-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import concurrency.lend

/-! The printer's entry point for concurrency/lend.c, kept apart from
the module so that it can be imported. It imports the proof so that
lend.c cannot be emitted from a model whose proof fails. The printer's
context, functions and header live here with `main`, not in the proof
module, so an edit to model/Print.lean rebuilds the generators alone
(HACKING.md, "Build times"). -/

namespace Concurrency.Lend
open Model

/-! ## Emitting C -/

/-- The model's word `t * NPRIO + p` of a per-thread array is the C's
`t->name[p]`: the index's text is split at the multiplication the
model's `idx` writes, and the thread is the pointer, not the id the
printer converts it to where a number is expected. -/
def perLevel (name i : String) : String :=
  match i.splitOn " * 4 + " with
  | [t, p] =>
    let t := if t.startsWith "thread_tid(" ∧ t.endsWith ")" then (t.drop 11).dropEnd 1 else t
    s!"{t}->{name}[{p}]"
  | _ => s!"#error \"{name}[{i}]: not a thread and a level\""

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "inh" then s!"{i}->inheritor"
    else if g = "tepri" then s!"{i}->epri"
    else if g = "lent" then perLevel "lent" i
    else if g = "back" then perLevel "back" i
    else s!"{g}[{i}]"
  prim    := fun p => if p = "lend_changed" then "lend_changed(t)" else s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if x = "i" ∨ x = "t" then "struct thread *"
    else if x = "ts" then "struct adaptive *"
    else "uint64_t"
  wordType := fun x => if x = "inh" then "struct thread *" else "uint64_t"
  indexType := fun x =>
    if x = "inh" ∨ x = "tepri" then "struct adaptive *" else "uint64_t"

def inheritFn : Fn :=
  { name := "lend_inherit", params := "struct adaptive *ts, struct thread *t, uint64_t p",
    paramNames := ["ts", "t", "p"], body := inherit, retType := "uint64_t",
    retVal := some (.var "ok") }
def waiveFn : Fn :=
  { name := "lend_waive", params := "struct adaptive *ts", paramNames := ["ts"], body := waive }
def returnFn : Fn :=
  { name := "lend_return", params := "struct adaptive *ts, struct thread *t",
    paramNames := ["ts", "t"], body := giveBack }
def scanFn : Fn :=
  { name := "lend_epri", params := "struct thread *t, uint64_t b", paramNames := ["t", "b"],
    body := scan, retType := "uint64_t", retVal := some (.var "r") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/lend.lean by `lake build lend_gen`.
 * Do not edit. The Lean file holds the lending record, its invariant,
 * and the printer that produced this text. The record is the lock's
 * (`ts` is the lock, as in the lending lock's statements, where the
 * record's index is the lock's); the lock's chain lock is held by the
 * caller; lend_changed is lend_prims.h.
 */
#include <stdint.h>
#include \"concurrency/lend.h\"
#include \"concurrency/lend_prims.h\"
"

end Concurrency.Lend

def main : IO Unit :=
  IO.print (Model.emit Concurrency.Lend.ctx Concurrency.Lend.header
    [Concurrency.Lend.inheritFn, Concurrency.Lend.waiveFn, Concurrency.Lend.returnFn,
     Concurrency.Lend.scanFn])
