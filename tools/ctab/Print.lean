-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_cinv
import files.calls_fdg_inv_tab
import model.Trie

/-!
# tools/ctab/Print.lean

Prints what tools/ctab.py writes into files/fdg_ctab.lean and
files/calls_fdg_ctab.lean: for the descriptor table's program with
the adaptive lock's real bodies and for the joined calls' program,
the listing as Lean source, an instruction a line, and the pc map's
table as a trie (model/Trie.lean). Run by that script with LEAN_PATH
set, never by lake.
-/

set_option autoImplicit false

open Model

def emit (name : String) (prog : List Instr) (tab : List Nat) : IO Unit := do
  IO.println s!"@@ {name} length {prog.length}"
  IO.println s!"@@ {name} trie"
  IO.println (Tr.ofList tab.toArray).src
  IO.println s!"@@ {name} listing"
  let n := prog.length
  for i in List.range n do
    let ins := (prog[i]?.map Instr.toLean).getD "?"
    IO.println (if i + 1 < n then s!"{ins},   -- {i}" else s!"{ins}   -- {i}")
  IO.println s!"@@ {name} end"

def main : IO Unit := do
  emit "fdg" Files.Fdg.progC Files.Fdg.phiTable
  emit "calls" Files.CallsFdgC.progR Files.CallsFdgC.phiTable
