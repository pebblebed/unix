-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_lending
import files.calls_fdg

/-!
# files/calls_fdg_lend.lean

The joined program of files/calls_fdg.lean with the LENDING acquire
and release inlined (`progLend`; PEB-1099, S4b), and its refinement
to the same program over the lock's specification, by the lending
bodies' contract (concurrency/adaptive_lending.lean): what
files/calls_fdg_inv_tab.lean has of the previous bodies. One pass
over the abstract program (`respects_lend`); no instruction of the
program with the lending bodies is examined and no pc of it named.

Carried here: the refinement (`sim_lend`) and the frame
(`refines_lend`: every state reached with the lending bodies is,
through the map, a state files/calls_fdg.lean's `prog` reaches).
The nine theorems files/calls_fdg_inv.lean reads off the previous
bodies' program through the table's program (open_file_count,
freed_unheld, call_holds and the rest) are carried by
files/calls_fdg_inv_lend.lean, a module of its own: they are
composed with files/calls_fdg_ci.lean's map, whose modules import
files/fdg_cinv.lean and so the previous bodies, and this one stays
clear of them.

`test_inline_lend`: `progLend` is the joined test written with the
lending bodies as they enter the contract (`lendAcquire`, `lendRelease`:
concurrency/lendlock2.lean's with their names made the lock's own,
which concurrency/lendlock2_equiv.lean ties step for step to the
program concurrency/lendlock2.c, the kernel's lock since the switch
of PEB-1099, is printed from).

This module imports the lending leaf and the abstract program only:
it reaches nothing of the previous bodies (tools/sealcheck.py).
Sequential consistency only (PEB-1125, part 2, for x86-TSO).
-/

set_option warningAsError true

namespace Files.CallsFdgL
open Model Concurrency.Adaptive.Spec

variable {n : Nat}

/-- The joined program with the lending lock's bodies inlined. -/
def progLend : List Instr := compile (lendContract.inline (CallsFdg.test absAcquire absRelease)) 0

set_option maxRecDepth 100000 in
/-- The program with the lending bodies is the abstract one with
each call of the lock made the call of its lending body. -/
theorem test_inline_lend : lendContract.inline (CallsFdg.test absAcquire absRelease) = CallsFdg.test lendAcquire lendRelease := by
  decide +kernel

/-- The lending contract's map for the joined program. -/
abbrev lmap : RMap := lendContract.rmap (CallsFdg.test absAcquire absRelease)

set_option maxRecDepth 100000 in
/-- The joined program's instructions read nothing that is the lock's
own, the lending bodies' names among them: the one pass the lending
contract asks. -/
theorem respects_lend : respects lendKeep CallsFdg.prog = true := by decide +kernel

/-- The joined program with the lending bodies refines the one over
the specification, by the contract. -/
theorem sim_lend : simOK lmap progLend CallsFdg.prog = true :=
  lending_client (CallsFdg.test absAcquire absRelease) respects_lend

/-- Every state the joined program reaches with the lending bodies
is, through the map, a state files/calls_fdg.lean's `prog` reaches. -/
theorem refines_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ s', Reach CallsFdg.prog (init n) s' ∧ lmap.absS s = lmap.projS s' :=
  lending_frame (CallsFdg.test absAcquire absRelease) respects_lend h

/-- info: 'Files.CallsFdgL.refines_lend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refines_lend

end Files.CallsFdgL
