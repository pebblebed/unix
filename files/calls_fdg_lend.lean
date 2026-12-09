-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import files.calls_fdg

/-!
# files/calls_fdg_lend.lean

The joined program of files/calls_fdg.lean with the HAND-OFF acquire
and release inlined (`progLend`; PEB-1099, S4b; at the hand-off bodies since PEB-1144), and its refinement
to the same program over the lock's specification, by the hand-off
bodies' contract (concurrency/adaptive_gate2.lean): what
files/calls_fdg_inv_tab.lean has of the previous bodies. One pass
over the abstract program (`respects_lend`); no instruction of the
program with the hand-off bodies is examined and no pc of it named.

Carried here: the refinement (`sim_lend`) and the frame
(`refines_lend`: every state reached with the hand-off bodies is,
through the map, a state files/calls_fdg.lean's `prog` reaches).
The nine theorems files/calls_fdg_inv.lean reads off the previous
bodies' program through the table's program (open_file_count,
freed_unheld, call_holds and the rest) are carried by
files/calls_fdg_inv_lend.lean, a module of its own: they are
composed with files/calls_fdg_ci.lean's map, whose modules import
files/fdg_cinv.lean and so the previous bodies, and this one stays
clear of them.

`test_inline_lend`: `progLend` is the joined test written with the
hand-off bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was).

This module imports the hand-off leaf and the abstract program only:
it reaches nothing of the previous bodies (tools/sealcheck.py).
Sequential consistency only (PEB-1125, part 2, for x86-TSO).
-/

set_option warningAsError true

namespace Files.CallsFdgL
open Model Concurrency.Adaptive.Spec

variable {n : Nat}

/-- The joined program with the hand-off lock's bodies inlined. -/
def progLend : List Instr := compile (gate2Contract.inline (CallsFdg.test absAcquire absRelease)) 0

set_option maxRecDepth 100000 in
/-- The program with the hand-off bodies is the abstract one with
each call of the lock made the call of its hand-off body. -/
theorem test_inline_lend : gate2Contract.inline (CallsFdg.test absAcquire absRelease) = CallsFdg.test gate2Acquire gate2Release := by
  decide +kernel

/-- The hand-off contract's map for the joined program. -/
abbrev lmap : RMap := gate2Contract.rmap (CallsFdg.test absAcquire absRelease)

set_option maxRecDepth 100000 in
/-- The joined program's instructions read nothing that is the lock's
own, the hand-off bodies' names among them: the one pass the hand-off
contract asks. -/
theorem respects_lend : respects gate2Keep CallsFdg.prog = true := by decide +kernel

/-- The joined program with the hand-off bodies refines the one over
the specification, by the contract. -/
theorem sim_lend : simOK lmap progLend CallsFdg.prog = true :=
  gate2_client (CallsFdg.test absAcquire absRelease) respects_lend

/-- Every state the joined program reaches with the hand-off bodies
is, through the map, a state files/calls_fdg.lean's `prog` reaches. -/
theorem refines_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ s', Reach CallsFdg.prog (init n) s' ∧ lmap.absS s = lmap.projS s' :=
  gate2_frame (CallsFdg.test absAcquire absRelease) respects_lend h

/-- info: 'Files.CallsFdgL.refines_lend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refines_lend

end Files.CallsFdgL
