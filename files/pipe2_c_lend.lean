-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_c
import concurrency.adaptive_gate2

/-!
# files/pipe2_c_lend.lean

files/pipe2_c.lean's carry is of any lock that passes the contract's
checks. This file hands it the kernel's lock: the bodies, maps and
private names of concurrency/adaptive_gate2.lean, as
files/vcount_lend.lean, files/fdg_lend.lean and proc/mm_lend.lean
take them. Making `kernelLock` runs the three checks of the `Lock`
structure on those bodies, so the theorems of pipe2_c.lean are of the
pipe's program with the lock the kernel links (PEB-1053).
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Pipe2
open Model
open Concurrency.Adaptive.Spec (gate2Acquire gate2Release gate2AcquireMap gate2ReleaseMap
  gate2Words gate2Locals)

/-- The kernel's adaptive lock as pipe2_c.lean's parameter. -/
def kernelLock : Lock :=
  { acq := gate2Acquire, rel := gate2Release, ma := gate2AcquireMap, mr := gate2ReleaseMap,
    ws := gate2Words, xs := gate2Locals }

/-- The pipe's program with the kernel's lock inlined. -/
def progK : List Instr := progC kernelLock

/-- Every step of `progK` is matched by the abstract program. -/
theorem sim_ok_kernel : simOK (rmap kernelLock) progK prog = true := sim_ok kernelLock

/-- info: 'Files.Pipe2.sim_ok_kernel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sim_ok_kernel

end Files.Pipe2
