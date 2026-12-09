-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext_lend
import files.fdg_lend

/-!
# files/unmasked_lend.lean

No lock above the core is touched masked, of the two listings of
files/ that inline the adaptive lock's bodies, with the HAND-OFF
acquire and release inlined (PEB-1099, S4b; at the hand-off bodies since PEB-1144): files/unmasked.lean's
`fscontext_unmasked` and `fdg_unmasked` say it of the listings with
the lock's specification and with the previous bodies; these two say
it of the listings with the hand-off bodies
(files/fscontext_lend.lean's and files/fdg_lend.lean's `progLend`).
Each is an evaluation over its listing: no instruction of it writes
the interrupt flag (model/Flag.lean, `unmasked_of_free`). The
hand-off bodies alone have the same in
concurrency/adaptive_gate2.lean (`gate2_acquire_unmasked`,
`gate2_release_unmasked`).

This module imports those two files only: it reaches nothing of the
previous bodies (tools/sealcheck.py) and changes no statement of
files/unmasked.lean.
-/

set_option warningAsError true

namespace Files.Unmasked
open Model

set_option maxRecDepth 100000 in
/-- A filesystem context's lock: the listing with the hand-off lock's
bodies. -/
theorem fscontext_unmasked_lend : Unmasked Files.Fsc.progLend :=
  unmasked_of_free (by decide +kernel)

set_option maxRecDepth 100000 in
/-- A descriptor table's lock, likewise. -/
theorem fdg_unmasked_lend : Unmasked Files.Fdg.progLend :=
  unmasked_of_free (by decide +kernel)

/-- info: 'Files.Unmasked.fscontext_unmasked_lend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fscontext_unmasked_lend
/-- info: 'Files.Unmasked.fdg_unmasked_lend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fdg_unmasked_lend

end Files.Unmasked
