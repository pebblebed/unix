-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fdg_tab
import concurrency.adaptive_call

/-!
# files/calls_fdg_inv_tab.lean

The joined program of files/calls_fdg.lean with the adaptive lock's real
bodies (PLAN.md, c26b; over the growing table), and its refinement to
the same program over the lock's specification, by files/fdg_cinv.lean's
method.

`progR` is files/calls_fdg.lean's `test` over `acquire` and
`release`, the bodies concurrency/adaptive.lean proves and the C
calls; files/calls_fdg.lean's `prog` is the same test over
`absAcquire` and `absRelease`. The first is the second with each
call of the lock made the call of its real body, so the pc map is
the one constructed from the statement (model/Call.lean; `phiTable`
is its one-pass table), each lock body mapped by the lock's tables
and every other instruction one to one. The projection `rc` keeps every
word and every local but the lock's private ones, none of which the
joined program's own text names.

The abstract program is a literal (files/calls_fdg_tab.lean's
`prog_eq`). `sim_ok` is by the lock's
contract (model/Call.lean, `Contract.simOK_inline_of`): one pass over
the abstract program and no check of the instructions that inline
the real bodies.

No pc of `progR` and no length of it is named here, and neither the
listing nor the map is written out: this module does not move when
the lock's bodies do (PLAN.md, "x-seal-lock-2"). The listing and the
map's trie as literals, which the x86-TSO check evaluates, are
files/calls_fdg_ctab.lean's.
-/

set_option warningAsError true

namespace Files.CallsFdgC
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The joined program with the lock's real bodies, as the C has it. -/
def progR : List Instr := compile (CallsFdg.test acquire release) 0

/-- The pc map onto files/calls_fdg.lean's `prog`: the one
constructed from the statement (model/Call.lean, `Contract.phiTab`),
tabulated in one pass. -/
def phiTable : List Nat := lockContract.phiTab (CallsFdg.test absAcquire absRelease)

/-- The projection: every word and local but the lock's private ones;
the pc map `phiTable`. -/
def rc : RMap :=
  { keepW := fun w => !(w == "waiters" || w == "state" || w == "onts" || w == "nwait" ||
                        w == "blk" || w == "lk_next" || w == "lk_owner")
    keepL := fun x => !(x == "st" || x == "b" || x == "tk" || x == "sv" || x == "st2" ||
                        x == "w" || x == "more" || x == "cnt" || x == "t" || x == "m" ||
                        x == "wo" || x == "_")
    φ := fun p => phiTable.getD p 2137 }

theorem phi0 : rc.φ 0 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem respects_ok : respects rc CallsFdg.prog = true := by
  rw [CallsFdg.prog_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- The joined program's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (CallsFdg.test absAcquire absRelease)) CallsFdg.prog = true := by
  rw [CallsFdg.prog_eq]; decide +kernel
set_option maxRecDepth 100000 in
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (CallsFdg.test absAcquire absRelease) = CallsFdg.test acquire release := by
  decide +kernel
set_option maxRecDepth 100000 in
/-- The map's pc map is the one constructed from the statement
(model/Call.lean, `Contract.phiT_eq`). -/
theorem rc_phi : rc.φ = lockContract.phi (CallsFdg.test absAcquire absRelease) := by
  rw [← lockContract.phiT_eq lockContract_ok _ (by decide +kernel)]
  funext p
  show phiTable.getD p 2137 = phiTable.getD p (CallsFdg.test absAcquire absRelease).size
  rw [show (CallsFdg.test absAcquire absRelease).size = 2137 by decide +kernel]
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 5200 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rc progR CallsFdg.prog = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (CallsFdg.test absAcquire absRelease) rc rc_phi (by decide)
    respects_lock respects_ok
  rwa [test_inline] at h

end Files.CallsFdgC
