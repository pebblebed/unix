-- Copyright 2026 Pebblebed Management Company, LLC.
import model.FlagStmt
import concurrency.adaptive_gate2
import concurrency.unmasked_rest
import proc.mm_lend
import proc.mm_calls_lend
import memory_management.page_alloc.frame_lend
import memory_management.slab_alloc.slab_lend
import vm.kva_lend
import vm.space_lend
import files.tmpfs_held_lend
import files.vcount_lend
import files.calls_fdg_lend
import devices.tty.ldisc_lend

/-!
# concurrency/unmasked_lend.lean

`Unmasked` and statement-level `stmtFlagFree` instances for the kernel's
emitted adaptive-lock clients with the HAND-OFF lock's bodies inlined
(`progLend`, Linear PEB-1122; the hand-off lock `concurrency/gatelock2.lean`
is the kernel's adaptive lock since PEB-1144).

Every theorem here names no pc and no length of `progLend` by number:
- `stmtFlagFree` checks both `gate2Acquire` and `gate2Release` and each
  client's inlined statement (`test_inline_lend` / `client_inline_lend`),
  yielding `Unmasked progLend` directly via `unmasked_of_stmtFlagFree`
  without expanding `progLend`.
- For `VM.Kva.progLend` and `VM.Space.progLend`, the shootdown exceptions
  are stated through `lmap.φ` (the constructed pc map onto `progA`), never
  by numeric pc of `progLend`.
- `Proc.Mm.progLend` names no pc of `proc/mm.lean` at all (PEB-1121 edits
  `proc/mm.lean` in parallel).
-/

set_option warningAsError true

namespace Concurrency.UnmaskedLend
open Model Files.Unmasked
open Concurrency.Adaptive.Spec (gate2Acquire gate2Release gate2Contract absAcquire absRelease)

/-! ## The hand-off lock's own bodies -/

theorem gate2_stmtFlagFree :
    stmtFlagFree gate2Acquire = true ∧ stmtFlagFree gate2Release = true := by
  decide +kernel

theorem gate2_flagFreeOr_kva :
    contractFlagFreeOr gate2Contract Concurrency.UnmaskedRest.kvaXcallPrims = true := by
  decide +kernel

theorem gate2_flagFreeOr_space :
    contractFlagFreeOr gate2Contract Concurrency.UnmaskedRest.spaceXcallPrims = true := by
  decide +kernel

/-! ## Group A: `proc/mm`, `frame`, `slab`, `kva`, `space` at `progLend` -/

theorem mm_stmtFlagFree_lend :
    stmtFlagFree (Proc.Mm.test gate2Acquire gate2Release) = true := by decide +kernel

theorem mm_unmasked_lend : Unmasked Proc.Mm.progLend := by
  unfold Proc.Mm.progLend
  rw [Proc.Mm.test_inline_lend]
  exact unmasked_of_stmtFlagFree mm_stmtFlagFree_lend

theorem mm_calls_stmtFlagFree_lend :
    stmtFlagFree (Proc.MmCalls.client gate2Acquire gate2Release Proc.MmCalls.MM) = true := by
  decide +kernel

theorem mm_calls_unmasked_lend : Unmasked Proc.MmCalls.progLend := by
  unfold Proc.MmCalls.progLend
  rw [Proc.MmCalls.client_inline_lend]
  exact unmasked_of_stmtFlagFree mm_calls_stmtFlagFree_lend

theorem frame_stmtFlagFree_lend :
    stmtFlagFree (MemoryManagement.Frame.test gate2Acquire gate2Release) = true := by
  decide +kernel

theorem frame_unmasked_lend : Unmasked MemoryManagement.Frame.progLend := by
  unfold MemoryManagement.Frame.progLend
  rw [MemoryManagement.Frame.test_inline_lend]
  exact unmasked_of_stmtFlagFree frame_stmtFlagFree_lend

theorem slab_stmtFlagFree_lend :
    stmtFlagFree (MemoryManagement.Slab.test gate2Acquire gate2Release) = true := by
  decide +kernel

theorem slab_unmasked_lend : Unmasked MemoryManagement.Slab.progLend := by
  unfold MemoryManagement.Slab.progLend
  rw [MemoryManagement.Slab.test_inline_lend]
  exact unmasked_of_stmtFlagFree slab_stmtFlagFree_lend

theorem kva_stmtFlagFree_lend :
    stmtFlagFree (VM.Kva.test gate2Acquire gate2Release) = true := by
  decide +kernel

theorem kva_unmasked_lend : Unmasked VM.Kva.progLend := by
  unfold VM.Kva.progLend
  rw [VM.Kva.test_inline_lend]
  exact unmasked_of_stmtFlagFree kva_stmtFlagFree_lend

/-- In `VM.Kva.progLend`, every instruction that writes `IF` or calls
`"kva_flush_run"` maps under `VM.Kva.lmap.φ` to abstract pc 67 (the
`kva_unmap_run` cross-call shootdown; lifted through `contract_unmasked_outside`
with no `progLend` pc named by number). -/
theorem kva_outside_xcall_lend {pcs : List Nat} {m' : Bool}
    (hav : ∀ pc ∈ pcs, VM.Kva.lmap.φ pc ≠ 67)
    (r : FlagRunOr Concurrency.UnmaskedRest.kvaXcallPrims VM.Kva.progLend false pcs m') :
    m' = false :=
  contract_unmasked_outside gate2_flagFreeOr_kva
    Concurrency.UnmaskedRest.kva_flagFreeOutside
    (fun pc hp => beq_false_of_ne (hav pc hp)) r

theorem space_stmtFlagFree_lend :
    stmtFlagFree (VM.Space.test gate2Acquire gate2Release) = true := by
  decide +kernel

theorem space_unmasked_lend : Unmasked VM.Space.progLend := by
  unfold VM.Space.progLend
  rw [VM.Space.test_inline_lend]
  exact unmasked_of_stmtFlagFree space_stmtFlagFree_lend

/-- In `VM.Space.progLend`, every instruction that writes `IF` or calls a
shootdown primitive (`space_flush`, `space_flush_one`, `space_flush_all`)
maps under `VM.Space.lmap.φ` to abstract pc 69, 180, or 217 (lifted through
`contract_unmasked_outside` with no `progLend` pc named by number). -/
theorem space_outside_xcall_lend {pcs : List Nat} {m' : Bool}
    (hav : ∀ pc ∈ pcs,
      VM.Space.lmap.φ pc ≠ 69 ∧ VM.Space.lmap.φ pc ≠ 180 ∧ VM.Space.lmap.φ pc ≠ 217)
    (r : FlagRunOr Concurrency.UnmaskedRest.spaceXcallPrims VM.Space.progLend false pcs m') :
    m' = false :=
  contract_unmasked_outside gate2_flagFreeOr_space
    Concurrency.UnmaskedRest.space_flagFreeOutside
    (fun pc hp => by
      obtain ⟨h1, h2, h3⟩ := hav pc hp
      change (VM.Space.lmap.φ pc == 69 || VM.Space.lmap.φ pc == 180 || VM.Space.lmap.φ pc == 217) = false
      rw [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]; rfl) r

/-! ## Group B: `tmpfs_held`, `vcount`, `calls_fdg`, `ldisc` at `progLend` -/

theorem tmpfs_held_stmtFlagFree_lend :
    stmtFlagFree (Files.TmpfsHeld.test gate2Acquire gate2Release) = true := by
  decide +kernel

theorem tmpfs_held_unmasked_lend : Unmasked Files.TmpfsHeld.progLend := by
  unfold Files.TmpfsHeld.progLend
  rw [Files.TmpfsHeld.test_inline_lend]
  exact unmasked_of_stmtFlagFree tmpfs_held_stmtFlagFree_lend

theorem vcount_stmtFlagFree_lend :
    stmtFlagFree Files.Vc.testLend = true := by
  decide +kernel

theorem vcount_unmasked_lend : Unmasked Files.Vc.progLend := by
  unfold Files.Vc.progLend
  rw [Files.Vc.test_inline_lend]
  exact unmasked_of_stmtFlagFree vcount_stmtFlagFree_lend

theorem calls_fdg_stmtFlagFree_lend :
    stmtFlagFree (Files.CallsFdg.test gate2Acquire gate2Release) = true := by
  decide +kernel

theorem calls_fdg_unmasked_lend : Unmasked Files.CallsFdgL.progLend := by
  unfold Files.CallsFdgL.progLend
  rw [Files.CallsFdgL.test_inline_lend]
  exact unmasked_of_stmtFlagFree calls_fdg_stmtFlagFree_lend

theorem ldisc_stmtFlagFree_lend :
    stmtFlagFree (Devices.Tty.Lock.client gate2Acquire gate2Release) = true := by
  decide +kernel

theorem ldisc_unmasked_lend : Unmasked Devices.Tty.Lend.progLend := by
  unfold Devices.Tty.Lend.progLend
  rw [Devices.Tty.Lend.client_inline_lend]
  exact unmasked_of_stmtFlagFree ldisc_stmtFlagFree_lend

/-! ## Axiom pins -/

/-- info: 'Concurrency.UnmaskedLend.mm_unmasked_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mm_unmasked_lend
/-- info: 'Concurrency.UnmaskedLend.frame_unmasked_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_unmasked_lend
/-- info: 'Concurrency.UnmaskedLend.slab_unmasked_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slab_unmasked_lend
/-- info: 'Concurrency.UnmaskedLend.kva_outside_xcall_lend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kva_outside_xcall_lend
/-- info: 'Concurrency.UnmaskedLend.space_outside_xcall_lend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms space_outside_xcall_lend
/-- info: 'Concurrency.UnmaskedLend.tmpfs_held_unmasked_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tmpfs_held_unmasked_lend
/-- info: 'Concurrency.UnmaskedLend.ldisc_unmasked_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ldisc_unmasked_lend

end Concurrency.UnmaskedLend
