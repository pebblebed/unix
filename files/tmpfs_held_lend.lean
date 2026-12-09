-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import files.tmpfs_held_thm

/-!
# files/tmpfs_held_lend.lean

files/tmpfs_held_thm.lean's theorems of a tmpfs mount's counts, of the
program with the HAND-OFF acquire and release inlined (`progLend`;
PEB-1099, S4b; at the hand-off bodies since PEB-1144), carried from the program over the lock's specification
by the hand-off bodies' contract (concurrency/adaptive_gate2.lean,
`gate2_frame`), as files/tmpfs_held_c.lean carries them to the
previous bodies. One pass over the abstract program (`respects_lend`:
it reads nothing that is the lock's own, the hand-off bodies' names
among them); no instruction of the program with the hand-off bodies is
examined, and no pc of it is named by its number: a site is said
through the contract's map (`lmap`).

`test_inline_lend`: `progLend` is the test written with the hand-off
bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was).

This module imports the hand-off leaf and the abstract program only: it
reaches nothing of the previous bodies (tools/sealcheck.py) and changes
no statement of files/tmpfs_held_c.lean, which is the theorem of
the previous lock. Sequential consistency only: the
x86-TSO theorems are of the previous bodies (PEB-1125, part 2).
-/

set_option warningAsError true

namespace Files.TmpfsHeld
open Model Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-- The program with the hand-off lock's bodies inlined. -/
def progLend : List Instr := compile (gate2Contract.inline (test absAcquire absRelease)) 0

set_option maxRecDepth 100000 in
/-- The program with the hand-off bodies is the abstract one with
each call of the lock made the call of its hand-off body. -/
theorem test_inline_lend : gate2Contract.inline (test absAcquire absRelease) = test gate2Acquire gate2Release := by
  decide +kernel

/-- The hand-off contract's map for this program: every word and local
but the lock's own kept, the pc map constructed from the statement. -/
abbrev lmap : RMap := gate2Contract.rmap (test absAcquire absRelease)

set_option maxRecDepth 100000 in
/-- The program's instructions read nothing that is the lock's own,
the hand-off bodies' names among them: the one pass the hand-off
contract asks (concurrency/adaptive_gate2.lean, `gate2_client`). -/
theorem respects_lend : respects gate2Keep prog = true := by decide +kernel

/-- The program with the hand-off bodies refines the one over the
specification, by the contract. -/
theorem sim_lend : simOK lmap progLend prog = true :=
  gate2_client (test absAcquire absRelease) respects_lend


/-- A pc of the program with the hand-off lock that is inside a call
of the name lock, said through the map: its image is inside a call of
the name lock in the abstract program (`inNameLock`,
files/tmpfs_held_thm.lean: an instruction of one of the five
`absAcquire`s, a release's exchange, or the pc after it). -/
def inNameLockL (p : Nat) : Prop := inNameLock (lmap.φ p)

/-- **The name lock outlives its holders and waiters, at the hand-off
bodies**: a CPU inside a call of the name lock (`inNameLockL`) is at
the lock of a mount that is there. -/
theorem name_lock_outlives_lend (h : Reach progLend (init n) s) (c : Fin n) (hc : inNameLockL (s.cpu c).pc) :
    s.g "mst" 0 ≠ 0 := by
  obtain ⟨s', hr, he⟩ := gate2_frame (test absAcquire absRelease) respects_lend h
  have hpc := refines_pc lmap he c
  have hw := refines_word lmap he (w := "mst") (by decide) 0
  have hin : inNameLock (s'.cpu c).pc := by rw [← hpc]; exact hc
  have := (name_lock_outlives hr c hin).1
  rw [hw]; exact this

/-- A vnode in use has its storage node, counted and allocated, in
the program with the hand-off lock. -/
theorem in_use_live_lend (h : Reach progLend (init n) s) {x : Nat} (hx : 1 ≤ x) (hv : s.g "vcnt" x ≠ 0) :
    1 ≤ s.g "ocnt" x ∧ s.g "nlive" x = 1 := by
  obtain ⟨s', hr, he⟩ := gate2_frame (test absAcquire absRelease) respects_lend h
  have w1 := refines_word lmap he (w := "vcnt") (by decide) x
  have w2 := refines_word lmap he (w := "ocnt") (by decide) x
  have w3 := refines_word lmap he (w := "nlive") (by decide) x
  rw [w1] at hv
  have := in_use_live hr hx hv
  rw [w2, w3]; exact ⟨this.1, this.2.1⟩

/-- A storage node that is not allocated has no count of either kind
and no name, in the program with the hand-off lock. -/
theorem freed_clean_lend (h : Reach progLend (init n) s) {x : Nat} (hx : 1 ≤ x) (hf : s.g "nlive" x = 0) :
    s.g "ocnt" x = 0 ∧ s.g "vcnt" x = 0 ∧ s.g "names" x = 0 := by
  obtain ⟨s', hr, he⟩ := gate2_frame (test absAcquire absRelease) respects_lend h
  have w1 := refines_word lmap he (w := "vcnt") (by decide) x
  have w2 := refines_word lmap he (w := "ocnt") (by decide) x
  have w3 := refines_word lmap he (w := "nlive") (by decide) x
  have w4 := refines_word lmap he (w := "names") (by decide) x
  rw [w3] at hf
  have := freed_clean hr hx hf
  rw [w1, w2, w4]; exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- After the teardown nothing is counted and no node is allocated,
in the program with the hand-off lock. -/
theorem teardown_leaves_none_lend (h : Reach progLend (init n) s) (hm : s.g "mst" 0 = 0) :
    s.g "held" 0 = 0 ∧ ∀ x, 1 ≤ x → x ≤ NV → s.g "nlive" x = 0 := by
  obtain ⟨s', hr, he⟩ := gate2_frame (test absAcquire absRelease) respects_lend h
  have w1 := refines_word lmap he (w := "mst") (by decide) 0
  have w2 := refines_word lmap he (w := "held") (by decide) 0
  have w3 := fun i => refines_word lmap he (w := "nlive") (by decide) i
  rw [w1] at hm
  have := teardown_leaves_none hr hm
  rw [w2]; exact ⟨this.1, fun x h1 h2 => by rw [w3]; exact this.2 x h1 h2⟩

/-- info: 'Files.TmpfsHeld.name_lock_outlives_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms name_lock_outlives_lend
/-- info: 'Files.TmpfsHeld.in_use_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms in_use_live_lend
/-- info: 'Files.TmpfsHeld.teardown_leaves_none_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_leaves_none_lend

end Files.TmpfsHeld
