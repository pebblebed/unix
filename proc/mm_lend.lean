-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import proc.mm_thm

/-!
# proc/mm_lend.lean

proc/mm_thm.lean's lifetime theorem of the program with the HAND-OFF
acquire and release inlined (`progLend`; PEB-1099, S4b; at the hand-off bodies since PEB-1144), carried from
the program over the lock's specification by the hand-off bodies'
contract (concurrency/adaptive_gate2.lean, `gate2_frame`), as
proc/mm_c.lean carries it to the previous bodies. One pass over the
abstract program (`respects_lend`: it reads nothing that is the
lock's own, the hand-off bodies' names among them); no instruction of
the program with the hand-off bodies is examined.

`lock_outlives_lend`: a CPU at ANY instruction of a hand-off acquire
or release inlined in a memory call or in mm_fork is at the lock of
an mm that is allocated. `group_mm_live_lend` is the words' theorem.
"Inside a call of the lock" is said through the contract's map
(`inLockL`), so no pc of the inlined program is named by its number.

`test_inline_lend`: `progLend` is the test written with the hand-off
bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was).

This module imports the hand-off leaf and the abstract program only:
it reaches nothing of the previous bodies (tools/sealcheck.py), and
it changes no statement of proc/mm_c.lean, which is the theorem
of the previous lock. Sequential consistency only:
the x86-TSO theorems are of the previous bodies (PEB-1125, part 2).
-/

set_option warningAsError true

namespace Proc.Mm
open Model Concurrency.Adaptive.Spec

/-- The program with the hand-off lock's bodies inlined. -/
def progLend : List Instr := compile (gate2Contract.inline (test absAcquire absRelease)) 0

set_option maxRecDepth 100000 in
/-- The program with the hand-off bodies is the abstract one with
each call of the lock made the call of its hand-off body. -/
theorem test_inline_lend : gate2Contract.inline (test absAcquire absRelease) = test gate2Acquire gate2Release := by
  decide +kernel

variable {n : Nat} {s : Sys n}

set_option maxRecDepth 100000 in
/-- The test's instructions read nothing that is the lock's own, the
hand-off bodies' names among them: the one pass the hand-off contract
asks (concurrency/adaptive_gate2.lean, `gate2_client`). -/
theorem respects_lend : respects gate2Keep prog = true := by decide +kernel

/-- The program with the hand-off bodies refines the one over the
specification, by the contract. -/
theorem sim_lend :
    simOK (gate2Contract.rmap (test absAcquire absRelease)) progLend prog = true :=
  gate2_client (test absAcquire absRelease) respects_lend

/-- A pc of the program with the hand-off bodies that is inside a call
of the lock, said through the map (proc/mm_c.lean, `inLockC`). -/
def inLockL (p : Nat) : Bool :=
  mmSites.inCall ((gate2Contract.rmap (test absAcquire absRelease)).φ p)

/-- **The lock outlives its holders and waiters, at the hand-off
bodies**: a CPU inside a call of the lock is at the lock of an mm
that is allocated. -/
theorem lock_outlives_lend (h : Reach progLend (init n) s) (c : Fin n)
    (hc : inLockL (s.cpu c).pc = true) : s.g "mlive" ((s.cpu c).l "l") = 1 := by
  obtain ⟨s', hr, he⟩ := gate2_frame (test absAcquire absRelease) respects_lend h
  have hpc := refines_pc (gate2Contract.rmap (test absAcquire absRelease)) he c
  have hl := refines_local (gate2Contract.rmap (test absAcquire absRelease)) he c (x := "l") (by decide)
  have hw := refines_word (gate2Contract.rmap (test absAcquire absRelease)) he (w := "mlive") (by decide)
    ((s.cpu c).l "l")
  have hin : mmSites.inCall (s'.cpu c).pc = true := by rw [← hpc]; exact hc
  have := lock_outlives hr c hin
  rw [hw, hl]; exact this

/-- A group's mm has a count, is allocated, has a space, and the
space has its reference, in the program with the hand-off lock. -/
theorem group_mm_live_lend (h : Reach progLend (init n) s) {j : Nat} (hj : j ≤ NG)
    (hm : s.g "gmm" j ≠ 0) :
    1 ≤ s.g "refs" (s.g "gmm" j) ∧ s.g "mlive" (s.g "gmm" j) = 1 ∧ s.g "mspace" (s.g "gmm" j) ≠ 0 ∧
    s.g "slive" (s.g "mspace" (s.g "gmm" j)) = 1 := by
  obtain ⟨s', hr, he⟩ := gate2_frame (test absAcquire absRelease) respects_lend h
  have w1 := fun i => refines_word (gate2Contract.rmap (test absAcquire absRelease)) he (w := "gmm") (by decide) i
  have w2 := fun i => refines_word (gate2Contract.rmap (test absAcquire absRelease)) he (w := "refs") (by decide) i
  have w3 := fun i => refines_word (gate2Contract.rmap (test absAcquire absRelease)) he (w := "mlive") (by decide) i
  have w4 := fun i => refines_word (gate2Contract.rmap (test absAcquire absRelease)) he (w := "mspace") (by decide) i
  have w5 := fun i => refines_word (gate2Contract.rmap (test absAcquire absRelease)) he (w := "slive") (by decide) i
  rw [w1] at hm
  have := group_mm_live hr hj hm
  simp only [w1, w2, w3, w4, w5]
  exact this

/-- info: 'Proc.Mm.lock_outlives_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_outlives_lend
/-- info: 'Proc.Mm.group_mm_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms group_mm_live_lend

end Proc.Mm
