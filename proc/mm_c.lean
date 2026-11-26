-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import concurrency.adaptive_call
import proc.mm_thm

/-!
# proc/mm_c.lean

proc/mm_thm.lean's lifetime theorem of the program with the adaptive
lock's real bodies inlined (`progC`, 323 instructions; PLAN.md, p7),
carried from the program over the lock's specification by
model/Refine.lean's `Reach_refines`.

`lock_outlives` (proc/mm_thm.lean) is of the abstract program: a CPU
at an instruction of the specification's acquire, at its release's
exchange or at the pc after it is at the lock of an allocated mm.
Here the same is said where the kernel's instructions are:
`lock_outlives_c`, a CPU at ANY instruction of the real
adaptive_acquire or adaptive_release inlined in a memory call or in
mm_fork, the release's reads and writes of the lock's waiters word
and turnstile after its exchange among them, is at the lock of an mm
that is allocated. So the real bodies run on live memory from an
acquire's first step to a release's last, which is the hypothesis
concurrency/adaptive_outlive.lean names, discharged for the mm at
the concrete program. `group_mm_live_c` is the words' theorem, the
same way.

The pc map is constructed from the test's statement (model/Call.lean):
the program's own instructions go to themselves, shifted, and the
bodies by the lock's maps. `sim_ok` is by the lock's contract
(`Contract.simOK_inline_of`: one pass over the abstract program, no
check of the 323 instructions); `phi_lock` is the kernel's evaluation
of where the map sends the bodies' pcs.
-/

set_option warningAsError true

namespace Proc.Mm
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0

variable {n : Nat} {s : Sys n}

/-- The map: the pc map is constructed from the test's statement
(model/Call.lean, `Contract.phiT`): the program's own instructions go
to themselves, moved by the bodies' sizes, the bodies by their maps
(concurrency/adaptive_call.lean). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "refs" || w == "mspace" || w == "mlive" ||
      w == "slive" || w == "gmm" || w == "gnt" || w == "gex" || w == "tbox"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "g" ||
      x == "bt" || x == "a" || x == "bx" || x == "cg" || x == "fl" || x == "mm" || x == "n" || x == "S" ||
      x == "sp" || x == "ns" || x == "ok" || x == "ov" || x == "sn" || x == "nt" || x == "pt"
    φ := lockContract.phiT (test absAcquire absRelease) }

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap prog = true := by decide +kernel
set_option maxRecDepth 100000 in
/-- The test's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test absAcquire absRelease)) prog = true := by
  decide +kernel
set_option maxRecDepth 100000 in
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test absAcquire absRelease) = test acquire release := by
  decide +kernel
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 323 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC prog = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h

/-- A pc of the program with the real lock that is an instruction of
an inlined adaptive_acquire (56 to 93 in a memory call, 201 to 238
in mm_fork) or adaptive_release (95 to 126, 251 to 282). -/
def inLockC (p : Nat) : Bool :=
  (decide (56 ≤ p) && decide (p ≤ 93)) || (decide (95 ≤ p) && decide (p ≤ 126)) ||
  (decide (201 ≤ p) && decide (p ≤ 238)) || (decide (251 ≤ p) && decide (p ≤ 282))

set_option maxRecDepth 100000 in
/-- The map sends each of them inside a call of the abstract
program's sites. -/
theorem phi_lock :
    (List.range 323).all (fun p => !inLockC p || mmSites.inCall (rmap.φ p)) = true := by
  rw [List.all_eq_true]
  intro p hp
  exact lockContract.phiT_all (test absAcquire absRelease) (fun p v => !inLockC p || mmSites.inCall v) 323
    (by decide +kernel) (List.mem_range.1 hp)

/-- **The lock outlives its holders and waiters, at the real
bodies**: a CPU at any instruction of an inlined adaptive_acquire or
adaptive_release is at the lock of an mm that is allocated. -/
theorem lock_outlives_c (h : Reach progC (init n) s) (c : Fin n) (hc : inLockC (s.cpu c).pc = true) :
    s.g "mlive" ((s.cpu c).l "l") = 1 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (lockContract.phiT_zero lockContract_ok (test absAcquire absRelease) (by decide)) h
  have hpc := refines_pc rmap he c
  have hl := refines_local rmap he c (x := "l") (by decide)
  have hw := refines_word rmap he (w := "mlive") (by decide) ((s.cpu c).l "l")
  have hlt : (s.cpu c).pc < 323 := by
    simp only [inLockC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  have hin := List.all_eq_true.1 phi_lock (s.cpu c).pc (List.mem_range.2 hlt)
  simp only [hc, Bool.not_true, Bool.false_or] at hin
  rw [hpc] at hin
  have := lock_outlives hr c hin
  rw [hw, hl]; exact this

/-- A group's mm has a count, is allocated, has a space, and the
space has its reference, in the program with the real lock. -/
theorem group_mm_live_c (h : Reach progC (init n) s) {j : Nat} (hj : j ≤ NG) (hm : s.g "gmm" j ≠ 0) :
    1 ≤ s.g "refs" (s.g "gmm" j) ∧ s.g "mlive" (s.g "gmm" j) = 1 ∧ s.g "mspace" (s.g "gmm" j) ≠ 0 ∧
    s.g "slive" (s.g "mspace" (s.g "gmm" j)) = 1 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (lockContract.phiT_zero lockContract_ok (test absAcquire absRelease) (by decide)) h
  have w1 := fun i => refines_word rmap he (w := "gmm") (by decide) i
  have w2 := fun i => refines_word rmap he (w := "refs") (by decide) i
  have w3 := fun i => refines_word rmap he (w := "mlive") (by decide) i
  have w4 := fun i => refines_word rmap he (w := "mspace") (by decide) i
  have w5 := fun i => refines_word rmap he (w := "slive") (by decide) i
  rw [w1] at hm
  have := group_mm_live hr hj hm
  simp only [w1, w2, w3, w4, w5]
  exact this

/-- info: 'Proc.Mm.lock_outlives_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_outlives_c
/-- info: 'Proc.Mm.group_mm_live_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms group_mm_live_c

end Proc.Mm
