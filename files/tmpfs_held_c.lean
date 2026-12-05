-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import concurrency.adaptive_call
import files.tmpfs_held_thm

/-!
# files/tmpfs_held_c.lean

files/tmpfs_held_thm.lean's theorems of words and of the name lock's
lifetime, of the program with the adaptive lock's real bodies
inlined (`progC`, 706 instructions; PLAN.md, x-tmpfs-held-emit),
carried from the program over the lock's specification by
model/Refine.lean's `Reach_refines`, as proc/mm_c.lean carries the
mm's.

`name_lock_outlives` is of the abstract program: a CPU at an
instruction of the specification's acquire, at its release's
exchange or at the pc after it is at the lock of a mount that is
there. Here the same is said where the kernel's instructions were
until the lending switch (PEB-1099; files/tmpfs_held_lend.lean has
the kernel's lock):
`name_lock_outlives_c`, a CPU at ANY instruction of the real
adaptive_acquire or adaptive_release inlined at one of the name
lock's five calls (a lookup's, an unlink's, a name's making,
tmpfs_hand_out's, tmpfs_held_busy's), the release's reads and writes
of the lock's waiters word and turnstile after its exchange among
them, is at the lock of a mount that is there. `in_use_live_c`,
`freed_clean_c` and `teardown_leaves_none_c` are the words'
theorems, the same way.

The pc map is constructed from the test's statement (model/Call.lean):
the program's own instructions go to themselves, shifted, and the
bodies by the lock's maps. `sim_ok` is by the lock's contract
(`Contract.simOK_inline_of`: one pass over the abstract program, no
check of the 706 instructions); `phi_lock` is the kernel's evaluation
of where the map sends the bodies' pcs.
-/

set_option warningAsError true

namespace Files.TmpfsHeld
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0

variable {n : Nat} {s : Sys n}

/-- The map: the pc map is constructed from the program's statement
(model/Call.lean, `Contract.phiT`): the program's own instructions go
to themselves, moved by the bodies' sizes, the bodies by their maps
(concurrency/adaptive_call.lean). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "vcnt" || w == "ocnt" || w == "nlive" ||
      w == "names" || w == "held" || w == "mst"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "um" ||
      x == "hd" || x == "hv" || x == "pv" || x == "ho" || x == "po" || x == "ins" || x == "x" || x == "n" ||
      x == "fl" || x == "ok" || x == "nm" || x == "ms" || x == "h" || x == "r" || x == "bz" || x == "c" ||
      x == "sn" || x == "got" || x == "lk" || x == "ov" || x == "oo" || x == "so" || x == "oh" ||
      x == "sh" || x == "pr" || x == "th" || x == "tl" || x == "tn" || x == "to" || x == "tv"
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
`Contract.simOK_inline_of`), with no check of the 706 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC prog = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h

/-- A pc of the program with the real lock that is inside a call of
the name lock, said through the map: its image is inside a call of
the name lock in the abstract program (`inNameLock`,
files/tmpfs_held_thm.lean: an instruction of one of the five
`absAcquire`s, a release's exchange, or the pc after it). Every
instruction of an adaptive_acquire or adaptive_release inlined at a
call of the name lock is such a pc, whatever the bodies' lengths
(concurrency/adaptive_present.lean, `acquireMap_in`,
`releaseMap_tail`); so is the test's own instruction after such a
release, which has the image of that release's last ones. -/
def inNameLockC (p : Nat) : Prop := inNameLock (rmap.φ p)

/-- **The name lock outlives its holders and waiters, at the real
bodies**: a CPU inside a call of the name lock (`inNameLockC`: at
any instruction of an adaptive_acquire or adaptive_release inlined
at one) is at the lock of a mount that is there. -/
theorem name_lock_outlives_c (h : Reach progC (init n) s) (c : Fin n) (hc : inNameLockC (s.cpu c).pc) :
    s.g "mst" 0 ≠ 0 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (lockContract.phiT_zero lockContract_ok (test absAcquire absRelease) (by decide)) h
  have hpc := refines_pc rmap he c
  have hw := refines_word rmap he (w := "mst") (by decide) 0
  have hin : inNameLock (s'.cpu c).pc := by rw [← hpc]; exact hc
  have := (name_lock_outlives hr c hin).1
  rw [hw]; exact this

/-- A vnode in use has its storage node, counted and allocated, in
the program with the real lock. -/
theorem in_use_live_c (h : Reach progC (init n) s) {x : Nat} (hx : 1 ≤ x) (hv : s.g "vcnt" x ≠ 0) :
    1 ≤ s.g "ocnt" x ∧ s.g "nlive" x = 1 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (lockContract.phiT_zero lockContract_ok (test absAcquire absRelease) (by decide)) h
  have w1 := refines_word rmap he (w := "vcnt") (by decide) x
  have w2 := refines_word rmap he (w := "ocnt") (by decide) x
  have w3 := refines_word rmap he (w := "nlive") (by decide) x
  rw [w1] at hv
  have := in_use_live hr hx hv
  rw [w2, w3]; exact ⟨this.1, this.2.1⟩

/-- A storage node that is not allocated has no count of either kind
and no name, in the program with the real lock. -/
theorem freed_clean_c (h : Reach progC (init n) s) {x : Nat} (hx : 1 ≤ x) (hf : s.g "nlive" x = 0) :
    s.g "ocnt" x = 0 ∧ s.g "vcnt" x = 0 ∧ s.g "names" x = 0 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (lockContract.phiT_zero lockContract_ok (test absAcquire absRelease) (by decide)) h
  have w1 := refines_word rmap he (w := "vcnt") (by decide) x
  have w2 := refines_word rmap he (w := "ocnt") (by decide) x
  have w3 := refines_word rmap he (w := "nlive") (by decide) x
  have w4 := refines_word rmap he (w := "names") (by decide) x
  rw [w3] at hf
  have := freed_clean hr hx hf
  rw [w1, w2, w4]; exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- After the teardown nothing is counted and no node is allocated,
in the program with the real lock. -/
theorem teardown_leaves_none_c (h : Reach progC (init n) s) (hm : s.g "mst" 0 = 0) :
    s.g "held" 0 = 0 ∧ ∀ x, 1 ≤ x → x ≤ NV → s.g "nlive" x = 0 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (lockContract.phiT_zero lockContract_ok (test absAcquire absRelease) (by decide)) h
  have w1 := refines_word rmap he (w := "mst") (by decide) 0
  have w2 := refines_word rmap he (w := "held") (by decide) 0
  have w3 := fun i => refines_word rmap he (w := "nlive") (by decide) i
  rw [w1] at hm
  have := teardown_leaves_none hr hm
  rw [w2]; exact ⟨this.1, fun x h1 h2 => by rw [w3]; exact this.2 x h1 h2⟩

/-- info: 'Files.TmpfsHeld.name_lock_outlives_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms name_lock_outlives_c
/-- info: 'Files.TmpfsHeld.in_use_live_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms in_use_live_c
/-- info: 'Files.TmpfsHeld.teardown_leaves_none_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_leaves_none_c

end Files.TmpfsHeld
