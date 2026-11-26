-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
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
there. Here the same is said where the kernel's instructions are:
`name_lock_outlives_c`, a CPU at ANY instruction of the real
adaptive_acquire or adaptive_release inlined at one of the name
lock's five calls (a lookup's, an unlink's, a name's making,
tmpfs_hand_out's, tmpfs_held_busy's), the release's reads and writes
of the lock's waiters word and turnstile after its exchange among
them, is at the lock of a mount that is there. `in_use_live_c`,
`freed_clean_c` and `teardown_leaves_none_c` are the words'
theorems, the same way.

The pc map sends the program's own instructions to themselves,
shifted, and the bodies by concurrency/adaptive_spec.lean's maps;
`respects_ok` and `sim_ok` are the kernel's evaluation of the two
checks (the second in three pieces, for the memory it holds),
`phi_lock` of where the map sends the bodies' pcs.
-/

set_option warningAsError true

namespace Files.TmpfsHeld
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- The pc map: the program's own instructions shift by the bodies'
sizes, the bodies go by their maps (adaptive_spec.lean). -/
def phiTable : List Nat :=
  let acqAt : List Nat := [49, 69, 94, 133, 144, 176, 203]
  let relAt : List Nat := [63, 82, 107, 154, 166, 186, 219]
  let rec go (fuel p : Nat) : List Nat :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if p ≥ 279 then [279]
      else if acqAt.contains p then acquireMap.map (· + p) ++ go fuel (p + 8)
      else if relAt.contains p then releaseMap.map (· + p) ++ go fuel (p + 1)
      else p :: go fuel (p + 1)
  go (279 + 1) 0

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "vcnt" || w == "ocnt" || w == "nlive" ||
      w == "names" || w == "held" || w == "mst"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "um" ||
      x == "hd" || x == "hv" || x == "pv" || x == "ho" || x == "po" || x == "ins" || x == "x" || x == "n" ||
      x == "fl" || x == "ok" || x == "nm" || x == "ms" || x == "h" || x == "r" || x == "bz" || x == "c" ||
      x == "sn" || x == "got" || x == "lk" || x == "ov" || x == "oo" || x == "so" || x == "oh" ||
      x == "sh" || x == "pr" || x == "th" || x == "tl" || x == "tn" || x == "to" || x == "tv"
    φ := fun p => phiTable.getD p 279 }

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap prog = true := by decide +kernel
/-- `simOK`'s test of one instruction of the program with the real
lock. -/
def simAt (p : Nat) : Bool :=
  match progC[p]? with
  | some ins => stutterOK rmap p ins || matchOK rmap prog p ins
  | none => true

/-! The check is the kernel's evaluation, a third of the program at
a time: in one piece it holds 5.7 GB (HACKING.md, "Memory"). -/

set_option maxRecDepth 100000 in
theorem sim_a : ((List.range 236).all simAt) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_b : ((List.range' 236 235).all simAt) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_c : ((List.range' 471 235).all simAt) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem range_cut : List.range 706 = List.range 236 ++ (List.range' 236 235 ++ List.range' 471 235) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem progC_len : progC.length = 706 := by decide +kernel

theorem sim_ok : simOK rmap progC prog = true := by
  have e : simOK rmap progC prog = (List.range progC.length).all simAt := rfl
  rw [e, progC_len, range_cut, List.all_append, List.all_append, sim_a, sim_b, sim_c]
  rfl

/-- A pc of the program with the real lock that is an instruction of
an adaptive_acquire or adaptive_release inlined at a call of the
name lock (130 to 167, 173 to 204, 216 to 253, 259 to 290, 357 to 394, 397 to 428, 481 to 518, 521 to 552, 569 to 606, 615 to 646). -/
def inNameLockC (p : Nat) : Bool :=
  (decide (130 ≤ p) && decide (p ≤ 167)) ||
  (decide (173 ≤ p) && decide (p ≤ 204)) ||
  (decide (216 ≤ p) && decide (p ≤ 253)) ||
  (decide (259 ≤ p) && decide (p ≤ 290)) ||
  (decide (357 ≤ p) && decide (p ≤ 394)) ||
  (decide (397 ≤ p) && decide (p ≤ 428)) ||
  (decide (481 ≤ p) && decide (p ≤ 518)) ||
  (decide (521 ≤ p) && decide (p ≤ 552)) ||
  (decide (569 ≤ p) && decide (p ≤ 606)) ||
  (decide (615 ≤ p) && decide (p ≤ 646))

/-- `inNameLock`, to compute with. -/
def inNameLockB (p : Nat) : Bool :=
  (decide (69 ≤ p) && decide (p ≤ 76)) || p == 82 || p == 83 || (decide (94 ≤ p) && decide (p ≤ 101)) ||
  p == 107 || p == 108 || (decide (144 ≤ p) && decide (p ≤ 151)) || p == 154 || p == 155 ||
  (decide (176 ≤ p) && decide (p ≤ 183)) || p == 186 || p == 187 || (decide (203 ≤ p) && decide (p ≤ 210)) ||
  p == 219 || p == 220

theorem inNameLockB_iff {p : Nat} (h : inNameLockB p = true) : inNameLock p := by
  simp only [inNameLockB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold inNameLock
  omega

set_option maxRecDepth 100000 in
/-- The map sends each of them inside a call of the name lock in the
abstract program. -/
theorem phi_lock :
    (List.range 706).all (fun p => !inNameLockC p || inNameLockB (rmap.φ p)) = true := by
  decide +kernel

/-- **The name lock outlives its holders and waiters, at the real
bodies**: a CPU at any instruction of an adaptive_acquire or
adaptive_release inlined at a call of the name lock is at the lock
of a mount that is there. -/
theorem name_lock_outlives_c (h : Reach progC (init n) s) (c : Fin n) (hc : inNameLockC (s.cpu c).pc = true) :
    s.g "mst" 0 ≠ 0 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hpc := refines_pc rmap he c
  have hw := refines_word rmap he (w := "mst") (by decide) 0
  have hlt : (s.cpu c).pc < 706 := by
    simp only [inNameLockC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  have hin := List.all_eq_true.1 phi_lock (s.cpu c).pc (List.mem_range.2 hlt)
  simp only [hc, Bool.not_true, Bool.false_or] at hin
  rw [hpc] at hin
  have := (name_lock_outlives hr c (inNameLockB_iff hin)).1
  rw [hw]; exact this

/-- A vnode in use has its storage node, counted and allocated, in
the program with the real lock. -/
theorem in_use_live_c (h : Reach progC (init n) s) {x : Nat} (hx : 1 ≤ x) (hv : s.g "vcnt" x ≠ 0) :
    1 ≤ s.g "ocnt" x ∧ s.g "nlive" x = 1 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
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
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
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
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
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
