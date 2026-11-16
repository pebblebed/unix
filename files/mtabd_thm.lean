-- Copyright 2026 Pebblebed Management Company, LLC.
import files.mtabd_step

/-!
# files/mtabd_thm.lean

What files/mtabd_inv.lean's invariant says of every run of
files/mtabd.lean's program, on any number of CPUs, in any
interleaving, from the state of all zeros (`Reach prog (init n)`) and
from any state the invariant holds of (`Inv_reach'`: the table after
boot, with the root mount in it, is such a state); and of every
x86-TSO run.

* `mount_mutex`: two CPUs inside sections of the mount lock are one.
* The table at every instant, inside the sections too (`table`,
  `Tab`): `covered_once`, at most one record covers a vnode;
  `no_mount_on_root`, no record is mounted on a record's root;
  `covering_has_root`; `root_mnt`, a root's `mnt` is its record;
  `covered_flagged`. These are what files/mtab_boot.lean makes
  files/naming.lean's `Boot` of, for the table as it is at any
  instant.
* `vnode_count`: a vnode's count is the references kept elsewhere,
  the `root` words and the `covered` words naming it, and what the
  CPUs hold.
* `root_live`, `covered_live`: no record names a freed vnode: a word
  of a record names a vnode whose count is not zero, so an entry's
  root and its mount point are held while it is listed.
* `get_live`: the three vnode_gets in the emitted functions are of a
  vnode whose count is not zero: mount_down's and mount_up's of the
  vnode the record's word names, read under the lock that an unmount
  takes to take it out; mount_add's of the caller's own.
* `down_sees`, `up_sees`: what a crossing answers is the record's two
  words as they are at one instant, its release: the root if the
  record covers `w` then and NULL if it does not; the covered vnode
  if `dir` is its root then and NULL if it is not.
* `claimed_is_owned`, `no_leak`: a claimed record that is not
  published is the record of a CPU inside its mount or its unmount;
  with every CPU at the loop's top there is none, so a refused
  mount's record has been freed and an unmounted one too (the
  mutation report's gap "a refused mount never freed", of this
  program's mount_add; files/vnode.lean's mount_make, the boot's, is
  not this program).
-/

set_option warningAsError true

namespace Files.Mtabd
open Model

variable {n : Nat}

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-- From any state the invariant holds of. -/
theorem Inv_reach' {s0 s : Sys n} (h0 : Inv s0) (hr : Reach prog s0 s) : Inv s :=
  Reach.inv h0 (fun s i v h => Inv_step s i v h) hr

variable {s0 s : Sys n}

/-- Two CPUs inside sections of the mount lock are one CPU. -/
theorem mount_mutex (h0 : Inv s0) (hr : Reach prog s0 s) (c c' : Fin n)
    (hc : heldP (s.cpu c).pc) (hc' : heldP (s.cpu c').pc) : c = c' :=
  mutex (Inv_reach' h0 hr) c c' (Or.inl hc) (Or.inl hc')

/-- The table's structure, at every instant. -/
theorem table (h0 : Inv s0) (hr : Reach prog s0 s) : Tab s.g := (Inv_reach' h0 hr).tab

/-- At most one record covers a vnode. -/
theorem covered_once (h0 : Inv s0) (hr : Reach prog s0 s) (m1 m2 : Nat)
    (he : s.g "mcov" m1 = s.g "mcov" m2) (hm : s.g "mcov" m1 ≠ 0) : m1 = m2 :=
  (table h0 hr).uq m1 m2 he hm

/-- No record is mounted on a record's root. -/
theorem no_mount_on_root (h0 : Inv s0) (hr : Reach prog s0 s) (m m2 : Nat) (hm : s.g "mcov" m ≠ 0) :
    s.g "mroot" m2 ≠ s.g "mcov" m :=
  (table h0 hr).flat m m2 hm

/-- A record that covers has its root. -/
theorem covering_has_root (h0 : Inv s0) (hr : Reach prog s0 s) (m : Nat) (hm : s.g "mcov" m ≠ 0) :
    s.g "mroot" m ≠ 0 :=
  (table h0 hr).cr m hm

/-- A root's `mnt` is its record. -/
theorem root_mnt (h0 : Inv s0) (hr : Reach prog s0 s) (m : Nat) (hm : s.g "mroot" m ≠ 0) :
    s.g "vmnt" (s.g "mroot" m) = m :=
  (table h0 hr).rm m hm

/-- A covered vnode's flag is set. -/
theorem covered_flagged (h0 : Inv s0) (hr : Reach prog s0 s) (m : Nat) (hm : s.g "mcov" m ≠ 0) :
    s.g "vcovd" (s.g "mcov" m) ≠ 0 :=
  (table h0 hr).fl m hm

/-- A vnode's count is the references kept elsewhere, the records'
words naming it, and what the CPUs hold. -/
theorem vnode_count (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x = s.g "ext" x + countBelow s.g "mroot" x 3 + countBelow s.g "mcov" x 3 +
      cpuSum s.cpu (fun c => (heldV c).count x) :=
  (Inv_reach' h0 hr).eq x hx

/-- A record's root is not freed. -/
theorem root_live (h0 : Inv s0) (hr : Reach prog s0 s) (m : Nat) (hm : m < 3) (hx : s.g "mroot" m ≠ 0) :
    1 ≤ s.g "vcnt" (s.g "mroot" m) := by
  have e := vnode_count h0 hr (s.g "mroot" m) (by omega)
  have p := countBelow_pos s.g "mroot" (s.g "mroot" m) 3 m hm rfl
  omega

/-- The vnode a record covers is not freed. -/
theorem covered_live (h0 : Inv s0) (hr : Reach prog s0 s) (m : Nat) (hm : m < 3) (hx : s.g "mcov" m ≠ 0) :
    1 ≤ s.g "vcnt" (s.g "mcov" m) := by
  have e := vnode_count h0 hr (s.g "mcov" m) (by omega)
  have p := countBelow_pos s.g "mcov" (s.g "mcov" m) 3 m hm rfl
  omega

/-- The emitted functions' three `vnode_get`s are of a vnode whose
count is not zero. -/
theorem get_live (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) :
    ((s.cpu k).pc = 67 ∨ (s.cpu k).pc = 103 → 1 ≤ s.g "vcnt" ((s.cpu k).l "x")) ∧
    ((s.cpu k).pc = 161 → 1 ≤ s.g "vcnt" ((s.cpu k).l "at")) := by
  have h := Inv_reach' h0 hr
  have hk := h.cpu k
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hx := hk.xn hp
    rcases hp with hp | hp
    · have e := hk.dnx (by omega)
      have := root_live h0 hr ((s.cpu k).l "m") (hk.mb (by omega)) (by rw [e]; exact hx)
      rwa [e] at this
    · have e := hk.upx (by omega)
      have := covered_live h0 hr ((s.cpu k).l "m") (hk.mb (by omega)) (by rw [e]; exact hx)
      rwa [e] at this
  · have e := hk.atv (by omega)
    have nz := hk.atnz (by omega)
    refine h.held_pos k (by omega) (count_pos_of_mem ?_)
    rw [e]; simp [heldV, heldA]

/-- `mount_down(m, w)`, at its release: its answer is the record's
root if the record covers `w` at this instant, and NULL if it does
not. -/
theorem down_sees (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 70) :
    (s.g "mcov" ((s.cpu k).l "m") = (s.cpu k).l "w" ∧ s.g "mroot" ((s.cpu k).l "m") = (s.cpu k).l "x") ∨
    (s.g "mcov" ((s.cpu k).l "m") ≠ (s.cpu k).l "w" ∧ (s.cpu k).l "x" = 0) :=
  ((Inv_reach' h0 hr).cpu k).d3 hp

/-- `mount_up(m, dir)`, at its release: its answer is the vnode the
record covers if `dir` is the record's root at this instant, and NULL
if it is not. -/
theorem up_sees (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 106) :
    (s.g "mroot" ((s.cpu k).l "m") = (s.cpu k).l "dir" ∧ s.g "mcov" ((s.cpu k).l "m") = (s.cpu k).l "x") ∨
    (s.g "mroot" ((s.cpu k).l "m") ≠ (s.cpu k).l "dir" ∧ (s.cpu k).l "x" = 0) :=
  ((Inv_reach' h0 hr).cpu k).u3 hp

/-- A claimed record that is not published is the record of a CPU
inside its mount or its unmount, and of one only. -/
theorem claimed_is_owned (h0 : Inv s0) (hr : Reach prog s0 s) (m : Nat) (hm : s.g "mstate" m ≠ 0)
    (hx : s.g "mroot" m = 0) :
    ∃ c, own (s.cpu c) ∧ (s.cpu c).l "m" = m ∧ ∀ c', own (s.cpu c') → (s.cpu c').l "m" = m → c' = c := by
  have h := Inv_reach' h0 hr
  obtain ⟨c, hc, e⟩ := h.leak m hm hx
  exact ⟨c, hc, e, fun c' hc' e' => Classical.byContradiction fun hne => h.ox c' c hne hc' hc (by rw [e, e'])⟩

/-- With every CPU at the loop's top, every claimed record is
published: a refused mount's record has been freed, and an
unmounted record too. -/
theorem no_leak (h0 : Inv s0) (hr : Reach prog s0 s) (htop : ∀ c, (s.cpu c).pc = 3) (m : Nat)
    (hm : s.g "mstate" m ≠ 0) : s.g "mroot" m ≠ 0 := fun hx => by
  obtain ⟨c, hc, _⟩ := claimed_is_owned h0 hr m hm hx
  simp [own, htop c] at hc

/-! ## x86-TSO -/

/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem mtabd_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem Inv_tso {T : SysT n} (h : ReachT prog (initT n) T) : Inv T.toSC :=
  Inv_reach (mtabd_tso h).1

theorem mount_mutex_tso {T : SysT n} (h : ReachT prog (initT n) T) (c c' : Fin n)
    (hc : heldP (T.cpu c).pc) (hc' : heldP (T.cpu c').pc) : c = c' :=
  mount_mutex Inv_init (mtabd_tso h).1 c c' hc hc'

theorem table_tso {T : SysT n} (h : ReachT prog (initT n) T) : Tab T.g :=
  table Inv_init (mtabd_tso h).1

theorem get_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) :
    ((T.cpu k).pc = 67 ∨ (T.cpu k).pc = 103 → 1 ≤ T.g "vcnt" ((T.cpu k).l "x")) ∧
    ((T.cpu k).pc = 161 → 1 ≤ T.g "vcnt" ((T.cpu k).l "at")) :=
  get_live Inv_init (mtabd_tso h).1 k

theorem root_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (m : Nat) (hm : m < 3)
    (hx : T.g "mroot" m ≠ 0) : 1 ≤ T.g "vcnt" (T.g "mroot" m) :=
  root_live Inv_init (mtabd_tso h).1 m hm hx

theorem covered_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (m : Nat) (hm : m < 3)
    (hx : T.g "mcov" m ≠ 0) : 1 ≤ T.g "vcnt" (T.g "mcov" m) :=
  covered_live Inv_init (mtabd_tso h).1 m hm hx

/-- info: 'Files.Mtabd.Inv_reach'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach'
/-- info: 'Files.Mtabd.get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live
/-- info: 'Files.Mtabd.no_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_leak
/-- info: 'Files.Mtabd.mtabd_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mtabd_tso

end Files.Mtabd
