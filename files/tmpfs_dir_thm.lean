-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_step

/-!
# files/tmpfs_dir_thm.lean

What the invariant of files/tmpfs_dir.lean's program says of a run
(PLAN.md, w2b): of every state reached from the initial one, or from
any state the invariant holds of, on any number of CPUs, in any
interleaving; and of x86-TSO runs, the program having no plain store.

* `name_mutex`: two CPUs inside sections of the name lock are one.
* `dir_list`: at every instant, inside the sections too, the
  directory is a list from its head through `next` to NULL, no record
  twice, every listed record naming a node and not free, no two of
  one name (`LOK`).
* `vnode_count`: a vnode's count is the references kept elsewhere,
  the records' `node` words naming it, and what the CPUs hold. So a
  name is a reference: `named_live`, a vnode a record names is not
  released.
* `get_live`: the three vnode_gets of the emitted functions are of a
  vnode whose count is not zero: a lookup's and an insert's of the
  node a listed record names, read in the section in which the
  record was found; an insert's for the name, of the caller's own.
* `lookup_sees`, `insert_sees`, `remove_sees`: what each answers is
  the directory as it is at one instant, its release: a lookup's
  answer is the node of the listed record of that name, or NULL with
  no listed record of that name; after an insert the name is listed,
  naming the caller's node in the caller's record (answer NULL) or
  the node answered, in a record that was there; after a remove no
  listed record has the name.
* `next_listed`: the record tmpfs_dir_next reports is listed.
* `link_count`: a node's link count is the records naming it and the
  two windows inside a section; `link_names`, with no CPU in a window
  it is the records naming the node.
* `record_once`: a record in a CPU's hand is in no other's, is not
  listed and is not free.
* `freed_unnamed`: at count zero nothing is kept elsewhere, no record
  names the vnode and no CPU holds it: vnode_put's release, which
  frees a node's frames (files/tmpfs.c), runs only when the last name
  and the last reference are gone. This is the name's half of
  tmpfs_freed (doc/tmpfs-survey.md, section 3).

Not proved here: the order of the cookies and that tmpfs_dir_next
answers the greatest below `pos` (files/tmpfs_dir_sim.py checks both
on executions); a bound on a section.
-/

set_option warningAsError true

namespace Files.TmpfsDir
open Model

variable {n : Nat}

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-- From any state the invariant holds of. -/
theorem Inv_reach' {s0 s : Sys n} (h0 : Inv s0) (hr : Reach prog s0 s) : Inv s :=
  Reach.inv h0 (fun s i v h => Inv_step s i v h) hr

variable {s0 s : Sys n}

/-- Two CPUs inside sections of the name lock are one CPU. -/
theorem name_mutex (h0 : Inv s0) (hr : Reach prog s0 s) (c c' : Fin n)
    (hc : heldP (s.cpu c).pc) (hc' : heldP (s.cpu c').pc) : c = c' :=
  mutex (Inv_reach' h0 hr) c c' (Or.inl hc) (Or.inl hc')

/-- The directory is a list, at every instant. -/
theorem dir_list (h0 : Inv s0) (hr : Reach prog s0 s) : ∃ L, LOK s.g L := by
  obtain ⟨L, hL, _⟩ := (Inv_reach' h0 hr).lst
  exact ⟨L, hL⟩

/-- A vnode's count is the references kept elsewhere, the records
naming it, and what the CPUs hold. -/
theorem vnode_count (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x = s.g "ext" x + countBelow s.g "enode" x 4 + cpuSum s.cpu (fun c => (heldV c).count x) :=
  (Inv_reach' h0 hr).eq x hx

/-- A vnode a record names is not released. -/
theorem named_live (h0 : Inv s0) (hr : Reach prog s0 s) (a : Nat) (ha : a < 4) (hx : s.g "enode" a ≠ 0) :
    1 ≤ s.g "vcnt" (s.g "enode" a) :=
  (Inv_reach' h0 hr).named_pos (by omega) ha rfl

/-- The emitted functions' three `vnode_get`s are of a vnode whose
count is not zero. -/
theorem get_live (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) :
    ((s.cpu k).pc = 72 → 1 ≤ s.g "vcnt" ((s.cpu k).l "x")) ∧
    ((s.cpu k).pc = 108 → 1 ≤ s.g "vcnt" ((s.cpu k).l "x2")) ∧
    ((s.cpu k).pc = 117 → 1 ≤ s.g "vcnt" ((s.cpu k).l "x")) := by
  have h := Inv_reach' h0 hr
  obtain ⟨L, hL, hC⟩ := h.lst
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨hm, _, he, hz⟩ := (hC k).lkF (Or.inl hp)
    have hb := hL.rng _ hm
    exact h.named_pos (by omega) (by omega) he
  · obtain ⟨hm, _, he, hz⟩ := (hC k).inF (Or.inl hp)
    have hb := hL.rng _ hm
    exact h.named_pos (by omega) (by omega) he
  · have e := (h.cpu k).xv (by omega)
    have nz := (h.cpu k).hvnz (by omega)
    refine h.held_pos k (by omega) (count_pos_of_mem ?_)
    rw [e]; simp [heldV]

/-- `tmpfs_dir_lookup`, at its release: its answer is the node of the
listed record of the name, or NULL and no listed record has the
name. -/
theorem lookup_sees (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 76) :
    ∃ L, LOK s.g L ∧
      (Found s.g L ((s.cpu k).l "cur") ((s.cpu k).l "nm") ((s.cpu k).l "x") ∨
       ((s.cpu k).l "x" = 0 ∧ Free s.g L ((s.cpu k).l "nm"))) := by
  obtain ⟨L, hL, hC⟩ := (Inv_reach' h0 hr).lst
  exact ⟨L, hL, (hC k).lkR hp⟩

/-- `tmpfs_dir_insert`, at its release: with the answer NULL the
caller's record is listed under the name, naming the caller's node;
with another, a listed record has the name and names the node
answered. -/
theorem insert_sees (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 125) :
    ∃ L, LOK s.g L ∧
      ((s.cpu k).l "x2" = 0 → (s.cpu k).l "e" ∈ L ∧ s.g "ename" ((s.cpu k).l "e") = (s.cpu k).l "nm" ∧
        s.g "enode" ((s.cpu k).l "e") = (s.cpu k).l "x") ∧
      ((s.cpu k).l "x2" ≠ 0 → Found s.g L ((s.cpu k).l "cur") ((s.cpu k).l "nm") ((s.cpu k).l "x2")) := by
  obtain ⟨L, hL, hC⟩ := (Inv_reach' h0 hr).lst
  exact ⟨L, hL, (hC k).inD (Or.inr hp), (hC k).inB hp⟩

/-- `tmpfs_dir_remove`, at its release: no listed record has the
name. -/
theorem remove_sees (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 175) :
    ∃ L, LOK s.g L ∧ Free s.g L ((s.cpu k).l "nm") := by
  obtain ⟨L, hL, hC⟩ := (Inv_reach' h0 hr).lst
  exact ⟨L, hL, (hC k).rmG (Or.inr (Or.inr (Or.inl hp)))⟩

/-- The record `tmpfs_dir_next` reports is listed. -/
theorem next_listed (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 214) :
    ∃ L, LOK s.g L ∧ (s.cpu k).l "best" ∈ L := by
  obtain ⟨L, hL, hC⟩ := (Inv_reach' h0 hr).lst
  exact ⟨L, hL, (hC k).nxU hp⟩

/-- A node's link count is the records naming it, and the windows. -/
theorem link_count (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x) :
    s.g "nlink" x = countBelow s.g "enode" x 4 + cpuSum s.cpu (fun c => (heldN c).count x) :=
  (Inv_reach' h0 hr).nl x hx

/-- With no CPU between a link's count and its record's word, a
node's link count is the records naming it. -/
theorem link_names (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x)
    (hq : ∀ c, (s.cpu c).pc ≠ 120 ∧ (s.cpu c).pc ≠ 169 ∧ (s.cpu c).pc ≠ 170) :
    s.g "nlink" x = countBelow s.g "enode" x 4 := by
  have e := link_count h0 hr x hx
  have z : cpuSum s.cpu (fun c => (heldN c).count x) = 0 :=
    cpuSum_eq_zero (fun c => by
      obtain ⟨a, b, d⟩ := hq c
      simp [heldN, a, b, d])
  omega

/-- A record in a CPU's hand is in no other's, is not listed and is
not free. -/
theorem record_once (h0 : Inv s0) (hr : Reach prog s0 s) (c : Fin n) (hc : has (s.cpu c) ≠ 0) :
    s.g "estate" (has (s.cpu c)) ≠ 0 ∧ (∀ c', c' ≠ c → has (s.cpu c') ≠ has (s.cpu c)) ∧
      ∃ L, LOK s.g L ∧ has (s.cpu c) ∉ L := by
  have h := Inv_reach' h0 hr
  obtain ⟨L, hL, hC⟩ := h.lst
  exact ⟨((h.cpu c).hasS hc).1, fun c' hne e => h.ox c c' (Ne.symm hne) hc e.symm, L, hL, (hC c).hasL hc⟩

/-- At count zero nothing names the vnode: no reference is kept
elsewhere, no record names it and no CPU holds it. -/
theorem freed_unnamed (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x) (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ a, a < 4 → s.g "enode" a ≠ x) ∧ ∀ c, x ∉ heldV (s.cpu c) := by
  have e := vnode_count h0 hr x hx
  refine ⟨by omega, fun a ha he => ?_, fun c hm => ?_⟩
  · have := countBelow_pos s.g "enode" x 4 a ha he
    omega
  · have e2 := cpuSum_ge s.cpu (fun c => (heldV c).count x) c
    have e3 := count_pos_of_mem hm
    omega

/-! ## x86-TSO -/

/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem tmpfs_dir_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem Inv_tso {T : SysT n} (h : ReachT prog (initT n) T) : Inv T.toSC :=
  Inv_reach (tmpfs_dir_tso h).1

theorem name_mutex_tso {T : SysT n} (h : ReachT prog (initT n) T) (c c' : Fin n)
    (hc : heldP (T.cpu c).pc) (hc' : heldP (T.cpu c').pc) : c = c' :=
  name_mutex Inv_init (tmpfs_dir_tso h).1 c c' hc hc'

theorem get_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) :
    ((T.cpu k).pc = 72 → 1 ≤ T.g "vcnt" ((T.cpu k).l "x")) ∧
    ((T.cpu k).pc = 108 → 1 ≤ T.g "vcnt" ((T.cpu k).l "x2")) ∧
    ((T.cpu k).pc = 117 → 1 ≤ T.g "vcnt" ((T.cpu k).l "x")) :=
  get_live Inv_init (tmpfs_dir_tso h).1 k

theorem named_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (a : Nat) (ha : a < 4)
    (hx : T.g "enode" a ≠ 0) : 1 ≤ T.g "vcnt" (T.g "enode" a) :=
  named_live Inv_init (tmpfs_dir_tso h).1 a ha hx

theorem freed_unnamed_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : 1 ≤ x)
    (hz : T.g "vcnt" x = 0) :
    T.g "ext" x = 0 ∧ (∀ a, a < 4 → T.g "enode" a ≠ x) ∧ ∀ c, x ∉ heldV (T.cpu c) :=
  freed_unnamed Inv_init (tmpfs_dir_tso h).1 x hx hz

theorem lookup_sees_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 76) :
    ∃ L, LOK T.g L ∧
      (Found T.g L ((T.cpu k).l "cur") ((T.cpu k).l "nm") ((T.cpu k).l "x") ∨
       ((T.cpu k).l "x" = 0 ∧ Free T.g L ((T.cpu k).l "nm"))) :=
  lookup_sees Inv_init (tmpfs_dir_tso h).1 k hp

/-- info: 'Files.TmpfsDir.Inv_reach'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach'
/-- info: 'Files.TmpfsDir.get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live
/-- info: 'Files.TmpfsDir.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.TmpfsDir.tmpfs_dir_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tmpfs_dir_tso

end Files.TmpfsDir
