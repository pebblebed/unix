-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fuse_node_step

/-!
# files/fuse_node_thm.lean

What files/fuse_node_inv.lean's invariant says of every run of
files/fuse_node.lean's program, on any number of CPUs, in any
interleaving, from the state of all zeros (`Reach prog (init n)`)
and from any state the invariant holds of (`Inv_reach'`); and of
every x86-TSO run.

* `node_mutex`: two CPUs inside sections of the table's lock are
  one.
* The table at every instant, inside the sections too (`table`,
  `Tab`): `nodeid_once`, a node id is in at most one slot;
  `vnode_once`, a vnode is in at most one slot; a slot with a node
  id has a vnode.
* `vnode_count`: a vnode's count is the references kept elsewhere,
  the slots naming it, and what the CPUs hold.
* `table_live`, `held_live`: no slot names a freed vnode, and no CPU
  holds one: a vnode a slot names, and a vnode a CPU holds (its
  hand, the vnode it made, `fnode_get`'s answer on its way, an
  eviction's on its way), has a count that is not zero. A vnode is
  released when its count reaches zero and not before
  (files/vnode.lean), so none is freed while the table or a walk
  holds it.
* `get_live`: `fnode_get`'s two vnode_gets are of a vnode whose
  count is not zero: the table's, read under the lock an eviction
  takes to take it out; the caller's own.
* `count_owed`: while no CPU owns the lock, every slot's count is
  what is owed for its node id: the LOOKUP answers `fnode_get` has
  taken for it since it came into the table. `evict_count`: the
  count an eviction hands its caller for the FORGET is that number,
  for a node id that is not 0, and nothing is owed for the node id
  after.
* `evict_idle`: the vnode an eviction takes out of the table is held
  by nothing else at its first write: no reference to it is kept
  elsewhere and no CPU holds one. So a node is forgotten only when
  nothing can use it.
* `insert_new`: the vnode `fnode_get` puts in is in no slot before.
-/

set_option warningAsError true

namespace Files.FuseNode
open Model

variable {n : Nat}

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-- From any state the invariant holds of. -/
theorem Inv_reach' {s0 s : Sys n} (h0 : Inv s0) (hr : Reach prog s0 s) : Inv s :=
  Reach.inv h0 (fun s i v h => Inv_step s i v h) hr

variable {s0 s : Sys n}

/-- Two CPUs inside sections of the table's lock are one CPU. -/
theorem node_mutex (h0 : Inv s0) (hr : Reach prog s0 s) (c c' : Fin n)
    (hc : heldP (s.cpu c).pc) (hc' : heldP (s.cpu c').pc) : c = c' :=
  mutex (Inv_reach' h0 hr) c c' (Or.inl hc) (Or.inl hc')

theorem table (h0 : Inv s0) (hr : Reach prog s0 s) : Tab s.g := (Inv_reach' h0 hr).tab

/-- A node id is in at most one slot. -/
theorem nodeid_once (h0 : Inv s0) (hr : Reach prog s0 s) (i j : Nat) (hi : i < 64) (hj : j < 64)
    (e : s.g "nid" i = s.g "nid" j) (hz : s.g "nid" i ≠ 0) : i = j := by
  apply Classical.byContradiction
  intro hne
  exact (table h0 hr).nuq i j hi hj hne hz e

/-- A vnode is in at most one slot. -/
theorem vnode_once (h0 : Inv s0) (hr : Reach prog s0 s) (i j : Nat) (hi : i < 64) (hj : j < 64)
    (e : s.g "nvn" i = s.g "nvn" j) (hz : s.g "nvn" i ≠ 0) : i = j :=
  (table h0 hr).vuq i j hi hj e hz

theorem vnode_count (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x = s.g "ext" x + countBelow s.g "nvn" x 64 + cpuSum s.cpu (fun c => (heldV c).count x) :=
  (Inv_reach' h0 hr).eq x hx

/-- A vnode a slot names is not freed. -/
theorem table_live (h0 : Inv s0) (hr : Reach prog s0 s) (i : Nat) (hi : i < 64) (hx : s.g "nvn" i ≠ 0) :
    1 ≤ s.g "vcnt" (s.g "nvn" i) :=
  (Inv_reach' h0 hr).tab_pos (Nat.pos_of_ne_zero hx) hi rfl

/-- A vnode a CPU holds is not freed. -/
theorem held_live (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (x : Nat) (hx : 1 ≤ x)
    (hh : x ∈ heldV (s.cpu k)) : 1 ≤ s.g "vcnt" x :=
  (Inv_reach' h0 hr).held_pos k hx (count_pos_of_mem hh)

/-- `fnode_get`'s vnode_gets are of a vnode whose count is not zero. -/
theorem get_live (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) :
    ((s.cpu k).pc = 85 → 1 ≤ s.g "vcnt" ((s.cpu k).l "r")) ∧
    ((s.cpu k).pc = 90 → 1 ≤ s.g "vcnt" ((s.cpu k).l "nv")) := by
  have h := Inv_reach' h0 hr
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hH := (h.cpu k).hitF (by omega) ((h.cpu k).hne (by omega))
    have hr := (h.cpu k).r85 hp
    have hz := ((h.cpu k).rnz (by omega)).1
    exact h.tab_pos (Nat.pos_of_ne_zero hz) hH.1 hr
  · have hz := (h.cpu k).nvnz (by omega)
    exact h.held_pos k (Nat.pos_of_ne_zero hz) (nv_count _)

/-- While no CPU owns the lock, every slot's count is what is owed
for its node id, and a slot with a vnode has a node id. -/
theorem count_owed (h0 : Inv s0) (hr : Reach prog s0 s) (hf : s.g "owner" 0 = 0) (i : Nat) (hi : i < 64) :
    (s.g "nid" i ≠ 0 → s.g "cnt" i = s.g "owed" (s.g "nid" i)) ∧ (s.g "nvn" i ≠ 0 → s.g "nid" i ≠ 0) :=
  (Inv_reach' h0 hr).cons hf i hi

/-- The count an eviction hands on is what was owed for the node id
it hands on, which is not 0. -/
theorem evict_count (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 128) :
    (s.cpu k).l "ec" = s.g "owed" ((s.cpu k).l "en") ∧ (s.cpu k).l "en" ≠ 0 :=
  ⟨((Inv_reach' h0 hr).cpu k).ce128 hp, (((Inv_reach' h0 hr).cpu k).enU (by omega)).1⟩

/-- The vnode an eviction takes out of the table is held by nothing
but the table: nothing keeps a reference to it elsewhere and no CPU
holds one. -/
theorem evict_idle (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 126) :
    s.g "ext" ((s.cpu k).l "x") = 0 ∧ ∀ c, (heldV (s.cpu c)).count ((s.cpu k).l "x") = 0 := by
  have h := Inv_reach' h0 hr
  have hv := (h.cpu k).idle (Or.inr (by omega))
  have hx := (h.cpu k).xi (by omega)
  have hz := (h.cpu k).xnz2 (by omega)
  have hi := (h.cpu k).ie (by omega)
  have e1 := h.eq _ (Nat.pos_of_ne_zero hz)
  have e2 := countBelow_pos s.g "nvn" _ 64 _ hi hx
  refine ⟨by omega, fun c => ?_⟩
  have e3 := cpuSum_ge s.cpu (fun c' => (heldV c').count ((s.cpu k).l "x")) c
  omega

/-- The vnode `fnode_get` puts in is in no slot before. -/
theorem insert_new (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 91) (j : Nat)
    (hj : j < 64) : s.g "nvn" j ≠ (s.cpu k).l "nv" :=
  (Inv_reach' h0 hr).fresh2_out k hp hj

/-! ## Under x86-TSO -/

theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem fuse_node_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem Inv_tso {T : SysT n} (h : ReachT prog (initT n) T) : Inv T.toSC :=
  Inv_reach (fuse_node_tso h).1

/-- info: 'Files.FuseNode.Inv_reach'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach'
/-- info: 'Files.FuseNode.evict_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evict_idle
/-- info: 'Files.FuseNode.evict_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evict_count
/-- info: 'Files.FuseNode.Inv_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_tso

end Files.FuseNode
