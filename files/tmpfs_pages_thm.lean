-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_pages_step3

/-!
# files/tmpfs_pages_thm.lean

What the invariant of files/tmpfs_pages.lean's program says of a run
(PLAN.md, w2b): of every state reached from the initial one, or from
any state the invariant holds of, on any number of CPUs, in any
interleaving; and of x86-TSO runs, the program having no plain store.

* `node_mutex`: two CPUs inside sections of one node's lock are one.
* `frame_once`: a frame's allocator word is the root words naming
  it, the slots naming it and the hands it is in, and is at most 1.
  So `slot_frame_once`, a frame a slot names is named by no other
  slot and no root word and is in no hand (no frame in two slots or
  two files); `root_frame_once` and `held_frame_once` likewise.
* `index_kinds`: a root word names a root; a root's slot names a
  leaf and a leaf's a page: the index is two levels, and a slot that
  is set is a slot of a root or of a leaf, so a page's frame and a
  free frame have no slot set.
* `charge_is`: the mount's count is the pages (the frames of kind 3)
  and the charges in flight; `charge_pages`, with no CPU in a
  charge's window it is the pages; `charge_le`, it is at most the
  limit, at every instant. `capacity` accounts for every unit of
  the changing limit, including a resize's balance.
* `find_in_index`: where tmpfs_page_find reads a leaf's slot the leaf
  is the frame in slot `hi` of the node's root: what it answers is
  the node's own page, or NULL.
* `detach_empty`: after tmpfs_index_detach, still under the lock,
  the node has no index: a truncation to nothing leaves no frame.
* `zero_past` (w2c): every byte of a file at or past its size reads
  zero, at every instant, by the ghost bound of each frame's set
  bytes; `cut_clean`: after a truncation's zeroing and cut, under
  the lock, no page wholly past the new size has a frame and the
  new size bounds every byte that may be set, so from the size's
  store on every byte at or past it reads zero until a write; and
  `freed_back`: once the cut's tree is freed the CPU holds no frame,
  so by `frame_once` every frame wholly past the size is back with
  the allocator.
* `free_clean`: at each free of a frame (tmpfs_tree_free's three)
  the frame is in the freeing CPU's hand and in no other, no root
  word and no slot names it, and no slot of it is set: each frame of
  a detached index is freed once, after everything under it.

Not proved here: that tmpfs_tree_free ends (it is two counted loops
of TMPFS_SLOTS passes; read); that with every index detached and
freed no frame is taken and nothing is charged, as a statement of a
run (files/tmpfs_pages_sim.py checks it on executions: it follows
from `frame_once` and `charge_is` in such a state); a bound on a
section.
-/

set_option warningAsError true

namespace Files.TmpfsPages
open Model

variable {n : Nat}

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-- From any state the invariant holds of. -/
theorem Inv_reach' {s0 s : Sys n} (h0 : Inv s0) (hr : Reach prog s0 s) : Inv s :=
  Reach.inv h0 (fun s i v h => Inv_step s i v h) hr

variable {s0 s : Sys n}

/-- Two CPUs inside sections of one node's lock are one CPU. -/
theorem node_mutex (h0 : Inv s0) (hr : Reach prog s0 s) (c c' : Fin n)
    (hc : heldP (s.cpu c).pc) (hc' : heldP (s.cpu c').pc) (hn : (s.cpu c).l "n" = (s.cpu c').l "n") :
    c = c' := by
  have h := Inv_reach' h0 hr
  have lc := (h.cpu c).lp (Or.inr hc)
  have lk := (h.cpu c').lp (Or.inr hc')
  exact mutex h c c' (Or.inl hc) (Or.inl hc') (by rw [lc, lk, hn])

/-- A frame's allocator word is its referrers, and is at most 1. -/
theorem frame_once (h0 : Inv s0) (hr : Reach prog s0 s) (f : Nat) (hf : 1 ≤ f) :
    s.g "fown" f = countBelow s.g "proot" f 3 + countBelow s.g "slot" f 2560 +
      cpuSum s.cpu (fun c => (heldF c).count f) ∧ s.g "fown" f ≤ 1 :=
  ⟨(Inv_reach' h0 hr).eq f hf, (Inv_reach' h0 hr).fb f⟩

/-- A frame a slot names is named by no other slot and no root word,
and is in no hand. -/
theorem slot_frame_once (h0 : Inv s0) (hr : Reach prog s0 s) (j f : Nat) (hf : f ≠ 0) (e : s.g "slot" j = f) :
    (∀ j', j' ≠ j → s.g "slot" j' ≠ f) ∧ (∀ m, m < 3 → s.g "proot" m ≠ f) ∧ ∀ c, f ∉ heldF (s.cpu c) :=
  (Inv_reach' h0 hr).slot_only hf e

/-- A frame a root word names is named by no other root word and no
slot, and is in no hand. -/
theorem root_frame_once (h0 : Inv s0) (hr : Reach prog s0 s) (m f : Nat) (hf : f ≠ 0) (hm : m < 3)
    (e : s.g "proot" m = f) :
    (∀ m', m' < 3 → m' ≠ m → s.g "proot" m' ≠ f) ∧ (∀ j, s.g "slot" j ≠ f) ∧ ∀ c, f ∉ heldF (s.cpu c) :=
  (Inv_reach' h0 hr).root_only hf hm e

/-- A frame in a CPU's hand is named by no root word and no slot, and
is in no other hand. -/
theorem held_frame_once (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (f : Nat) (hf : f ≠ 0)
    (hm : f ∈ heldF (s.cpu k)) :
    (∀ m, m < 3 → s.g "proot" m ≠ f) ∧ (∀ j, s.g "slot" j ≠ f) ∧ ∀ c, c ≠ k → f ∉ heldF (s.cpu c) :=
  (Inv_reach' h0 hr).held_only hf hm

/-- The kinds along an index: two levels. -/
theorem index_kinds (h0 : Inv s0) (hr : Reach prog s0 s) :
    (∀ m, s.g "proot" m ≠ 0 → s.g "fkind" (s.g "proot" m) = 1) ∧
    (∀ j, s.g "slot" j ≠ 0 →
      (s.g "fkind" (j / 512) = 1 ∧ s.g "fkind" (s.g "slot" j) = 2) ∨
      (s.g "fkind" (j / 512) = 2 ∧ s.g "fkind" (s.g "slot" j) = 3)) ∧
    (∀ f, s.g "fkind" f ≠ 0 → s.g "fown" f = 1) :=
  ⟨(Inv_reach' h0 hr).k1, (Inv_reach' h0 hr).k2, (Inv_reach' h0 hr).kz⟩

/-- The mount's count is the pages and the charges in flight. -/
theorem charge_is (h0 : Inv s0) (hr : Reach prog s0 s) :
    s.g "used" 0 = countBelow s.g "fkind" 3 5 + cpuSum s.cpu chg :=
  (Inv_reach' h0 hr).ch

/-- With no CPU in a charge's window the mount's count is the pages. -/
theorem charge_pages (h0 : Inv s0) (hr : Reach prog s0 s) (hq : ∀ c, ¬ chgP (s.cpu c)) :
    s.g "used" 0 = countBelow s.g "fkind" 3 5 := by
  have e := charge_is h0 hr
  have z : cpuSum s.cpu chg = 0 := cpuSum_eq_zero (fun c => by simp [chg, hq c])
  omega

/-- A reserved page, a pending refund and a resize's private
balance are accounted for even between locked instructions. -/
theorem capacity (h0 : Inv s0) (hr : Reach prog s0 s) :
    s.g "used" 0 + s.g "room" 0 + cpuSum s.cpu heldRoom = s.g "limit" 0 :=
  (Inv_reach' h0 hr).lm

/-- The mount's count is at most its limit. -/
theorem charge_le (h0 : Inv s0) (hr : Reach prog s0 s) : s.g "used" 0 ≤ s.g "limit" 0 := by
  have := capacity h0 hr
  omega

/-- The free counts in the trusted statfs reader, even for samples
from different instants. Only the safe branch performs subtraction. -/
theorem statfs_bounds (room blocks charged files : Nat) :
    min room blocks ≤ blocks ∧
    (if charged ≤ files then files - charged else 0) + min charged files = files := by
  split <;> omega

/-- Where `tmpfs_page_find` reads a leaf's slot, the leaf is the
frame in slot `hi` of the node's root. -/
theorem find_in_index (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 25) :
    s.g "proot" ((s.cpu k).l "n") = (s.cpu k).l "rt" ∧ (s.cpu k).l "rt" ≠ 0 ∧
    s.g "slot" (sl ((s.cpu k).l "rt") ((s.cpu k).l "hi")) = (s.cpu k).l "lf" ∧ (s.cpu k).l "lf" ≠ 0 ∧
    (s.cpu k).l "hi" < 512 ∧ (s.cpu k).l "lo" < 512 := by
  have hk := (Inv_reach' h0 hr).cpu k
  have a := hk.f2 (by omega)
  have b := hk.f4 hp
  have c := hk.hl (by omega)
  exact ⟨a.1, a.2, b.1, b.2, c.1, c.2⟩

/-- After `tmpfs_index_detach`, under the lock, the node has no
index. -/
theorem detach_empty (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 148) :
    s.g "proot" ((s.cpu k).l "n") = 0 :=
  ((Inv_reach' h0 hr).cpu k).dz (Or.inl hp)

/-- Every byte of a file at or past its size reads zero, at every
instant: each frame of a node's index has no byte set, or its bytes
from its ghost bound on are zero and its page's offset plus that
bound is at most the node's size (a hole reads zeros by tmpfs.c's
read). Until a write raises it, a truncation's size bounds it. -/
theorem zero_past (h0 : Inv s0) (hr : Reach prog s0 s) (m : Nat) : ZPat s.g m (s.g "psize" m) :=
  (Inv_reach' h0 hr).zp m

/-- After the cut, still under the lock and before the size is
stored: no page at or past `pg` (the first page wholly past the new
size `ns`) has a frame in the node's index, and the size about to be
stored bounds every byte that may be set. -/
theorem cut_clean (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 244) :
    (∀ a b, a < 512 → b < 512 → (s.cpu k).l "pg" ≤ a * 512 + b → pathF s.g ((s.cpu k).l "n") a b = 0) ∧
    ZPat s.g ((s.cpu k).l "n") ((s.cpu k).l "ns") := by
  have h := Inv_reach' h0 hr
  have hk := h.cpu k
  have hlo := hk.tlo (by omega)
  have hpg := hk.tpg (by omega)
  refine ⟨fun a b ha hb past => Classical.byContradiction (fun hne => ?_), ?_⟩
  · have hhi : (s.cpu k).l "hi" < 512 := by omega
    by_cases eq : a = (s.cpu k).l "hi"
    · subst eq
      by_cases hl : (s.cpu k).l "lo" = 0
      · have := hk.P2b (by omega) hhi _ (by simp [cutFrom, hl]) hhi
        unfold pathF at hne; rw [this] at hne; exact hne (h.slot0 _ (by unfold sl; omega))
      · exact hne (hk.P1 (by omega) hl hhi b (by omega) hb)
    · have := hk.P2b (by omega) hhi a (by unfold cutFrom; split <;> omega) ha
      unfold pathF at hne; rw [this] at hne; exact hne (h.slot0 _ (by unfold sl; omega))
  · exact zpat_cut h hlo hpg (hk.tns (by omega)) (fun hl hh => hk.P1 (by omega) hl hh)
      (fun hh => hk.P2b (by omega) hh) (hk.zz (by omega))

/-- Once the truncation's tree is freed the CPU holds no frame: with
`frame_once`, a frame cut out of the index is back with the frame
allocator unless another index or hand has it since. -/
theorem freed_back (_h0 : Inv s0) (_hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 280) :
    heldF (s.cpu k) = [] := by
  simp [heldF, hp]

/-- At each free the frame is in this CPU's hand alone, nothing
names it, and no slot of it is set. -/
theorem free_clean (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (x : String)
    (hp : ((s.cpu k).pc = 259 ∧ x = "f") ∨ ((s.cpu k).pc = 272 ∧ x = "lf") ∨ ((s.cpu k).pc = 278 ∧ x = "rt")) :
    (s.cpu k).l x ≠ 0 ∧ s.g "fown" ((s.cpu k).l x) = 1 ∧
    (∀ m, m < 3 → s.g "proot" m ≠ (s.cpu k).l x) ∧ (∀ j, s.g "slot" j ≠ (s.cpu k).l x) ∧
    (∀ c, c ≠ k → (s.cpu k).l x ∉ heldF (s.cpu c)) ∧
    ∀ i, i < 512 → s.g "slot" (sl ((s.cpu k).l x) i) = 0 := by
  have h := Inv_reach' h0 hr
  have hk := h.cpu k
  rcases hp with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · have hx := hk.t11 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have ho := h.held_only hx hm
    exact ⟨hx, h.held_fown hx hm, ho.1, ho.2.1, ho.2.2, h.blank_slots (Or.inl (hk.t12k (Or.inr hp)))⟩
  · have hx := hk.t6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have ho := h.held_only hx hm
    exact ⟨hx, h.held_fown hx hm, ho.1, ho.2.1, ho.2.2, hk.t10 (by omega)⟩
  · have hx := hk.t1 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    have ho := h.held_only hx hm
    exact ⟨hx, h.held_fown hx hm, ho.1, ho.2.1, ho.2.2, hk.t5 (by omega)⟩

/-! ## x86-TSO -/

set_option maxRecDepth 16000 in
/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem tmpfs_pages_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem Inv_tso {T : SysT n} (h : ReachT prog (initT n) T) : Inv T.toSC :=
  Inv_reach (tmpfs_pages_tso h).1

theorem frame_once_tso {T : SysT n} (h : ReachT prog (initT n) T) (f : Nat) (hf : 1 ≤ f) :
    T.g "fown" f = countBelow T.g "proot" f 3 + countBelow T.g "slot" f 2560 +
      cpuSum T.cpu (fun c => (heldF c).count f) ∧ T.g "fown" f ≤ 1 :=
  frame_once Inv_init (tmpfs_pages_tso h).1 f hf

theorem capacity_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    T.g "used" 0 + T.g "room" 0 + cpuSum T.cpu heldRoom = T.g "limit" 0 :=
  capacity Inv_init (tmpfs_pages_tso h).1

theorem charge_le_tso {T : SysT n} (h : ReachT prog (initT n) T) : T.g "used" 0 ≤ T.g "limit" 0 :=
  charge_le Inv_init (tmpfs_pages_tso h).1

theorem free_clean_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) (x : String)
    (hp : ((T.cpu k).pc = 259 ∧ x = "f") ∨ ((T.cpu k).pc = 272 ∧ x = "lf") ∨ ((T.cpu k).pc = 278 ∧ x = "rt")) :
    (T.cpu k).l x ≠ 0 ∧ T.g "fown" ((T.cpu k).l x) = 1 ∧
    (∀ m, m < 3 → T.g "proot" m ≠ (T.cpu k).l x) ∧ (∀ j, T.g "slot" j ≠ (T.cpu k).l x) ∧
    (∀ c, c ≠ k → (T.cpu k).l x ∉ heldF (T.cpu c)) ∧
    ∀ i, i < 512 → T.g "slot" (sl ((T.cpu k).l x) i) = 0 :=
  free_clean Inv_init (tmpfs_pages_tso h).1 k x hp

/-- Grow from zero to two, make page zero in frame three, then
shrink to the single live charge. All other choices are zero. -/
private def exampleInput : Nat → Nat
  | 24 | 44 | 63 | 116 | 130 | 132 => 1
  | 26 | 75 => 2
  | 100 => 3
  | _ => 0

private def exampleRun : Nat → SysT 1
  | 0 => initT 1
  | i + 1 => stepT prog (exampleRun i) 0 (exampleInput i)

private theorem exampleRun_reach (i : Nat) : ReachT prog (initT 1) (exampleRun i) := by
  induction i with
  | zero => exact .refl
  | succ i ih => exact .exec 0 (exampleInput i) ih

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem resize_reachable : ∃ T : SysT 1, ReachT prog (initT 1) T ∧
    T.g "limit" 0 = 1 ∧ T.g "used" 0 = 1 ∧ T.g "fkind" 3 = 3 := by
  refine ⟨exampleRun 160, exampleRun_reach _, ?_⟩
  decide +kernel

/-- info: 'Files.TmpfsPages.Inv_reach'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach'
/-- info: 'Files.TmpfsPages.free_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_clean
/-- info: 'Files.TmpfsPages.tmpfs_pages_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tmpfs_pages_tso

end Files.TmpfsPages
