-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fuse_node
import model.Cut
import model.Count
import model.TSO

/-!
# files/fuse_node_inv.lean

The invariant of files/fuse_node.lean's program, the lemmas a step
uses and the closers of files/fuse_node_step.lean's cases.

`Inv` is, of every state:

* `cpu`: each CPU's facts by pc (`CpuOK`): the lock's (who owns it);
  what a holder has read of the table, which stays so until its
  release, since only a holder writes a slot's word; of a vnode the
  CPU made and nobody else knows (`fresh1`), that its count is the
  one reference the CPU has; of a vnode an eviction found with only
  the table's reference, that its count is still one.
* `tab`: the table's structure (`Tab`), at every instant, inside the
  sections too: no node id in two slots, no vnode in two slots, a
  slot with a node id has a vnode.
* `eq`: the count's equation: a vnode's count is the references kept
  elsewhere, the slots naming it, and what the CPUs hold (`heldV`).
* `cons`: while no CPU owns the lock, every slot's count is the
  LOOKUP answers owed for its node id (`owed`), and a slot with a
  vnode has a node id (`SlotC`). A holder carries the same of every
  slot but the one it is writing (`exc`).

The clauses are those of files/mtabd_inv.lean where the programs
are alike (the lock, the count, the hand).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.FuseNode
open Model

variable {n : Nat}

/-! ## Roles by pc -/

/-- The test of an acquire's exchange. -/
abbrev testP (p : Nat) : Prop := p = 65 ∨ p = 112
/-- Inside a section of the table's lock, past the exchange's test. -/
abbrev heldP (p : Nat) : Prop := p = 66 ∨ (69 ≤ p ∧ p ≤ 98) ∨ p = 113 ∨ (116 ≤ p ∧ p ≤ 136)
abbrev meP (p : Nat) : Prop := (62 ≤ p ∧ p ≤ 68) ∨ (109 ≤ p ∧ p ≤ 115)
abbrev selfP (p : Nat) : Prop := (63 ≤ p ∧ p ≤ 68) ∨ (110 ≤ p ∧ p ≤ 115)
abbrev lpP (p : Nat) : Prop := (61 ≤ p ∧ p ≤ 68) ∨ (108 ≤ p ∧ p ≤ 115)

/-- This CPU's thread owns the table's lock. -/
def holding (c : Cpu) : Prop := heldP c.pc ∨ (testP c.pc ∧ c.l "old" = 0)

/-- The vnode references a CPU holds, by pc: its hand and the vnode
it made; one on its way into either or out; `fnode_get`'s for its
caller, and its second to `nv` until that is the table's;
`fnode_evict`'s, once the table's. A value 0 names no vnode. -/
def heldV (c : Cpu) : List Nat :=
  [c.l "hv", c.l "nv"] ++
  (if (c.pc = 9 ∧ c.l "ok" = 0) ∨ c.pc = 10 then [c.l "x"] else []) ++
  (if c.pc = 19 then [c.l "x"] else []) ++
  (if (c.pc = 28 ∧ c.l "ok" = c.l "e") ∨ c.pc = 29 then [c.l "x"] else []) ++
  (if c.pc = 39 ∨ c.pc = 43 ∨ c.pc = 44 ∨ c.pc = 45 ∨ c.pc = 46 ∨ c.pc = 48 ∨ c.pc = 49 ∨
      ((c.pc = 47 ∨ c.pc = 50) ∧ c.l "sn" ≠ c.l "ov") then [c.l "x"] else []) ++
  (if (86 ≤ c.pc ∧ c.pc ≤ 88) ∨ ((c.pc = 98 ∨ c.pc = 99) ∧ c.l "r" ≠ c.l "nv") ∨ c.pc = 101 ∨ c.pc = 103
    then [c.l "r"] else []) ++
  (if c.pc = 91 then [c.l "nv"] else []) ++
  (if c.pc = 130 then [c.l "x"] else []) ++
  (if 118 ≤ c.pc ∧ c.pc ≤ 139 then [c.l "r"] else [])

/-- `nv` is a vnode this CPU made and nobody else knows: from its
making to `fnode_get`'s second reference to it. -/
def fresh1 (c : Cpu) : Prop :=
  c.l "nv" ≠ 0 ∧ ¬ (91 ≤ c.pc ∧ c.pc ≤ 96) ∧ ¬ ((c.pc = 98 ∨ c.pc = 99 ∨ c.pc = 100) ∧ c.l "r" = c.l "nv")

/-- An eviction has found `x` with the table's reference only. -/
def idleP (c : Cpu) : Prop := (c.pc = 125 ∧ c.l "rc" = 1) ∨ (126 ≤ c.pc ∧ c.pc ≤ 129)

/-- The CPU has made `x` and not yet named it `nv`. -/
def madeP (c : Cpu) : Prop := (c.pc = 9 ∧ c.l "ok" = 0) ∨ c.pc = 10

/-- The slot a holder is writing: the one `SlotC` is not claimed of. -/
def exc (c : Cpu) : Nat :=
  if c.pc = 87 then c.l "hit" else if 92 ≤ c.pc ∧ c.pc ≤ 94 then c.l "fr"
  else if 127 ≤ c.pc ∧ c.pc ≤ 129 then c.l "i" else NT

/-- A slot at rest: its count is what is owed for its node id, and
a vnode in it has a node id. -/
def SlotC (g : Store) (j : Nat) : Prop :=
  (g "nid" j ≠ 0 → g "cnt" j = g "owed" (g "nid" j)) ∧ (g "nvn" j ≠ 0 → g "nid" j ≠ 0)

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur    : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me     : meP c.pc → c.l "me" = c.id
  self   : selfP c.pc → c.l "self" = c.id + 1
  lp     : lpP c.pc ∨ heldP c.pc → c.l "l" = 0
  holdsH : heldP c.pc → g "owner" (c.l "l") = c.id + 1
  holdsT : testP c.pc → c.l "old" = 0 → g "owner" (c.l "l") = c.id + 1
  nv0    : 6 ≤ c.pc ∧ c.pc ≤ 10 → c.l "nv" = 0
  x8     : c.pc = 8 → c.l "x" ≠ 0
  xa     : madeP c → c.l "x" ≠ 0 ∧ g "vcnt" (c.l "x") = 1
  x18    : c.pc = 18 → c.l "x" = c.l "hv"
  hv0    : 24 ≤ c.pc ∧ c.pc ≤ 29 → c.l "hv" = 0
  e2     : c.pc = 27 → c.l "e" ≠ 0
  x0     : c.pc = 36 ∨ c.pc = 40 → c.l "x" = 0
  x38    : c.pc = 38 → c.l "x" = c.l "nv"
  x42    : c.pc = 42 → c.l "x" = c.l "hv"
  xnz    : 45 ≤ c.pc ∧ c.pc ≤ 50 → c.l "x" ≠ 0
  f1     : fresh1 c → g "vcnt" (c.l "nv") = 1
  f2     : c.pc = 91 → g "vcnt" (c.l "nv") = 2
  nvnz   : 58 ≤ c.pc ∧ c.pc ≤ 100 → c.l "nv" ≠ 0
  hv0g   : (58 ≤ c.pc ∧ c.pc ≤ 101) ∨ c.pc = 103 → c.l "hv" = 0
  ndz    : 60 ≤ c.pc ∧ c.pc ≤ 98 → c.l "nodeid" ≠ 0
  i0     : c.pc = 70 ∨ c.pc = 71 → c.l "i" = 0
  ib     : 73 ≤ c.pc ∧ c.pc ≤ 81 → c.l "i" < NT
  ib2    : c.pc = 72 ∨ c.pc = 82 → c.l "i" ≤ NT
  kq     : c.pc = 74 ∨ c.pc = 75 → c.l "k" = g "nid" (c.l "i")
  k75    : c.pc = 75 → c.l "k" = c.l "nodeid"
  q78    : c.pc = 78 ∨ c.pc = 79 → c.l "q" = g "nvn" (c.l "i")
  q79    : c.pc = 79 → c.l "q" = 0
  hitF   : 71 ≤ c.pc ∧ c.pc ≤ 88 → c.l "hit" ≠ NT → c.l "hit" < NT ∧ g "nid" (c.l "hit") = c.l "nodeid"
  nohitA : (71 ≤ c.pc ∧ c.pc ≤ 74) ∨ c.pc = 82 → c.l "hit" = NT →
             ∀ j, j < c.l "i" → g "nid" j ≠ c.l "nodeid"
  nohitB : 77 ≤ c.pc ∧ c.pc ≤ 81 → c.l "hit" = NT → ∀ j, j < c.l "i" + 1 → g "nid" j ≠ c.l "nodeid"
  miss   : c.pc = 83 ∨ (89 ≤ c.pc ∧ c.pc ≤ 94) → c.l "hit" = NT → ∀ j, j < NT → g "nid" j ≠ c.l "nodeid"
  h76    : c.pc = 76 → c.l "hit" ≠ NT
  hmiss  : 89 ≤ c.pc ∧ c.pc ≤ 97 → c.l "hit" = NT
  hne    : 84 ≤ c.pc ∧ c.pc ≤ 88 → c.l "hit" ≠ NT
  frF    : 72 ≤ c.pc ∧ c.pc ≤ 91 → c.l "fr" ≠ NT → c.l "fr" < NT ∧ g "nvn" (c.l "fr") = 0
  frb    : 90 ≤ c.pc ∧ c.pc ≤ 94 → c.l "fr" < NT
  nid0   : 92 ≤ c.pc ∧ c.pc ≤ 94 → g "nid" (c.l "fr") = 0 ∧ g "nvn" (c.l "fr") = c.l "nv"
  c93    : c.pc = 93 ∨ c.pc = 94 → g "cnt" (c.l "fr") = 1
  c94    : c.pc = 94 → g "owed" (c.l "nodeid") = 1
  r85    : c.pc = 85 → g "nvn" (c.l "hit") = c.l "r"
  rnz    : 85 ≤ c.pc ∧ c.pc ≤ 88 → c.l "r" ≠ 0 ∧ c.l "r" ≠ c.l "nv"
  c87    : c.pc = 87 → g "cnt" (c.l "hit") = g "owed" (c.l "nodeid") + 1
  r96    : c.pc = 96 ∨ c.pc = 100 → c.l "r" = c.l "nv"
  hv0e   : 107 ≤ c.pc ∧ c.pc ≤ 139 → c.l "hv" = 0
  ie     : 121 ≤ c.pc ∧ c.pc ≤ 134 → c.l "i" < NT
  r0     : 122 ≤ c.pc ∧ c.pc ≤ 130 → c.l "r" = 0
  xi     : 123 ≤ c.pc ∧ c.pc ≤ 129 → g "nvn" (c.l "i") = c.l "x"
  xnz2   : 124 ≤ c.pc ∧ c.pc ≤ 130 → c.l "x" ≠ 0
  idle   : idleP c → g "vcnt" (c.l "x") = 1
  enU    : 127 ≤ c.pc ∧ c.pc ≤ 128 → c.l "en" ≠ 0 ∧ ∀ j, j < NT → j ≠ c.l "i" → g "nid" j ≠ c.l "en"
  n129   : 127 ≤ c.pc ∧ c.pc ≤ 129 → g "nid" (c.l "i") = 0
  ce127  : c.pc = 127 → g "cnt" (c.l "i") = g "owed" (c.l "en")
  ce128  : c.pc = 128 → c.l "ec" = g "owed" (c.l "en")
  cons   : holding c → ∀ j, j < NT → j ≠ exc c → SlotC g j

/-- The table's structure. -/
structure Tab (g : Store) : Prop where
  nuq : ∀ i j, i < NT → j < NT → i ≠ j → g "nid" i ≠ 0 → g "nid" i ≠ g "nid" j
  vuq : ∀ i j, i < NT → j < NT → g "nvn" i = g "nvn" j → g "nvn" i ≠ 0 → i = j
  nv  : ∀ i, i < NT → g "nid" i ≠ 0 → g "nvn" i ≠ 0

structure Inv (s : Sys n) : Prop where
  ids  : ∀ c, (s.cpu c).id = c.val
  cpu  : ∀ c, CpuOK s.g (s.cpu c)
  tab  : Tab s.g
  eq   : ∀ x, 1 ≤ x → s.g "vcnt" x = s.g "ext" x + countBelow s.g "nvn" x NT +
           cpuSum s.cpu (fun c => (heldV c).count x)
  cons : s.g "owner" 0 = 0 → ∀ j, j < NT → SlotC s.g j

/-- Two holders of the lock are one CPU. -/
theorem mutex {s : Sys n} (h : Inv s) (c c' : Fin n) (hc : holding (s.cpu c)) (hc' : holding (s.cpu c')) :
    c = c' := by
  have o1 : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
    rcases hc with hc | ⟨hc, ho⟩
    · exact (h.cpu c).holdsH hc
    · exact (h.cpu c).holdsT hc ho
  have o2 : s.g "owner" ((s.cpu c').l "l") = (s.cpu c').id + 1 := by
    rcases hc' with hc' | ⟨hc', ho⟩
    · exact (h.cpu c').holdsH hc'
    · exact (h.cpu c').holdsT hc' ho
  have l1 : (s.cpu c).l "l" = 0 := by
    rcases hc with hc | ⟨hc, _⟩
    · exact (h.cpu c).lp (Or.inr hc)
    · exact (h.cpu c).lp (Or.inl (by unfold testP at hc; unfold lpP; omega))
  have l2 : (s.cpu c').l "l" = 0 := by
    rcases hc' with hc' | ⟨hc', _⟩
    · exact (h.cpu c').lp (Or.inr hc')
    · exact (h.cpu c').lp (Or.inl (by unfold testP at hc'; unfold lpP; omega))
  rw [l1] at o1; rw [l2, o1, h.ids, h.ids] at o2
  exact Fin.ext (by omega)

/-- A holder's owner word is not free. -/
theorem owner_held {s : Sys n} (h : Inv s) {c : Fin n} (hc : holding (s.cpu c)) : s.g "owner" 0 ≠ 0 := by
  have o1 : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
    rcases hc with hc | ⟨hc, ho⟩
    · exact (h.cpu c).holdsH hc
    · exact (h.cpu c).holdsT hc ho
  have l1 : (s.cpu c).l "l" = 0 := by
    rcases hc with hc | ⟨hc, _⟩
    · exact (h.cpu c).lp (Or.inr hc)
    · exact (h.cpu c).lp (Or.inl (by unfold testP at hc; unfold lpP; omega))
  rw [l1] at o1; omega

theorem SlotC.frame {g g' : Store} {j : Nat} (h : SlotC g j)
    (h1 : ∀ i, g' "nid" i = g "nid" i) (h2 : ∀ i, g' "nvn" i = g "nvn" i)
    (h3 : ∀ i, g' "cnt" i = g "cnt" i) (h4 : ∀ i, g' "owed" i = g "owed" i) : SlotC g' j := by
  unfold SlotC at *
  rw [h1, h2, h3, h4]; exact h

/-- A CPU's clauses stand when the words they read do. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holding c → g' "owner" (c.l "l") = g "owner" (c.l "l"))
    (htab : holding c → (∀ i, g' "nid" i = g "nid" i) ∧ (∀ i, g' "nvn" i = g "nvn" i) ∧
      (∀ i, g' "cnt" i = g "cnt" i) ∧ (∀ i, g' "owed" i = g "owed" i))
    (hv1 : fresh1 c ∨ c.pc = 91 → g' "vcnt" (c.l "nv") = g "vcnt" (c.l "nv"))
    (hv2 : madeP c ∨ idleP c → g' "vcnt" (c.l "x") = g "vcnt" (c.l "x")) :
    CpuOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lp := h.lp
  holdsH := fun hp => by rw [hown (Or.inl hp)]; exact h.holdsH hp
  holdsT := fun hp ho => by rw [hown (Or.inr ⟨hp, ho⟩)]; exact h.holdsT hp ho
  nv0 := h.nv0
  x8 := h.x8
  xa := fun hp => by rw [hv2 (Or.inl hp)]; exact h.xa hp
  x18 := h.x18
  hv0 := h.hv0
  e2 := h.e2
  x0 := h.x0
  x38 := h.x38
  x42 := h.x42
  xnz := h.xnz
  f1 := fun hp => by rw [hv1 (Or.inl hp)]; exact h.f1 hp
  f2 := fun hp => by rw [hv1 (Or.inr hp)]; exact h.f2 hp
  nvnz := h.nvnz
  hv0g := h.hv0g
  ndz := h.ndz
  i0 := h.i0
  ib := h.ib
  ib2 := h.ib2
  kq := fun hp => by rw [(htab (Or.inl (by unfold heldP; omega))).1]; exact h.kq hp
  k75 := h.k75
  q78 := fun hp => by rw [(htab (Or.inl (by unfold heldP; omega))).2.1]; exact h.q78 hp
  q79 := h.q79
  hitF := fun hp hh => by rw [(htab (Or.inl (by unfold heldP; omega))).1]; exact h.hitF hp hh
  nohitA := fun hp hh j hj => by rw [(htab (Or.inl (by unfold heldP; omega))).1]; exact h.nohitA hp hh j hj
  nohitB := fun hp hh j hj => by rw [(htab (Or.inl (by unfold heldP; omega))).1]; exact h.nohitB hp hh j hj
  miss := fun hp hh j hj => by rw [(htab (Or.inl (by unfold heldP; omega))).1]; exact h.miss hp hh j hj
  h76 := h.h76
  hmiss := h.hmiss
  hne := h.hne
  frF := fun hp hh => by rw [(htab (Or.inl (by unfold heldP; omega))).2.1]; exact h.frF hp hh
  frb := h.frb
  nid0 := fun hp => by
    obtain ⟨e1, e2, _⟩ := htab (Or.inl (by unfold heldP; omega))
    rw [e1, e2]; exact h.nid0 hp
  c93 := fun hp => by rw [(htab (Or.inl (by unfold heldP; omega))).2.2.1]; exact h.c93 hp
  c94 := fun hp => by rw [(htab (Or.inl (by unfold heldP; omega))).2.2.2]; exact h.c94 hp
  r85 := fun hp => by rw [(htab (Or.inl (by unfold heldP; omega))).2.1]; exact h.r85 hp
  rnz := h.rnz
  c87 := fun hp => by
    obtain ⟨_, _, e3, e4⟩ := htab (Or.inl (by unfold heldP; omega))
    rw [e3, e4]; exact h.c87 hp
  r96 := h.r96
  hv0e := h.hv0e
  ie := h.ie
  r0 := h.r0
  xi := fun hp => by rw [(htab (Or.inl (by unfold heldP; omega))).2.1]; exact h.xi hp
  xnz2 := h.xnz2
  idle := fun hp => by rw [hv2 (Or.inr hp)]; exact h.idle hp
  enU := fun hp => by
    obtain ⟨a, b⟩ := h.enU hp
    exact ⟨a, fun j hj hji => by rw [(htab (Or.inl (by unfold heldP; omega))).1]; exact b j hj hji⟩
  n129 := fun hp => by rw [(htab (Or.inl (by unfold heldP; omega))).1]; exact h.n129 hp
  ce127 := fun hp => by
    obtain ⟨_, _, e3, e4⟩ := htab (Or.inl (by unfold heldP; omega))
    rw [e3, e4]; exact h.ce127 hp
  ce128 := fun hp => by rw [(htab (Or.inl (by unfold heldP; omega))).2.2.2]; exact h.ce128 hp
  cons := fun hp j hj hje => by
    obtain ⟨e1, e2, e3, e4⟩ := htab hp
    exact (h.cons hp j hj hje).frame e1 e2 e3 e4

/-- The table's structure reads these two words. -/
theorem Tab.frame {g g' : Store} (h : Tab g)
    (h1 : ∀ i, g' "nid" i = g "nid" i) (h2 : ∀ i, g' "nvn" i = g "nvn" i) : Tab g' where
  nuq := fun i j => by rw [h1, h1]; exact h.nuq i j
  vuq := fun i j => by rw [h2, h2]; exact h.vuq i j
  nv := fun i => by rw [h1, h2]; exact h.nv i

theorem ids_upd' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) :
    (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- A step of CPU `k` to the record `c'` and the store `g'` keeps the
invariant when `k`'s own clauses hold after it, the other CPUs'
stand, the table's structure holds, the counts balance, and the
slots are at rest if the lock is free. -/
theorem Inv.gen {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hk : CpuOK g' c')
    (hfr : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (htab : Tab g')
    (heq : ∀ x, 1 ≤ x →
      g' "vcnt" x + (heldV (s.cpu k)).count x + s.g "ext" x + countBelow s.g "nvn" x NT =
      s.g "vcnt" x + (heldV c').count x + g' "ext" x + countBelow g' "nvn" x NT)
    (hcons : g' "owner" 0 = 0 → ∀ j, j < NT → SlotC g' j) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  ids := ids_upd' h k c' hid
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hk
    · simpa [upd_ne _ _ _ _ hck] using hfr c hck
  tab := htab
  eq := fun x hx => by
    have e1 := h.eq x hx
    have e2 := heq x hx
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldV c).count x)
    show g' "vcnt" x = g' "ext" x + countBelow g' "nvn" x NT +
      cpuSum (upd s.cpu k c') (fun c => (heldV c).count x)
    omega
  cons := hcons

/-- What a CPU holds is counted in the vnode's count. -/
theorem Inv.held_pos {s : Sys n} (h : Inv s) (k : Fin n) {x : Nat} (hx : 1 ≤ x)
    (hh : 1 ≤ (heldV (s.cpu k)).count x) : 1 ≤ s.g "vcnt" x := by
  have e1 := h.eq x hx
  have e2 := cpuSum_ge s.cpu (fun c => (heldV c).count x) k
  omega

/-- What the table names is counted in the vnode's count. -/
theorem Inv.tab_pos {s : Sys n} (h : Inv s) {x i : Nat} (hx : 1 ≤ x) (hi : i < NT) (e : s.g "nvn" i = x) :
    1 ≤ s.g "vcnt" x := by
  have e1 := h.eq x hx
  have e2 := countBelow_pos s.g "nvn" x NT i hi e
  omega

/-- A holder is the only one: no other CPU is inside a section. -/
theorem Inv.not_held {s : Sys n} (h : Inv s) {k c : Fin n} (hk : holding (s.cpu k)) (hck : c ≠ k) :
    ¬ heldP (s.cpu c).pc := fun hc => hck (mutex h c k (Or.inl hc) hk)

theorem nv_count (c : Cpu) : 1 ≤ (heldV c).count (c.l "nv") := by
  apply List.count_pos_iff.2
  simp [heldV]

theorem hv_count (c : Cpu) : 1 ≤ (heldV c).count (c.l "hv") := by
  apply List.count_pos_iff.2
  simp [heldV]

theorem count_two (a b : Nat) : 2 ≤ List.count a [b, a, a] :=
  calc 2 = List.count a [a, a] := by simp
    _ ≤ List.count a [b, a, a] := List.count_le_count_cons ..

/-- What makes a step of `k` able to move a vnode's count: the count
is zero (the vnode is being made), `k` holds the vnode, or `k` is
inside a section and the table names it. -/
def Moves (s : Sys n) (k : Fin n) (y : Nat) : Prop :=
  s.g "vcnt" y = 0 ∨ 1 ≤ (heldV (s.cpu k)).count y ∨
    (heldP (s.cpu k).pc ∧ ∃ i, i < NT ∧ s.g "nvn" i = y)

/-- A vnode whose count another CPU's clauses speak of is not one a
step of `k` can move the count of: every reference to it is that
CPU's, or the table's under that CPU's lock. -/
theorem Inv.moves_other {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {y : Nat} (hy : Moves s k y) :
    (fresh1 (s.cpu c) ∨ (s.cpu c).pc = 91 → y ≠ (s.cpu c).l "nv") ∧
    (madeP (s.cpu c) ∨ idleP (s.cpu c) → y ≠ (s.cpu c).l "x") := by
  have hc := h.cpu c
  have s2 := fun x => cpuSum_ge2 s.cpu (fun c => (heldV c).count x) hck
  have s1 := fun x => cpuSum_ge s.cpu (fun c => (heldV c).count x) c
  refine ⟨fun hf e => ?_, fun hf e => ?_⟩
  · -- `nv` of c: its count is c's own references
    subst e
    have hnz : (s.cpu c).l "nv" ≠ 0 := by
      rcases hf with hf | hf
      · exact hf.1
      · exact hc.nvnz (by omega)
    have e1 := h.eq _ (Nat.pos_of_ne_zero hnz)
    have cnt_c : (fresh1 (s.cpu c) → s.g "vcnt" ((s.cpu c).l "nv") = 1 ∧ 1 ≤ (heldV (s.cpu c)).count ((s.cpu c).l "nv")) :=
      fun hf => ⟨hc.f1 hf, nv_count _⟩
    have cnt_c2 : ((s.cpu c).pc = 91 → s.g "vcnt" ((s.cpu c).l "nv") = 2 ∧
        2 ≤ (heldV (s.cpu c)).count ((s.cpu c).l "nv")) := fun hp =>
      ⟨hc.f2 hp, by simp [heldV, hp]; exact count_two _ _⟩
    have key : ∃ m, s.g "vcnt" ((s.cpu c).l "nv") = m ∧ m ≤ (heldV (s.cpu c)).count ((s.cpu c).l "nv") ∧ 1 ≤ m := by
      rcases hf with hf | hf
      · exact ⟨1, (cnt_c hf).1, (cnt_c hf).2, Nat.le_refl _⟩
      · exact ⟨2, (cnt_c2 hf).1, (cnt_c2 hf).2, by omega⟩
    obtain ⟨m, hm, hle, h1⟩ := key
    rcases hy with hy | hy | ⟨_, i, hi, hy⟩
    · omega
    · have := s2 ((s.cpu c).l "nv"); omega
    · have := countBelow_pos s.g "nvn" _ NT i hi hy
      have := s1 ((s.cpu c).l "nv"); omega
  · subst e
    rcases hf with hf | hf
    · -- a vnode c has just made
      obtain ⟨hnz, hv⟩ := hc.xa hf
      have e1 := h.eq _ (Nat.pos_of_ne_zero hnz)
      have hcc : 1 ≤ (heldV (s.cpu c)).count ((s.cpu c).l "x") := by
        apply List.count_pos_iff.2
        unfold madeP at hf
        simp [heldV, hf]
      rcases hy with hy | hy | ⟨_, i, hi, hy⟩
      · omega
      · have := s2 ((s.cpu c).l "x"); omega
      · have := countBelow_pos s.g "nvn" _ NT i hi hy
        have := s1 ((s.cpu c).l "x"); omega
    · -- a vnode c's eviction found idle
      have hv := hc.idle hf
      have hpc : 125 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 129 := by unfold idleP at hf; omega
      have hx := hc.xi (by omega)
      have hnz := hc.xnz2 (by omega)
      have hi := hc.ie (by omega)
      have e1 := h.eq _ (Nat.pos_of_ne_zero hnz)
      have := countBelow_pos s.g "nvn" _ NT _ hi hx
      rcases hy with hy | hy | ⟨hk, _⟩
      · omega
      · have := cpuSum_ge s.cpu (fun c' => (heldV c').count ((s.cpu c).l "x")) k
        omega
      · exact hck (mutex h c k (Or.inl (by unfold heldP; omega)) (Or.inl hk))

/-- A step that writes none of the table's words, the lock's or a
CPU's name: a local step, a count's, or one to a word of no clause.
A count it moves is one it may move. -/
theorem Inv.quiet {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, w ≠ "vcnt" → w ≠ "ext" → w ≠ "state" → w ≠ "o_nodeid" → w ≠ "o_count" → g' w i = s.g w i)
    (hmv : ∀ y, g' "vcnt" y ≠ s.g "vcnt" y → Moves s k y)
    (hk : CpuOK g' c')
    (heq : ∀ x, 1 ≤ x → g' "vcnt" x + (heldV (s.cpu k)).count x + s.g "ext" x =
      s.g "vcnt" x + (heldV c').count x + g' "ext" x) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have w1 : ∀ i, g' "nid" i = s.g "nid" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide)
  have w2 : ∀ i, g' "nvn" i = s.g "nvn" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide)
  have w3 : ∀ i, g' "cnt" i = s.g "cnt" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide)
  have w4 : ∀ i, g' "owed" i = s.g "owed" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide)
  have w6 : ∀ i, g' "current" i = s.g "current" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide)
  have w7 : ∀ i, g' "owner" i = s.g "owner" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide)
  refine h.gen k c' g' hid hk (fun c hck => ?_) (h.tab.frame w1 w2) (fun x hx => ?_) (fun ho j hj => ?_)
  · refine (h.cpu c).frame (w6 _) (fun _ => w7 _) (fun _ => ⟨w1, w2, w3, w4⟩) (fun hf => ?_) (fun hf => ?_)
    · apply Classical.byContradiction
      intro hne
      exact (h.moves_other hck (hmv _ hne)).1 hf rfl
    · apply Classical.byContradiction
      intro hne
      exact (h.moves_other hck (hmv _ hne)).2 hf rfl
  · have e := heq x hx
    have c1 : countBelow g' "nvn" x NT = countBelow s.g "nvn" x NT := countBelow_congr NT (fun i _ => w2 i)
    omega
  · rw [w7] at ho
    exact (h.cons ho j hj).frame w1 w2 w3 w4

/-- An acquire's exchange that finds the lock free. -/
theorem Inv.acq {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hl : (s.cpu k).l "l" = 0)
    (hself : (s.cpu k).l "self" ≠ 0)
    (hfree : s.g "owner" ((s.cpu k).l "l") = 0)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) c')
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x) :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self"), cpu := upd s.cpu k c',
          ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "owner" → ∀ i, (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.gen k c' _ hid hk (fun c hck => ?_) (h.tab.frame (hs _ (by decide)) (hs _ (by decide)))
    (fun x hx => ?_) (fun ho => ?_)
  · refine (h.cpu c).frame (hs _ (by decide) _) (fun hc => ?_)
      (fun _ => ⟨hs _ (by decide), hs _ (by decide), hs _ (by decide), hs _ (by decide)⟩)
      (fun _ => hs _ (by decide) _) (fun _ => hs _ (by decide) _)
    exfalso
    have := owner_held h hc
    rw [hl] at hfree; omega
  · rw [hV x hx, hs _ (by decide), hs _ (by decide), countBelow_congr NT (fun i _ => hs "nvn" (by decide) i)]
  · exfalso
    rw [hl] at ho
    simp [Store.set_def] at ho
    exact hself ho

/-- A release: the slots are at rest. -/
theorem Inv.rel {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc) (he : exc (s.cpu k) = NT)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") 0) c')
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x) :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") 0, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "owner" → ∀ i, (s.g.set "owner" ((s.cpu k).l "l") 0) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.gen k c' _ hid hk (fun c hck => ?_) (h.tab.frame (hs _ (by decide)) (hs _ (by decide)))
    (fun x hx => ?_) (fun _ j hj => ?_)
  · refine (h.cpu c).frame (hs _ (by decide) _) (fun hc => ?_)
      (fun _ => ⟨hs _ (by decide), hs _ (by decide), hs _ (by decide), hs _ (by decide)⟩)
      (fun _ => hs _ (by decide) _) (fun _ => hs _ (by decide) _)
    exact absurd (mutex h c k hc (Or.inl hh)) hck
  · rw [hV x hx, hs _ (by decide), hs _ (by decide), countBelow_congr NT (fun i _ => hs "nvn" (by decide) i)]
  · exact ((h.cpu k).cons (Or.inl hh) j hj (by rw [he]; omega)).frame (hs _ (by decide)) (hs _ (by decide))
      (hs _ (by decide)) (hs _ (by decide))

/-- A holder's write of a slot's word or of `owed`: no other CPU is
in a section. -/
theorem Inv.tabw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (i u : Nat)
    (hw : w = "nid" ∨ w = "nvn" ∨ w = "cnt" ∨ w = "owed")
    (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc)
    (hk : CpuOK (s.g.set w i u) c')
    (htab : Tab (s.g.set w i u))
    (heq : ∀ x, 1 ≤ x →
      (heldV (s.cpu k)).count x + countBelow s.g "nvn" x NT =
      (heldV c').count x + countBelow (s.g.set w i u) "nvn" x NT) :
    Inv { g := s.g.set w i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ w → ∀ j, (s.g.set w i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  have n1 : "current" ≠ w := by rcases hw with rfl | rfl | rfl | rfl <;> decide
  have n2 : "owner" ≠ w := by rcases hw with rfl | rfl | rfl | rfl <;> decide
  have n5 : "vcnt" ≠ w := by rcases hw with rfl | rfl | rfl | rfl <;> decide
  have n6 : "ext" ≠ w := by rcases hw with rfl | rfl | rfl | rfl <;> decide
  refine h.gen k c' _ hid hk (fun c hck => ?_) htab (fun x hx => ?_) (fun ho => ?_)
  · exact (h.cpu c).frame (hs _ n1 _) (fun _ => hs _ n2 _)
      (fun hc => absurd (mutex h c k hc (Or.inl hh)) hck) (fun _ => hs _ n5 _) (fun _ => hs _ n5 _)
  · rw [hs _ n5, hs _ n6]
    have e := heq x hx
    omega
  · exfalso
    rw [hs _ n2] at ho
    exact owner_held h (Or.inl hh) ho

/-- A CPU's store of its own `current` word. -/
theorem Inv.boot {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (u : Nat) (hid : c'.id = (s.cpu k).id)
    (hk : CpuOK (s.g.set "current" (s.cpu k).id u) c')
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x) :
    Inv { g := s.g.set "current" (s.cpu k).id u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "current" → ∀ i, (s.g.set "current" (s.cpu k).id u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.gen k c' _ hid hk (fun c hck => ?_) (h.tab.frame (hs _ (by decide)) (hs _ (by decide)))
    (fun x hx => ?_) (fun ho j hj => ?_)
  · refine (h.cpu c).frame ?_ (fun _ => hs _ (by decide) _)
      (fun _ => ⟨hs _ (by decide), hs _ (by decide), hs _ (by decide), hs _ (by decide)⟩)
      (fun _ => hs _ (by decide) _) (fun _ => hs _ (by decide) _)
    simp [Store.set_def, id_ne h hck]
  · rw [hV x hx, hs _ (by decide), hs _ (by decide), countBelow_congr NT (fun i _ => hs "nvn" (by decide) i)]
  · rw [hs _ (by decide)] at ho
    exact (h.cons ho j hj).frame (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide))

/-- A vnode a CPU made and nobody else knows: the count's one
reference is the CPU's `nv`; the table does not name it, nothing
keeps it elsewhere, and it is not also the CPU's hand. -/
theorem Inv.fresh_le {s : Sys n} (h : Inv s) (k : Fin n) (hf : fresh1 (s.cpu k)) :
    (heldV (s.cpu k)).count ((s.cpu k).l "nv") ≤ 1 ∧ countBelow s.g "nvn" ((s.cpu k).l "nv") NT = 0 ∧
      s.g "ext" ((s.cpu k).l "nv") = 0 := by
  have e1 := h.eq _ (Nat.pos_of_ne_zero hf.1)
  have e2 := (h.cpu k).f1 hf
  have e3 := cpuSum_ge s.cpu (fun c => (heldV c).count ((s.cpu k).l "nv")) k
  have e4 := nv_count (s.cpu k)
  omega

theorem hv_nv_count (c : Cpu) (e : c.l "hv" = c.l "nv") : 2 ≤ (heldV c).count (c.l "nv") := by
  simp only [heldV, List.count_append, e, List.count_cons_self, List.count_nil]
  omega

theorem Inv.fresh_hv {s : Sys n} (h : Inv s) (k : Fin n) (hf : fresh1 (s.cpu k)) :
    (s.cpu k).l "hv" ≠ (s.cpu k).l "nv" := fun e => by
  have := (h.fresh_le k hf).1
  have := hv_nv_count _ e
  omega

/-- The table does not name a vnode a CPU made and nobody else
knows. -/
theorem Inv.fresh_out {s : Sys n} (h : Inv s) (k : Fin n) (hf : fresh1 (s.cpu k)) {j : Nat} (hj : j < NT) :
    s.g "nvn" j ≠ (s.cpu k).l "nv" := fun e => by
  have := (h.fresh_le k hf).2.1
  have := countBelow_pos s.g "nvn" _ NT j hj e
  omega

/-- The one word a count's store moves. -/
theorem moves_set {g : Store} {i u y : Nat} (hne : (g.set "vcnt" i u) "vcnt" y ≠ g "vcnt" y) : y = i := by
  apply Classical.byContradiction
  intro hc
  exact hne (by simp [Store.set_def, hc])

/-- `fnode_get` holds its second reference to `nv`: the table does
not name it yet. -/
theorem Inv.fresh2_out {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 91) {j : Nat} (hj : j < NT) :
    s.g "nvn" j ≠ (s.cpu k).l "nv" := fun e => by
  have hnz := (h.cpu k).nvnz (by omega)
  have e1 := h.eq _ (Nat.pos_of_ne_zero hnz)
  have e2 := (h.cpu k).f2 hp
  have e3 := cpuSum_ge s.cpu (fun c => (heldV c).count ((s.cpu k).l "nv")) k
  have e4 : 2 ≤ (heldV (s.cpu k)).count ((s.cpu k).l "nv") := by
    simp [heldV, hp]
    exact count_two _ _
  have e5 := countBelow_pos s.g "nvn" _ NT j hj e
  omega

/-- A slot at rest stays so under a write of another slot's word. -/
theorem SlotC.other {g : Store} {w : String} {i u j : Nat} (h : SlotC g j)
    (hw : w = "cnt" ∨ w = "nvn" ∨ w = "nid") (hne : j ≠ i) : SlotC (g.set w i u) j := by
  rcases hw with rfl | rfl | rfl <;> simpa [SlotC, Store.set_def, hne] using h

/-- And under a write of what is owed for another node id. -/
theorem SlotC.owed_other {g : Store} {N u j : Nat} (h : SlotC g j) (hne : g "nid" j ≠ N) :
    SlotC (g.set "owed" N u) j := by
  simpa [SlotC, Store.set_def, hne] using h

theorem countBelow_none (g : Store) (w : String) (x : Nat) :
    ∀ m, (∀ j, j < m → g w j ≠ x) → countBelow g w x m = 0
  | 0, _ => rfl
  | m + 1, h => by
    simp only [countBelow, countBelow_none g w x m (fun j hj => h j (by omega)), h m (by omega), ite_false]

/-- A value counted 0 times is in no slot. -/
theorem countBelow_zero {g : Store} {w : String} {x m j : Nat} (h : countBelow g w x m = 0) (hj : j < m) :
    g w j ≠ x := fun e => by
  have := countBelow_pos g w x m j hj e; omega

theorem Inv_init : Inv (init n) := by
  refine ⟨fun _ => rfl, fun c => ?_, ?_, fun x hx => ?_, fun _ j _ => ?_⟩
  · constructor <;> simp [init, holding, heldP, testP, meP, selfP, lpP, fresh1, madeP, idleP]
  · constructor <;> simp [init]
  · have hx0 : ¬ (0 = x) := by omega
    have e : cpuSum (init n).cpu (fun c => (heldV c).count x) = 0 :=
      cpuSum_eq_zero (fun c => by simp [init, heldV, hx0])
    have z1 : countBelow (init n).g "nvn" x NT = 0 :=
      countBelow_none _ _ _ NT (fun j _ => by simp [init]; omega)
    rw [e, z1]; simp [init]
  · simp [SlotC, init]

/-! ## The closers of a step's cases -/

theorem count_ite (p : Prop) {_ : Decidable p} (x : Nat) (L M : List Nat) :
    List.count x (if p then L else M) = if p then List.count x L else List.count x M := by
  by_cases hp : p <;> simp [hp]

/-- A compare-and-swap's store, lifted out of the state. -/
theorem sys_ite (p : Prop) {_ : Decidable p} (A B : Store) (X : Fin n → Cpu) (Y : Nat → Ctxt) :
    Inv (Sys.mk (if p then A else B) X Y) = if p then Inv (Sys.mk A X Y) else Inv (Sys.mk B X Y) := by
  by_cases hp : p <;> simp [hp]

set_option hygiene false in
/-- The stepping CPU's clauses at the old pc, as facts. -/
macro "kfacts" : tactic =>
  `(tactic| (have hk := h.cpu k
             have hidk := h.ids k
             obtain ⟨c_cur, c_me, c_self, c_lp, c_holdsH, c_holdsT, c_nv0, c_x8, c_xa, c_x18, c_hv0, c_e2, c_x0, c_x38,
               c_x42, c_xnz, c_f1, c_f2, c_nvnz, c_hv0g, c_ndz, c_i0, c_ib, c_ib2, c_kq, c_k75,
               c_q78, c_q79, c_hitF, c_nohitA, c_nohitB, c_miss, c_h76, c_hmiss, c_hne, c_frF, c_frb,
               c_nid0, c_c93, c_c94, c_r85, c_rnz, c_c87, c_r96, c_hv0e, c_ie, c_r0, c_xi, c_xnz2,
               c_idle, c_enU, c_n129, c_ce127, c_ce128, c_cons⟩ := hk))

set_option hygiene false in
/-- The stepping CPU's clauses at the new pc, from those at the old. -/
macro "ecl " hp:ident : tactic =>
  `(tactic| (kfacts
             cut_clauses [$hp:ident, upd_apply, Store.set_def, holding, heldP, testP, meP, selfP, lpP, fresh1, madeP,
               idleP, exc, Nat.reduceAdd, Nat.reduceMul, String.reduceEq] <;>
               (first | assumption | omega | (simp_all; done) | (simp_all <;> omega) | skip)))

set_option hygiene false in
/-- The held list's count before against after, `x` introduced: the
store opened, the lists at the numeral pcs, the counts, each in its
own pass; then every test of `x` turned one way round (a store's is
`x = i`, a count's `i = x`: split both ways, `simp_all` rewrites
each by the other and does not end). -/
macro "hcore " hp:ident : tactic =>
  `(tactic| (
    (try simp only [Store.set_def, String.reduceEq, true_and, false_and, ite_false]) <;>
    (try simp only [heldV, $hp:ident, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and,
      and_true, false_and, and_false, or_false, false_or, or_true, true_or, ite_true, ite_false]) <;>
    (try simp only [upd_apply, String.reduceEq, ite_true, ite_false, List.count_cons, List.count_nil,
      List.count_append, List.nil_append, List.append_nil, List.cons_append, List.singleton_append, beq_iff_eq,
      count_ite, Nat.add_zero, Nat.zero_add]) <;>
    (try simp only [eq_comm (a := x)]) <;>
      (repeat' split) <;> (first | omega | (subst_vars; omega) | (simp_all; done) | (simp_all <;> omega))))

set_option hygiene false in
/-- The counts balance: the clauses a count's step reads brought in
at the pc, then `hcore`. -/
macro "heq1 " hp:ident : tactic =>
  `(tactic| (have c_nv0 := (h.cpu k).nv0
             have c_x18 := (h.cpu k).x18
             have c_hv0 := (h.cpu k).hv0
             have c_e2 := (h.cpu k).e2
             have c_x0 := (h.cpu k).x0
             have c_x38 := (h.cpu k).x38
             have c_x42 := (h.cpu k).x42
             have c_xnz := (h.cpu k).xnz
             have c_hv0g := (h.cpu k).hv0g
             have c_rnz := (h.cpu k).rnz
             have c_r96 := (h.cpu k).r96
             have c_hv0e := (h.cpu k).hv0e
             have c_r0 := (h.cpu k).r0
             simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
               true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true,
               true_or] at c_nv0 c_x18 c_hv0 c_e2 c_x0 c_x38 c_x42 c_xnz c_hv0g c_rnz c_r96 c_hv0e c_r0
             hcore $hp))

set_option hygiene false in
/-- The same from the statement: `x` introduced first. -/
macro "heq0 " hp:ident : tactic =>
  `(tactic| (intro x hx
             heq1 $hp))

set_option hygiene false in
/-- The words a quiet step leaves. -/
macro "efr" : tactic =>
  `(tactic| first | (intro w i _ _ _ _ _; rfl)
                  | (intro w i h1 h2 h3 h4 h5; simp [Store.set_def, h1, h2, h3, h4, h5]; done))

set_option hygiene false in
/-- A step that moves no count. -/
macro "emv" : tactic =>
  `(tactic| first | (intro y hne; exact absurd rfl hne)
                  | (intro y hne; simp [Store.set_def] at hne; done))

set_option hygiene false in
/-- What is left of a quiet step once the state is explicit. -/
macro "mq " hp:ident : tactic =>
  `(tactic| (refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_
             · efr
             · emv
             · ecl $hp
             · heq0 $hp))

set_option hygiene false in
/-- A quiet step that moves a count: the tactic shows it may, from
`hne`, the count's difference at `y`. -/
macro "mqm " hp:ident t:tacticSeq : tactic =>
  `(tactic| (refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_
             · efr
             · (intro y hne; ($t:tacticSeq))
             · ecl $hp
             · heq0 $hp))

set_option hygiene false in
/-- `mq` with a tactic for the clauses the closer leaves: the old
clauses are `c_*`, cut at the pc; the new clause's first antecedent,
where it has one beyond its range, is `hh`. -/
macro "mq2 " hp:ident t:tacticSeq : tactic =>
  `(tactic| (refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_
             · efr
             · emv
             · (ecl $hp) <;> ($t:tacticSeq)
             · heq0 $hp))

set_option hygiene false in
macro "mloc2 " hp:ident t:tacticSeq : tactic =>
  `(tactic| (step_simp $hp prog_eq
             mq2 $hp $t))

set_option hygiene false in
macro "mbr2 " hp:ident t:tacticSeq : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;>
             (try (rename_i hc
                   first | (replace hc := of_decide_eq_true hc)
                         | (replace hc := show ¬ _ from fun hx => hc (decide_eq_true hx))
                         | (simp at hc) | skip)) <;>
             mq2 $hp $t))

set_option hygiene false in
/-- An instruction that writes no word a clause reads and does not
branch. -/
macro "mloc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             mq $hp))

set_option hygiene false in
/-- A branch. -/
macro "mbr " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;>
             (try (rename_i hc
                   first | (replace hc := of_decide_eq_true hc)
                         | (replace hc := show ¬ _ from fun hx => hc (decide_eq_true hx))
                         | (simp at hc) | skip)) <;>
             mq $hp))

set_option hygiene false in
/-- An acquire's exchange. -/
macro "macq " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "owner" ((s.cpu k).l "l") = 0
             · simp only [hc, ite_true]
               have hl0 := (h.cpu k).lp (by simp [lpP, heldP, $hp:ident])
               have hcs := h.cons (by have hc0 := hc; rw [hl0] at hc0; exact hc0)
               refine Inv.acq h k _ rfl hl0
                 (by have := (h.cpu k).self (by simp [selfP, $hp:ident]); omega) hc ?_ ?_
               · (ecl $hp) <;> (intro j hj _; simpa [SlotC, Store.set_def] using hcs j hj)
               · heq0 $hp
             · simp only [hc, ite_false]
               mq $hp))

set_option hygiene false in
/-- A release. -/
macro "mrel " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.rel h k _ rfl (by simp [heldP, $hp:ident]) (by simp [exc, $hp:ident]) ?_ ?_
             · ecl $hp
             · heq0 $hp))

set_option hygiene false in
/-- A compare-and-swap of a word no count is: both arms quiet. The
term is the exchange's test. -/
macro "mcas " hp:ident c:term : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : $c
             · simp only [hc, ite_true]
               mq $hp
             · simp only [hc, ite_false]
               mq $hp))

set_option hygiene false in
/-- A holder's write of a slot's count or of `owed`: the table's
structure does not read either, and no vnode moves. The tactic
closes the clauses the closer leaves. -/
macro "mtw " hp:ident w:term:max t:tacticSeq : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.tabw h k _ $w _ _ (by simp) rfl (by simp [heldP, $hp:ident]) ?_ ?_ ?_
             · (ecl $hp) <;> ($t:tacticSeq)
             · exact h.tab.frame (fun i => by simp [Store.set_def]) (fun i => by simp [Store.set_def])
             · intro x hx
               rw [countBelow_set_other _ _ _ (by decide)]
               heq1 $hp))

set_option hygiene false in
/-- pc 0: a CPU names its thread. -/
macro "mboot " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.boot h k _ _ rfl ?_ ?_
             · ecl $hp
             · heq0 $hp))

theorem count_pos_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : 1 ≤ L.count a :=
  List.count_pos_iff.2 h

end Files.FuseNode
