-- Copyright 2026 Pebblebed Management Company, LLC.
import files.mtabd
import model.Cut
import model.Count
import model.TSO

/-!
# files/mtabd_inv.lean

The invariant of files/mtabd.lean's program, the lemmas a step uses
and the closers of files/mtabd_step.lean's cases.

`Inv` is, of every state:

* `cpu`: each CPU's facts by pc (`CpuOK`): the lock's (who owns it),
  what a holder has read of the table (which stays so until its
  release: only a holder writes a record's words or a flag), what a
  record's claimant knows of its record (`ownW`: claimed, both words
  NULL), and the tests' facts.
* `tab`: the table's structure (`Tab`), at every instant, inside the
  sections too: a free record's words are NULL; a record that covers
  has a root; a root's `mnt` is its record; a covered vnode's flag is
  set; no two records cover one vnode; no record is mounted on a
  record's root.
* `eq`: the count's equation: a vnode's count is the references kept
  elsewhere, the records' `root` words naming it, their `covered`
  words naming it, and what the CPUs hold (`heldV`).
* `ox`, `leak`: a claimed record that is not published is one CPU's,
  and only one's.

`own c`: CPU `c` has the record `m` to itself: from mount_alloc's
claim to mount_add's store of the root or to mount_free, and from
mount_remove's clearing of the root to mount_free.

The clauses are run on executions by files/mtabd_sim.py, which reads
the program from files/mtabd.lean and has the clauses by hand under
the names here.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Mtabd
open Model

variable {n : Nat}

/-! ## Roles by pc -/

/-- The test of an acquire's exchange. -/
abbrev testP (p : Nat) : Prop := p = 58 ∨ p = 94 ∨ p = 137 ∨ p = 193
/-- Inside a section of the mount lock, past the exchange's test. -/
abbrev heldP (p : Nat) : Prop :=
  p = 59 ∨ (62 ≤ p ∧ p ≤ 70) ∨ p = 95 ∨ (98 ≤ p ∧ p ≤ 106) ∨ p = 138 ∨ (141 ≤ p ∧ p ≤ 165) ∨
    p = 194 ∨ (197 ≤ p ∧ p ≤ 213)
abbrev meP (p : Nat) : Prop :=
  (55 ≤ p ∧ p ≤ 61) ∨ (91 ≤ p ∧ p ≤ 97) ∨ (134 ≤ p ∧ p ≤ 140) ∨ (190 ≤ p ∧ p ≤ 196)
abbrev selfP (p : Nat) : Prop :=
  (56 ≤ p ∧ p ≤ 61) ∨ (92 ≤ p ∧ p ≤ 97) ∨ (135 ≤ p ∧ p ≤ 140) ∨ (191 ≤ p ∧ p ≤ 196)
abbrev lpP (p : Nat) : Prop :=
  (54 ≤ p ∧ p ≤ 61) ∨ (90 ≤ p ∧ p ≤ 97) ∨ (133 ≤ p ∧ p ≤ 140) ∨ (189 ≤ p ∧ p ≤ 196)

/-- This CPU's thread owns the mount lock. -/
def holding (c : Cpu) : Prop := heldP c.pc ∨ (testP c.pc ∧ c.l "old" = 0)

/-- The record `m` is this CPU's alone: claimed, not published. -/
def own (c : Cpu) : Prop :=
  (c.pc = 126 ∧ c.l "ok" = 0) ∨ (127 ≤ c.pc ∧ c.pc ≤ 162) ∨ (167 ≤ c.pc ∧ c.pc ≤ 176) ∨ c.pc = 179 ∨
    c.pc = 181 ∨ ((c.pc = 165 ∨ c.pc = 166) ∧ c.l "r" ≠ 0) ∨ c.pc = 212 ∨ (215 ≤ c.pc ∧ c.pc ≤ 233) ∨
    c.pc = 235 ∨ ((c.pc = 213 ∨ c.pc = 214 ∨ c.pc = 234) ∧ c.l "r" = 0)

/-- The vnode references a CPU holds, by pc: its hand; one on its way
into the hand or out of it; a crossing's; the mounter's root and its
reference to the mount point until they are the record's; the
unmounter's two from the record until they are put. A value 0 names no
vnode. -/
def heldA (c : Cpu) : List Nat :=
  [c.l "hv"] ++
  (if (c.pc = 9 ∧ c.l "ok" = 0) ∨ c.pc = 10 then [c.l "x"] else []) ++
  (if c.pc = 19 then [c.l "x"] else []) ++
  (if (c.pc = 28 ∧ c.l "ok" = c.l "e") ∨ c.pc = 29 then [c.l "x"] else []) ++
  (if c.pc = 38 ∨ c.pc = 39 ∨ c.pc = 41 ∨ c.pc = 42 ∨ ((c.pc = 40 ∨ c.pc = 43) ∧ c.l "sn" ≠ c.l "ov")
    then [c.l "x"] else []) ++
  (if 68 ≤ c.pc ∧ c.pc ≤ 72 then [c.l "x"] else []) ++
  (if c.pc = 73 ∨ c.pc = 74 ∨ c.pc = 76 ∨ c.pc = 77 ∨ ((c.pc = 75 ∨ c.pc = 78) ∧ c.l "sn" ≠ c.l "ov")
    then [c.l "w"] else [])

def heldB (c : Cpu) : List Nat :=
  (if 104 ≤ c.pc ∧ c.pc ≤ 108 then [c.l "x"] else []) ++
  (if c.pc = 109 ∨ c.pc = 110 ∨ c.pc = 112 ∨ c.pc = 113 ∨ ((c.pc = 111 ∨ c.pc = 114) ∧ c.l "sn" ≠ c.l "ov")
    then [c.l "dir"] else []) ++
  (if (c.pc = 130 ∧ c.l "ok" = 0) ∨ (131 ≤ c.pc ∧ c.pc ≤ 162) ∨ ((c.pc = 165 ∨ c.pc = 166) ∧ c.l "r" ≠ 0) ∨
      c.pc = 167 ∨ c.pc = 168 ∨ c.pc = 170 ∨ c.pc = 171 ∨ ((c.pc = 169 ∨ c.pc = 172) ∧ c.l "sn" ≠ c.l "ov")
    then [c.l "root"] else []) ++
  (if c.pc = 162 ∨ c.pc = 163 then [c.l "at"] else []) ++
  (if (210 ≤ c.pc ∧ c.pc ≤ 212) ∨ ((c.pc = 213 ∨ c.pc = 214) ∧ c.l "r" = 0) ∨
      c.pc = 215 ∨ c.pc = 216 ∨ c.pc = 218 ∨ c.pc = 219 ∨ ((c.pc = 217 ∨ c.pc = 220) ∧ c.l "sn" ≠ c.l "ov")
    then [c.l "c"] else []) ++
  (if c.pc = 212 ∨ ((c.pc = 213 ∨ c.pc = 214) ∧ c.l "r" = 0) ∨ (215 ≤ c.pc ∧ c.pc ≤ 223) ∨
      c.pc = 224 ∨ c.pc = 225 ∨ c.pc = 227 ∨ c.pc = 228 ∨ ((c.pc = 226 ∨ c.pc = 229) ∧ c.l "sn" ≠ c.l "ov")
    then [c.l "root"] else [])

def heldV (c : Cpu) : List Nat := heldA c ++ heldB c

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur    : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me     : meP c.pc → c.l "me" = c.id
  self   : selfP c.pc → c.l "self" = c.id + 1
  lp     : lpP c.pc ∨ heldP c.pc → c.l "l" = 0
  holdsH : heldP c.pc → g "owner" (c.l "l") = c.id + 1
  holdsT : testP c.pc → c.l "old" = 0 → g "owner" (c.l "l") = c.id + 1
  h0     : (6 ≤ c.pc ∧ c.pc ≤ 10) ∨ (24 ≤ c.pc ∧ c.pc ≤ 29) → c.l "hv" = 0
  hvnz   : c.pc = 36 ∨ (51 ≤ c.pc ∧ c.pc ≤ 52) ∨ (87 ≤ c.pc ∧ c.pc ≤ 88) ∨ (123 ≤ c.pc ∧ c.pc ≤ 131) ∨
             (186 ≤ c.pc ∧ c.pc ≤ 187) → c.l "hv" ≠ 0
  e2     : c.pc = 27 → c.l "e" ≠ 0
  x3     : c.pc = 37 → c.l "x" = c.l "hv"
  xnz    : 37 ≤ c.pc ∧ c.pc ≤ 43 → c.l "x" ≠ 0
  wv     : 53 ≤ c.pc ∧ c.pc ≤ 72 → c.l "w" = c.l "hv"
  wnz    : 53 ≤ c.pc ∧ c.pc ≤ 78 → c.l "w" ≠ 0
  dv     : 89 ≤ c.pc ∧ c.pc ≤ 108 → c.l "dir" = c.l "hv"
  dnz    : 89 ≤ c.pc ∧ c.pc ≤ 114 → c.l "dir" ≠ 0
  x0     : (63 ≤ c.pc ∧ c.pc ≤ 64) ∨ (99 ≤ c.pc ∧ c.pc ≤ 100) → c.l "x" = 0
  mb     : (52 ≤ c.pc ∧ c.pc ≤ 70) ∨ (88 ≤ c.pc ∧ c.pc ≤ 106) ∨ (187 ≤ c.pc ∧ c.pc ≤ 235) → c.l "m" < 3
  dnx    : 66 ≤ c.pc ∧ c.pc ≤ 69 → g "mroot" (c.l "m") = c.l "x"
  upx    : 102 ≤ c.pc ∧ c.pc ≤ 105 → g "mcov" (c.l "m") = c.l "x"
  xn     : c.pc = 67 ∨ c.pc = 103 → c.l "x" ≠ 0
  d1     : c.pc = 64 → c.l "c0" = g "mcov" (c.l "m")
  d2     : 65 ≤ c.pc ∧ c.pc ≤ 69 → g "mcov" (c.l "m") = c.l "w"
  d3     : c.pc = 70 → (g "mcov" (c.l "m") = c.l "w" ∧ g "mroot" (c.l "m") = c.l "x") ∨
             (g "mcov" (c.l "m") ≠ c.l "w" ∧ c.l "x" = 0)
  u1     : c.pc = 100 → c.l "r0" = g "mroot" (c.l "m")
  u2     : 101 ≤ c.pc ∧ c.pc ≤ 105 → g "mroot" (c.l "m") = c.l "dir"
  u3     : c.pc = 106 → (g "mroot" (c.l "m") = c.l "dir" ∧ g "mcov" (c.l "m") = c.l "x") ∨
             (g "mroot" (c.l "m") ≠ c.l "dir" ∧ c.l "x" = 0)
  m124   : c.pc = 124 → c.l "m" < 2
  m6     : 125 ≤ c.pc ∧ c.pc ≤ 182 → 1 ≤ c.l "m" ∧ c.l "m" ≤ 2
  atnz   : 132 ≤ c.pc ∧ c.pc ≤ 164 → c.l "at" ≠ 0
  atv    : 132 ≤ c.pc ∧ c.pc ≤ 161 → c.l "at" = c.l "hv"
  rnz    : 129 ≤ c.pc ∧ c.pc ≤ 176 → c.l "root" ≠ 0
  ownW   : own c → g "mstate" (c.l "m") ≠ 0 ∧ g "mroot" (c.l "m") = 0 ∧ g "mcov" (c.l "m") = 0
  aV     : 142 ≤ c.pc ∧ c.pc ≤ 144 → c.l "mm" = g "vmnt" (c.l "at")
  aZ     : c.pc = 143 → c.l "r0" = 0
  aN     : c.pc = 144 → c.l "mm" ≠ 0
  aR     : 145 ≤ c.pc ∧ c.pc ≤ 146 → c.l "r0" = g "mroot" (g "vmnt" (c.l "at"))
  a1     : 149 ≤ c.pc ∧ c.pc ≤ 163 → ∀ m2, g "mroot" m2 ≠ c.l "at"
  a2m    : c.pc = 150 → c.l "mm" = g "vmnt" (c.l "root")
  a2     : 153 ≤ c.pc ∧ c.pc ≤ 163 → g "vmnt" (c.l "root") = c.l "m" ∧ c.l "at" ≠ c.l "root"
  a3f    : c.pc = 154 → c.l "f" = g "vcovd" (c.l "root")
  a3     : 157 ≤ c.pc ∧ c.pc ≤ 162 → g "vcovd" (c.l "root") = 0
  a4t    : c.pc = 158 → c.l "f" = 0 → ∀ m2, g "mcov" m2 ≠ c.l "at"
  a4     : 161 ≤ c.pc ∧ c.pc ≤ 163 → ∀ m2, g "mcov" m2 ≠ c.l "at"
  a4f    : 158 ≤ c.pc ∧ c.pc ≤ 163 → g "vcovd" (c.l "at") ≠ 0
  a5     : c.pc = 163 → g "mroot" (c.l "m") = c.l "root" ∧ g "mcov" (c.l "m") = 0
  rv     : 188 ≤ c.pc ∧ c.pc ≤ 229 → c.l "root" ≠ 0
  r1     : c.pc = 199 → c.l "r0" = g "mroot" (c.l "m")
  r2     : 202 ≤ c.pc ∧ c.pc ≤ 211 → g "mroot" (c.l "m") = c.l "root"
  r3     : 198 ≤ c.pc ∧ c.pc ≤ 202 → c.l "c" = g "mcov" (c.l "m")
  r4     : 205 ≤ c.pc ∧ c.pc ≤ 209 → g "mcov" (c.l "m") = c.l "c"
  cnz    : (205 ≤ c.pc ∧ c.pc ≤ 212) ∨ ((c.pc = 213 ∨ c.pc = 214) ∧ c.l "r" = 0) ∨ (215 ≤ c.pc ∧ c.pc ≤ 220) →
             c.l "c" ≠ 0
  r5     : c.pc = 210 → ∀ m2, g "mcov" m2 ≠ c.l "c"
  r7     : 210 ≤ c.pc ∧ c.pc ≤ 211 → g "mcov" (c.l "m") = 0
  rE     : c.pc = 148 ∨ c.pc = 152 ∨ c.pc = 156 ∨ c.pc = 160 ∨ c.pc = 201 ∨ c.pc = 204 ∨ c.pc = 208 →
             c.l "r" ≠ 0
  rZ     : 215 ≤ c.pc ∧ c.pc ≤ 233 → c.l "r" = 0

/-- The table's structure. -/
structure Tab (g : Store) : Prop where
  z    : g "mroot" 0 = 0
  dead : ∀ m, g "mstate" m = 0 → g "mroot" m = 0 ∧ g "mcov" m = 0
  cr   : ∀ m, g "mcov" m ≠ 0 → g "mroot" m ≠ 0
  rm   : ∀ m, g "mroot" m ≠ 0 → g "vmnt" (g "mroot" m) = m
  fl   : ∀ m, g "mcov" m ≠ 0 → g "vcovd" (g "mcov" m) ≠ 0
  uq   : ∀ m1 m2, g "mcov" m1 = g "mcov" m2 → g "mcov" m1 ≠ 0 → m1 = m2
  flat : ∀ m m2, g "mcov" m ≠ 0 → g "mroot" m2 ≠ g "mcov" m

structure Inv (s : Sys n) : Prop where
  ids  : ∀ c, (s.cpu c).id = c.val
  cpu  : ∀ c, CpuOK s.g (s.cpu c)
  tab  : Tab s.g
  eq   : ∀ x, 1 ≤ x → s.g "vcnt" x = s.g "ext" x + countBelow s.g "mroot" x 3 + countBelow s.g "mcov" x 3 +
           cpuSum s.cpu (fun c => (heldV c).count x)
  ox   : ∀ c c', c ≠ c' → own (s.cpu c) → own (s.cpu c') → (s.cpu c).l "m" ≠ (s.cpu c').l "m"
  leak : ∀ m, s.g "mstate" m ≠ 0 → s.g "mroot" m = 0 → ∃ c, own (s.cpu c) ∧ (s.cpu c).l "m" = m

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

/-- A CPU's clauses stand when the words they read do. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holding c → g' "owner" (c.l "l") = g "owner" (c.l "l"))
    (hvm : ∀ i, g' "vmnt" i = g "vmnt" i)
    (htab : heldP c.pc → (∀ i, g' "mroot" i = g "mroot" i) ∧ (∀ i, g' "mcov" i = g "mcov" i) ∧
      (∀ i, g' "vcovd" i = g "vcovd" i))
    (how : own c → g' "mstate" (c.l "m") = g "mstate" (c.l "m") ∧ g' "mroot" (c.l "m") = g "mroot" (c.l "m") ∧
      g' "mcov" (c.l "m") = g "mcov" (c.l "m")) :
    CpuOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lp := h.lp
  holdsH := fun hp => by rw [hown (Or.inl hp)]; exact h.holdsH hp
  holdsT := fun hp ho => by rw [hown (Or.inr ⟨hp, ho⟩)]; exact h.holdsT hp ho
  h0 := h.h0
  hvnz := h.hvnz
  e2 := h.e2
  x3 := h.x3
  xnz := h.xnz
  wv := h.wv
  wnz := h.wnz
  dv := h.dv
  dnz := h.dnz
  x0 := h.x0
  mb := h.mb
  dnx := fun hp => by rw [(htab (by unfold heldP; omega)).1]; exact h.dnx hp
  upx := fun hp => by rw [(htab (by unfold heldP; omega)).2.1]; exact h.upx hp
  xn := h.xn
  d1 := fun hp => by rw [(htab (by unfold heldP; omega)).2.1]; exact h.d1 hp
  d2 := fun hp => by rw [(htab (by unfold heldP; omega)).2.1]; exact h.d2 hp
  d3 := fun hp => by
    obtain ⟨e1, e2, _⟩ := htab (by unfold heldP; omega)
    rw [e1, e2]; exact h.d3 hp
  u1 := fun hp => by rw [(htab (by unfold heldP; omega)).1]; exact h.u1 hp
  u2 := fun hp => by rw [(htab (by unfold heldP; omega)).1]; exact h.u2 hp
  u3 := fun hp => by
    obtain ⟨e1, e2, _⟩ := htab (by unfold heldP; omega)
    rw [e1, e2]; exact h.u3 hp
  m124 := h.m124
  m6 := h.m6
  atnz := h.atnz
  atv := h.atv
  rnz := h.rnz
  ownW := fun ho => by obtain ⟨e1, e2, e3⟩ := how ho; rw [e1, e2, e3]; exact h.ownW ho
  aV := fun hp => by rw [hvm]; exact h.aV hp
  aZ := h.aZ
  aN := h.aN
  aR := fun hp => by rw [(htab (by unfold heldP; omega)).1, hvm]; exact h.aR hp
  a1 := fun hp m2 => by rw [(htab (by unfold heldP; omega)).1]; exact h.a1 hp m2
  a2m := fun hp => by rw [hvm]; exact h.a2m hp
  a2 := fun hp => by rw [hvm]; exact h.a2 hp
  a3f := fun hp => by rw [(htab (by unfold heldP; omega)).2.2]; exact h.a3f hp
  a3 := fun hp => by rw [(htab (by unfold heldP; omega)).2.2]; exact h.a3 hp
  a4t := fun hp hf m2 => by rw [(htab (by unfold heldP; omega)).2.1]; exact h.a4t hp hf m2
  a4 := fun hp m2 => by rw [(htab (by unfold heldP; omega)).2.1]; exact h.a4 hp m2
  a4f := fun hp => by rw [(htab (by unfold heldP; omega)).2.2]; exact h.a4f hp
  a5 := fun hp => by
    obtain ⟨e1, e2, _⟩ := htab (by unfold heldP; omega)
    rw [e1, e2]; exact h.a5 hp
  rv := h.rv
  r1 := fun hp => by rw [(htab (by unfold heldP; omega)).1]; exact h.r1 hp
  r2 := fun hp => by rw [(htab (by unfold heldP; omega)).1]; exact h.r2 hp
  r3 := fun hp => by rw [(htab (by unfold heldP; omega)).2.1]; exact h.r3 hp
  r4 := fun hp => by rw [(htab (by unfold heldP; omega)).2.1]; exact h.r4 hp
  cnz := h.cnz
  r5 := fun hp m2 => by rw [(htab (by unfold heldP; omega)).2.1]; exact h.r5 hp m2
  r7 := fun hp => by rw [(htab (by unfold heldP; omega)).2.1]; exact h.r7 hp
  rE := h.rE
  rZ := h.rZ

/-- The table's structure reads these six words. -/
theorem Tab.frame {g g' : Store} (h : Tab g)
    (h1 : ∀ i, g' "mroot" i = g "mroot" i) (h2 : ∀ i, g' "mcov" i = g "mcov" i)
    (h3 : ∀ i, g' "mstate" i = g "mstate" i) (h4 : ∀ i, g' "vcovd" i = g "vcovd" i)
    (h5 : ∀ i, g' "vmnt" i = g "vmnt" i) : Tab g' where
  z := by rw [h1]; exact h.z
  dead := fun m => by rw [h1, h2, h3]; exact h.dead m
  cr := fun m => by rw [h1, h2]; exact h.cr m
  rm := fun m => by rw [h1, h5]; exact h.rm m
  fl := fun m => by rw [h2, h4]; exact h.fl m
  uq := fun m1 m2 => by rw [h2, h2]; exact h.uq m1 m2
  flat := fun m m2 => by rw [h1, h2]; exact h.flat m m2

theorem ids_upd' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) :
    (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- A step of CPU `k` to the record `c'` and the store `g'` keeps the
invariant when `k`'s own clauses hold after it, the other CPUs' stand,
the table's structure holds, the counts balance, `k` owns no record
another CPU owns, and every claimed record that is not published still
has its owner. -/
theorem Inv.gen {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hk : CpuOK g' c')
    (hfr : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (htab : Tab g')
    (heq : ∀ x, 1 ≤ x →
      g' "vcnt" x + (heldV (s.cpu k)).count x + s.g "ext" x + countBelow s.g "mroot" x 3 +
        countBelow s.g "mcov" x 3 =
      s.g "vcnt" x + (heldV c').count x + g' "ext" x + countBelow g' "mroot" x 3 + countBelow g' "mcov" x 3)
    (hox : ∀ c, c ≠ k → own c' → own (s.cpu c) → c'.l "m" ≠ (s.cpu c).l "m")
    (hlk : ∀ m, g' "mstate" m ≠ 0 → g' "mroot" m = 0 →
      (own c' ∧ c'.l "m" = m) ∨ ∃ c, c ≠ k ∧ own (s.cpu c) ∧ (s.cpu c).l "m" = m) :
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
    simp only at e3 ⊢
    omega
  ox := fun c c₂ hcc h1 h2 => by
    by_cases hc : c = k
    · subst hc; simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hcc)] at h1 h2 ⊢
      exact hox c₂ (Ne.symm hcc) h1 h2
    · by_cases hc2 : c₂ = k
      · subst hc2; simp only [upd_same, upd_ne _ _ _ _ hcc] at h1 h2 ⊢
        exact fun e => hox c hcc h2 h1 e.symm
      · simp only [upd_ne _ _ _ _ hc, upd_ne _ _ _ _ hc2] at h1 h2 ⊢
        exact h.ox c c₂ hcc h1 h2
  leak := fun m hm hr => by
    rcases hlk m hm hr with ⟨ho, e⟩ | ⟨c, hck, ho, e⟩
    · exact ⟨k, by simpa [upd_same] using ho, by simpa [upd_same] using e⟩
    · exact ⟨c, by simpa [upd_ne _ _ _ _ hck] using ho, by simpa [upd_ne _ _ _ _ hck] using e⟩

/-- `k`'s record is no other owner's when its ownership is not new. -/
theorem Inv.ox_mono {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (ho : own c' → own (s.cpu k) ∧ c'.l "m" = (s.cpu k).l "m") :
    ∀ c, c ≠ k → own c' → own (s.cpu c) → c'.l "m" ≠ (s.cpu c).l "m" :=
  fun c hck h1 h2 => by rw [(ho h1).2]; exact h.ox k c (Ne.symm hck) (ho h1).1 h2

/-- Every claimed, unpublished record keeps its owner when `k` keeps
its own. -/
theorem Inv.leak_mono {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) {g' : Store}
    (h1 : ∀ i, g' "mroot" i = s.g "mroot" i) (h3 : ∀ i, g' "mstate" i = s.g "mstate" i)
    (ho : own (s.cpu k) → own c' ∧ c'.l "m" = (s.cpu k).l "m") :
    ∀ m, g' "mstate" m ≠ 0 → g' "mroot" m = 0 →
      (own c' ∧ c'.l "m" = m) ∨ ∃ c, c ≠ k ∧ own (s.cpu c) ∧ (s.cpu c).l "m" = m := by
  intro m hm hr
  rw [h3] at hm; rw [h1] at hr
  obtain ⟨c, hc, e⟩ := h.leak m hm hr
  by_cases hck : c = k
  · subst hck; exact .inl ⟨(ho hc).1, by rw [(ho hc).2]; exact e⟩
  · exact .inr ⟨c, hck, hc, e⟩

/-- A step that writes none of the words the clauses read: a local
step, a count's, or one to a word of no clause. -/
theorem Inv.quiet {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, w ≠ "vcnt" → w ≠ "ext" → w ≠ "state" → g' w i = s.g w i)
    (hk : CpuOK s.g c')
    (heq : ∀ x, 1 ≤ x → g' "vcnt" x + (heldV (s.cpu k)).count x + s.g "ext" x =
      s.g "vcnt" x + (heldV c').count x + g' "ext" x)
    (ho1 : own c' → own (s.cpu k) ∧ c'.l "m" = (s.cpu k).l "m")
    (ho2 : own (s.cpu k) → own c' ∧ c'.l "m" = (s.cpu k).l "m") :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have w1 : ∀ i, g' "mroot" i = s.g "mroot" i := fun i => hg _ i (by decide) (by decide) (by decide)
  have w2 : ∀ i, g' "mcov" i = s.g "mcov" i := fun i => hg _ i (by decide) (by decide) (by decide)
  have w3 : ∀ i, g' "mstate" i = s.g "mstate" i := fun i => hg _ i (by decide) (by decide) (by decide)
  have w4 : ∀ i, g' "vcovd" i = s.g "vcovd" i := fun i => hg _ i (by decide) (by decide) (by decide)
  have w5 : ∀ i, g' "vmnt" i = s.g "vmnt" i := fun i => hg _ i (by decide) (by decide) (by decide)
  have w6 : ∀ i, g' "current" i = s.g "current" i := fun i => hg _ i (by decide) (by decide) (by decide)
  have w7 : ∀ i, g' "owner" i = s.g "owner" i := fun i => hg _ i (by decide) (by decide) (by decide)
  have fr : ∀ c, CpuOK s.g c → CpuOK g' c := fun c hc =>
    hc.frame (w6 _) (fun _ => w7 _) w5 (fun _ => ⟨w1, w2, w4⟩) (fun _ => ⟨w3 _, w1 _, w2 _⟩)
  refine h.gen k c' g' hid (fr _ hk) (fun c _ => fr _ (h.cpu c)) (h.tab.frame w1 w2 w3 w4 w5) (fun x hx => ?_)
    (h.ox_mono k c' ho1) (h.leak_mono k c' w1 w3 ho2)
  have e := heq x hx
  have c1 : countBelow g' "mroot" x 3 = countBelow s.g "mroot" x 3 := countBelow_congr 3 (fun i _ => w1 i)
  have c2 : countBelow g' "mcov" x 3 = countBelow s.g "mcov" x 3 := countBelow_congr 3 (fun i _ => w2 i)
  omega

/-- What a CPU holds is counted in the vnode's count. -/
theorem Inv.held_pos {s : Sys n} (h : Inv s) (k : Fin n) {x : Nat} (hx : 1 ≤ x)
    (hh : 1 ≤ (heldV (s.cpu k)).count x) : 1 ≤ s.g "vcnt" x := by
  have e1 := h.eq x hx
  have e2 := cpuSum_ge s.cpu (fun c => (heldV c).count x) k
  omega

/-- A holder is the only one: no other CPU is inside a section. -/
theorem Inv.not_held {s : Sys n} (h : Inv s) {k c : Fin n} (hk : holding (s.cpu k)) (hck : c ≠ k) :
    ¬ heldP (s.cpu c).pc := fun hc => hck (mutex h c k (Or.inl hc) hk)

/-- An acquire's exchange that finds the lock free. -/
theorem Inv.acq {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hl : (s.cpu k).l "l" = 0)
    (hfree : s.g "owner" ((s.cpu k).l "l") = 0)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) c')
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (ho1 : own c' → own (s.cpu k) ∧ c'.l "m" = (s.cpu k).l "m")
    (ho2 : own (s.cpu k) → own c' ∧ c'.l "m" = (s.cpu k).l "m") :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self"), cpu := upd s.cpu k c',
          ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "owner" → ∀ i, (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.gen k c' _ hid hk (fun c hck => ?_)
    (h.tab.frame (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)))
    (fun x hx => ?_) (h.ox_mono k c' ho1)
    (h.leak_mono k c' (hs _ (by decide)) (hs _ (by decide)) ho2)
  · refine (h.cpu c).frame (hs _ (by decide) _) (fun hc => ?_) (hs _ (by decide))
      (fun _ => ⟨hs _ (by decide), hs _ (by decide), hs _ (by decide)⟩)
      (fun _ => ⟨hs _ (by decide) _, hs _ (by decide) _, hs _ (by decide) _⟩)
    exfalso
    have o1 : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
      rcases hc with hc | ⟨hc, ho⟩
      · exact (h.cpu c).holdsH hc
      · exact (h.cpu c).holdsT hc ho
    have l1 : (s.cpu c).l "l" = 0 := by
      rcases hc with hc | ⟨hc, _⟩
      · exact (h.cpu c).lp (Or.inr hc)
      · exact (h.cpu c).lp (Or.inl (by unfold testP at hc; unfold lpP; omega))
    rw [l1] at o1; rw [hl] at hfree; omega
  · rw [hV x hx, hs _ (by decide), hs _ (by decide),
      countBelow_congr 3 (fun i _ => hs "mroot" (by decide) i), countBelow_congr 3 (fun i _ => hs "mcov" (by decide) i)]

/-- A release. -/
theorem Inv.rel {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") 0) c')
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (ho1 : own c' → own (s.cpu k) ∧ c'.l "m" = (s.cpu k).l "m")
    (ho2 : own (s.cpu k) → own c' ∧ c'.l "m" = (s.cpu k).l "m") :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") 0, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "owner" → ∀ i, (s.g.set "owner" ((s.cpu k).l "l") 0) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.gen k c' _ hid hk (fun c hck => ?_)
    (h.tab.frame (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)))
    (fun x hx => ?_) (h.ox_mono k c' ho1)
    (h.leak_mono k c' (hs _ (by decide)) (hs _ (by decide)) ho2)
  · refine (h.cpu c).frame (hs _ (by decide) _) (fun hc => ?_) (hs _ (by decide))
      (fun _ => ⟨hs _ (by decide), hs _ (by decide), hs _ (by decide)⟩)
      (fun _ => ⟨hs _ (by decide) _, hs _ (by decide) _, hs _ (by decide) _⟩)
    exact absurd (mutex h c k hc (Or.inl hh)) hck
  · rw [hV x hx, hs _ (by decide), hs _ (by decide),
      countBelow_congr 3 (fun i _ => hs "mroot" (by decide) i), countBelow_congr 3 (fun i _ => hs "mcov" (by decide) i)]

/-- A holder's exchange of a record's word or of a flag: no other CPU
is in a section, and no other owner's record is the one written. -/
theorem Inv.tabw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (i u : Nat)
    (hw : w = "mroot" ∨ w = "mcov" ∨ w = "vcovd")
    (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc)
    (hi : w = "vcovd" ∨ (own (s.cpu k) ∧ i = (s.cpu k).l "m") ∨ s.g "mroot" i ≠ 0)
    (hk : CpuOK (s.g.set w i u) c')
    (htab : Tab (s.g.set w i u))
    (heq : ∀ x, 1 ≤ x →
      (heldV (s.cpu k)).count x + countBelow s.g "mroot" x 3 + countBelow s.g "mcov" x 3 =
      (heldV c').count x + countBelow (s.g.set w i u) "mroot" x 3 + countBelow (s.g.set w i u) "mcov" x 3)
    (hox : ∀ c, c ≠ k → own c' → own (s.cpu c) → c'.l "m" ≠ (s.cpu c).l "m")
    (hlk : ∀ m, s.g "mstate" m ≠ 0 → (s.g.set w i u) "mroot" m = 0 →
      (own c' ∧ c'.l "m" = m) ∨ ∃ c, c ≠ k ∧ own (s.cpu c) ∧ (s.cpu c).l "m" = m) :
    Inv { g := s.g.set w i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ w → ∀ j, (s.g.set w i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  have n1 : "current" ≠ w := by rcases hw with rfl | rfl | rfl <;> decide
  have n2 : "owner" ≠ w := by rcases hw with rfl | rfl | rfl <;> decide
  have n3 : "vmnt" ≠ w := by rcases hw with rfl | rfl | rfl <;> decide
  have n4 : "mstate" ≠ w := by rcases hw with rfl | rfl | rfl <;> decide
  have n5 : "vcnt" ≠ w := by rcases hw with rfl | rfl | rfl <;> decide
  have n6 : "ext" ≠ w := by rcases hw with rfl | rfl | rfl <;> decide
  refine h.gen k c' _ hid hk (fun c hck => ?_) htab (fun x hx => ?_) hox
    (fun m hm => hlk m (by rw [← hs _ n4 m]; exact hm))
  · refine (h.cpu c).frame (hs _ n1 _) (fun _ => hs _ n2 _) (hs _ n3)
      (fun hc => absurd hc (h.not_held (Or.inl hh) hck)) (fun ho => ⟨hs _ n4 _, ?_, ?_⟩)
    · by_cases e : w = "mroot"
      · subst e
        have hne : (s.cpu c).l "m" ≠ i := by
          rcases hi with hv | ⟨hok, e2⟩ | hr
          · exact absurd hv (by decide)
          · rw [e2]; exact h.ox c k hck ho hok
          · intro e3; rw [← e3] at hr; exact hr ((h.cpu c).ownW ho).2.1
        simp [Store.set_def, hne]
      · exact hs _ (fun e' => e e'.symm) _
    · by_cases e : w = "mcov"
      · subst e
        have hne : (s.cpu c).l "m" ≠ i := by
          rcases hi with hv | ⟨hok, e2⟩ | hr
          · exact absurd hv (by decide)
          · rw [e2]; exact h.ox c k hck ho hok
          · intro e3; rw [← e3] at hr; exact hr ((h.cpu c).ownW ho).2.1
        simp [Store.set_def, hne]
      · exact hs _ (fun e' => e e'.symm) _
  · rw [hs _ n5, hs _ n6]
    have e := heq x hx
    omega

/-- A write of a record's `mstate`: the claim of a free record, or the
free of the CPU's own. -/
theorem Inv.msw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (i u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hi : s.g "mstate" i = 0 ∨ (own (s.cpu k) ∧ i = (s.cpu k).l "m"))
    (hk : CpuOK (s.g.set "mstate" i u) c')
    (hd : u = 0 → s.g "mroot" i = 0 ∧ s.g "mcov" i = 0)
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hox : ∀ c, c ≠ k → own c' → own (s.cpu c) → c'.l "m" ≠ (s.cpu c).l "m")
    (hlk : ∀ m, (s.g.set "mstate" i u) "mstate" m ≠ 0 → s.g "mroot" m = 0 →
      (own c' ∧ c'.l "m" = m) ∨ ∃ c, c ≠ k ∧ own (s.cpu c) ∧ (s.cpu c).l "m" = m) :
    Inv { g := s.g.set "mstate" i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ "mstate" → ∀ j, (s.g.set "mstate" i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  refine h.gen k c' _ hid hk (fun c hck => ?_) ?_ (fun x hx => ?_) hox
    (fun m hm hr => hlk m hm (by rw [← hs "mroot" (by decide) m]; exact hr))
  · refine (h.cpu c).frame (hs _ (by decide) _) (fun _ => hs _ (by decide) _) (hs _ (by decide))
      (fun _ => ⟨hs _ (by decide), hs _ (by decide), hs _ (by decide)⟩)
      (fun ho => ⟨?_, hs _ (by decide) _, hs _ (by decide) _⟩)
    have hne : (s.cpu c).l "m" ≠ i := by
      rcases hi with h0 | ⟨hok, e2⟩
      · intro e3; rw [← e3] at h0; exact ((h.cpu c).ownW ho).1 h0
      · rw [e2]; exact h.ox c k hck ho hok
    simp [Store.set_def, hne]
  · exact
      { z := by rw [hs _ (by decide)]; exact h.tab.z
        dead := fun m hm => by
          rw [hs _ (by decide), hs _ (by decide)]
          by_cases e : m = i
          · subst e
            by_cases hu : u = 0
            · exact hd hu
            · simp [Store.set_def, hu] at hm
          · exact h.tab.dead m (by simpa [Store.set_def, e] using hm)
        cr := fun m => by rw [hs _ (by decide), hs _ (by decide)]; exact h.tab.cr m
        rm := fun m => by rw [hs _ (by decide), hs _ (by decide)]; exact h.tab.rm m
        fl := fun m => by rw [hs _ (by decide), hs _ (by decide)]; exact h.tab.fl m
        uq := fun m1 m2 => by rw [hs _ (by decide), hs _ (by decide)]; exact h.tab.uq m1 m2
        flat := fun m m2 => by rw [hs _ (by decide), hs _ (by decide)]; exact h.tab.flat m m2 }
  · rw [hV x hx, hs _ (by decide), hs _ (by decide),
      countBelow_congr 3 (fun j _ => hs "mroot" (by decide) j), countBelow_congr 3 (fun j _ => hs "mcov" (by decide) j)]

/-- A CPU's store of its own `current` word. -/
theorem Inv.boot {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (u : Nat) (hid : c'.id = (s.cpu k).id)
    (hk : CpuOK (s.g.set "current" (s.cpu k).id u) c')
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (ho1 : own c' → own (s.cpu k) ∧ c'.l "m" = (s.cpu k).l "m")
    (ho2 : own (s.cpu k) → own c' ∧ c'.l "m" = (s.cpu k).l "m") :
    Inv { g := s.g.set "current" (s.cpu k).id u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "current" → ∀ i, (s.g.set "current" (s.cpu k).id u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.gen k c' _ hid hk (fun c hck => ?_)
    (h.tab.frame (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)))
    (fun x hx => ?_) (h.ox_mono k c' ho1)
    (h.leak_mono k c' (hs _ (by decide)) (hs _ (by decide)) ho2)
  · refine (h.cpu c).frame ?_ (fun _ => hs _ (by decide) _) (hs _ (by decide))
      (fun _ => ⟨hs _ (by decide), hs _ (by decide), hs _ (by decide)⟩)
      (fun _ => ⟨hs _ (by decide) _, hs _ (by decide) _, hs _ (by decide) _⟩)
    simp [Store.set_def, id_ne h hck]
  · rw [hV x hx, hs _ (by decide), hs _ (by decide),
      countBelow_congr 3 (fun i _ => hs "mroot" (by decide) i), countBelow_congr 3 (fun i _ => hs "mcov" (by decide) i)]

theorem Inv_init : Inv (init n) := by
  refine ⟨fun _ => rfl, fun c => ?_, ?_, fun x hx => ?_, fun c c' _ ho => ?_, fun m hm => ?_⟩
  · constructor <;> simp [init, heldP, testP, meP, selfP, lpP, own]
  · constructor <;> simp [init]
  · have hx0 : ¬ (0 = x) := by omega
    have e : cpuSum (init n).cpu (fun c => (heldV c).count x) = 0 :=
      cpuSum_eq_zero (fun c => by simp [init, heldV, heldA, heldB, hx0])
    have z1 : countBelow (init n).g "mroot" x 3 = 0 := by simp [countBelow, init, hx0]
    have z2 : countBelow (init n).g "mcov" x 3 = 0 := by simp [countBelow, init, hx0]
    rw [e, z1, z2]; simp [init]
  · simp [init, own] at ho
  · simp [init] at hm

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
             obtain ⟨c_cur, c_me, c_self, c_lp, c_holdsH, c_holdsT, c_h0, c_hvnz, c_e2, c_x3, c_xnz, c_wv, c_wnz,
               c_dv, c_dnz, c_x0, c_mb, c_dnx, c_upx, c_xn, c_d1, c_d2, c_d3, c_u1, c_u2, c_u3, c_m124, c_m6, c_atnz, c_atv,
               c_rnz, c_ownW, c_aV, c_aZ, c_aN, c_aR,
               c_a1, c_a2m, c_a2, c_a3f, c_a3, c_a4t, c_a4, c_a4f, c_a5, c_rv, c_r1, c_r2, c_r3, c_r4, c_cnz,
               c_r5, c_r7, c_rE, c_rZ⟩ := hk))

set_option hygiene false in
/-- The stepping CPU's clauses at the new pc, from those at the old. -/
macro "ecl " hp:ident : tactic =>
  `(tactic| (kfacts
             cut_clauses [$hp:ident, upd_apply, Store.set_def, heldP, testP, meP, selfP, lpP, own,
               Nat.reduceAdd, Nat.reduceMul, String.reduceEq] <;>
               (first | assumption | omega | (by_cases hv : v < 3 <;> simp [hv] <;> omega) |
                 (by_cases hv : v < 2 <;> simp [hv] <;> omega) | (simp_all; done) | (simp_all <;> omega) | skip)))

set_option hygiene false in
/-- The held list's count before against after, `x` introduced: the
store opened, the lists at the numeral pcs, the counts, each in its
own pass (one pass with all three sets does not end). -/
macro "hcore " hp:ident : tactic =>
  `(tactic| (
    (try simp only [Store.set_def, String.reduceEq, true_and, false_and, ite_false]) <;>
    (try simp only [heldV, heldA, heldB, $hp:ident, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and,
      and_true, false_and, and_false, or_false, false_or, or_true, true_or, ite_true, ite_false]) <;>
    (try simp only [upd_apply, String.reduceEq, ite_true, ite_false, List.count_cons, List.count_nil,
      List.count_append, List.nil_append, List.append_nil, List.cons_append, List.singleton_append, beq_iff_eq,
      count_ite, Nat.add_zero, Nat.zero_add]) <;>
      (repeat' split) <;> (first | omega | (subst_vars; omega) | (simp_all; done) | (simp_all <;> omega))))

set_option hygiene false in
/-- The counts balance: the clauses a count's step reads brought in
at the pc (not all of them: the closer's last resort is `simp_all`),
then `hcore`. -/
macro "heq0 " hp:ident : tactic =>
  `(tactic| (intro x hx
             have c_h0 := (h.cpu k).h0
             have c_e2 := (h.cpu k).e2
             have c_x3 := (h.cpu k).x3
             have c_xnz := (h.cpu k).xnz
             have c_wv := (h.cpu k).wv
             have c_wnz := (h.cpu k).wnz
             have c_dv := (h.cpu k).dv
             have c_dnz := (h.cpu k).dnz
             have c_x0 := (h.cpu k).x0
             have c_rnz := (h.cpu k).rnz
             have c_cnz := (h.cpu k).cnz
             have c_rv := (h.cpu k).rv
             have c_rE := (h.cpu k).rE
             have c_rZ := (h.cpu k).rZ
             simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
               true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true,
               true_or] at c_h0 c_e2 c_x3 c_xnz c_wv c_wnz c_dv c_dnz c_x0 c_rnz c_cnz c_rv c_rE c_rZ
             hcore $hp))

set_option hygiene false in
/-- Ownership the same before and after. -/
macro "eown " hp:ident : tactic =>
  `(tactic| (have c_rE := (h.cpu k).rE
             have c_rZ := (h.cpu k).rZ
             simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
               true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true,
               true_or] at c_rE c_rZ
             simp only [own, $hp:ident, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and,
               and_true, false_and, and_false, true_implies, false_implies, implies_true, and_self, or_false,
               false_or, or_true, true_or, ite_true, ite_false, ne_eq, not_false_eq_true, not_true_eq_false] <;>
             (first | assumption | omega | (simp_all; done) | (simp_all <;> omega) | skip)))

set_option hygiene false in
macro "efr" : tactic =>
  `(tactic| first | (intro w i _ _ _; rfl) | (intro w i h1 h2 h3; simp [Store.set_def, h1, h2, h3]; done))

set_option hygiene false in
/-- What is left of a quiet step once the state is explicit. -/
macro "mq " hp:ident : tactic =>
  `(tactic| (refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_ ?_
             · efr
             · ecl $hp
             · heq0 $hp
             · eown $hp
             · eown $hp))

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
               refine Inv.acq h k _ rfl ((h.cpu k).lp (by simp [lpP, heldP, $hp:ident])) hc ?_ ?_ ?_ ?_
               · ecl $hp
               · heq0 $hp
               · eown $hp
               · eown $hp
             · simp only [hc, ite_false]
               mq $hp))

set_option hygiene false in
/-- A release. -/
macro "mrel " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.rel h k _ rfl (by simp [heldP, $hp:ident]) ?_ ?_ ?_ ?_
             · ecl $hp
             · heq0 $hp
             · eown $hp
             · eown $hp))

theorem count_pos_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : 1 ≤ L.count a :=
  List.count_pos_iff.2 h

set_option hygiene false in
/-- A compare-and-swap of a count: both arms quiet. The term is the
exchange's test. -/
macro "mcas " hp:ident c:term : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : $c
             · simp only [hc, ite_true]
               mq $hp
             · simp only [hc, ite_false]
               mq $hp))

set_option hygiene false in
/-- pc 0: a CPU names its thread. -/
macro "mboot " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.boot h k _ _ rfl ?_ ?_ ?_ ?_
             · ecl $hp
             · heq0 $hp
             · eown $hp
             · eown $hp))

set_option hygiene false in
/-- `mloc` with facts brought in first. -/
macro "mlocw " hp:ident t:tactic : tactic =>
  `(tactic| (step_simp $hp prog_eq
             $t
             mq $hp))

set_option hygiene false in
/-- `mbr` with facts brought in first, in each arm, `hc` the arm's. -/
macro "mbrw " hp:ident t:tactic : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;>
             (try (rename_i hc
                   first | (replace hc := of_decide_eq_true hc)
                         | (replace hc := show ¬ _ from fun hx => hc (decide_eq_true hx))
                         | (simp at hc) | skip)) <;>
             ($t:tactic) <;>
             mq $hp))

end Files.Mtabd
