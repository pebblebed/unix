-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir
import model.Cut
import model.Count
import model.Chain
import model.TSO

/-!
# files/tmpfs_dir_inv.lean

The invariant of files/tmpfs_dir.lean's program, the lemmas a step
uses and the closers of files/tmpfs_dir_step.lean's cases.

`Inv` is, of every state:

* `cpu`: each CPU's facts by pc that read no list (`CpuOK`): the
  lock's (who owns it), what a holder has read of a record (which
  stays so until its release: only a holder writes a directory's
  words, a record's or a link count), and what a CPU knows of the
  record it has to itself (`has`: claimed and not yet in the list, or
  taken out of it and not yet freed).
* `dead`: a record the allocator has names no node.
* `eq`: the count's equation: a vnode's count is the references kept
  elsewhere, the records' `node` words naming it, and what the CPUs
  hold (`heldV`).
* `nl`: a node's link count is the records naming it, but in the two
  windows inside a section between the count and the word (`heldN`).
* `ox`: a record in a CPU's hand is in no other's.
* `lst`: there is a list `L` that the directory's head leads through
  `next` to NULL (`LOK`: no record twice, each listed record names a
  node and is not free, no two have one name), and each CPU's place
  in it by pc (`CurOK`): a scan's cursor with every record before it
  of another name, what a scan found, and that a name is not in the
  directory once the scan has passed every record.

The clauses are run on executions by files/tmpfs_dir_sim.py, which
reads the program from files/tmpfs_dir.lean and has the clauses by
hand under the names here.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.TmpfsDir
open Model

variable {n : Nat}

/-! ## Roles by pc -/

/-- The test of an acquire's exchange. -/
abbrev testP (p : Nat) : Prop := p = 58 ∨ p = 94 ∨ p = 149 ∨ p = 198
/-- Inside a section of the name lock, past the exchange's test. -/
abbrev heldP (p : Nat) : Prop :=
  p = 59 ∨ (62 ≤ p ∧ p ≤ 76) ∨ p = 95 ∨ (98 ≤ p ∧ p ≤ 125) ∨ p = 150 ∨ (153 ≤ p ∧ p ≤ 175) ∨
    p = 199 ∨ (202 ≤ p ∧ p ≤ 216)
abbrev meP (p : Nat) : Prop :=
  (55 ≤ p ∧ p ≤ 61) ∨ (91 ≤ p ∧ p ≤ 97) ∨ (146 ≤ p ∧ p ≤ 152) ∨ (195 ≤ p ∧ p ≤ 201)
abbrev selfP (p : Nat) : Prop :=
  (56 ≤ p ∧ p ≤ 61) ∨ (92 ≤ p ∧ p ≤ 97) ∨ (147 ≤ p ∧ p ≤ 152) ∨ (196 ≤ p ∧ p ≤ 201)
abbrev lpP (p : Nat) : Prop :=
  (54 ≤ p ∧ p ≤ 61) ∨ (90 ≤ p ∧ p ≤ 97) ∨ (145 ≤ p ∧ p ≤ 152) ∨ (194 ≤ p ∧ p ≤ 201)

/-- This CPU's thread owns the name lock. -/
def holding (c : Cpu) : Prop := heldP c.pc ∨ (testP c.pc ∧ c.l "old" = 0)

/-- The record `e` is this CPU's: claimed, not yet in the list. -/
def hasE (c : Cpu) : Prop :=
  (c.pc = 85 ∧ c.l "ok" = 0) ∨ (86 ≤ c.pc ∧ c.pc ≤ 123) ∨ ((c.pc = 125 ∨ c.pc = 126) ∧ c.l "x2" ≠ 0) ∨
    c.pc = 127
/-- The record `cur` is this CPU's: out of the list, not yet freed. -/
def hasC (c : Cpu) : Prop :=
  c.pc = 166 ∨ (168 ≤ c.pc ∧ c.pc ≤ 171) ∨
    ((c.pc = 174 ∨ c.pc = 156 ∨ (175 ≤ c.pc ∧ c.pc ≤ 187)) ∧ c.l "nd" ≠ 0) ∨ c.pc = 188

instance (c : Cpu) : Decidable (hasE c) := by unfold hasE; infer_instance
instance (c : Cpu) : Decidable (hasC c) := by unfold hasC; infer_instance

/-- The record a CPU has to itself; 0 for none. -/
def has (c : Cpu) : Nat := if hasE c then c.l "e" else if hasC c then c.l "cur" else 0

/-- Where the record a CPU has names no node: everywhere but between
an insert's store of the word and its link, and between a remove's
unlink and its clearing of the word. -/
def blank (c : Cpu) : Prop :=
  has c ≠ 0 ∧ ¬ (121 ≤ c.pc ∧ c.pc ≤ 123) ∧ c.pc ≠ 166 ∧ c.pc ≠ 168

/-- A vnode_put's hold, from its load at `a` to the exchange that
takes the count down. -/
abbrev putP (c : Cpu) (a : Nat) : Prop :=
  c.pc = a ∨ c.pc = a + 1 ∨ c.pc = a + 3 ∨ c.pc = a + 4 ∨
    ((c.pc = a + 2 ∨ c.pc = a + 5) ∧ c.l "sn" ≠ c.l "ov")

/-- The vnode references a CPU holds, by pc: its hand; one on its way
into the hand or out of it; a lookup's; the reference an insert
answers with and the one it takes for the name until the record's
word has it; a remove's from the record until it is put. A value 0
names no vnode. -/
def heldV (c : Cpu) : List Nat :=
  [c.l "hv"] ++
  (if (c.pc = 9 ∧ c.l "ok" = 0) ∨ c.pc = 10 then [c.l "x"] else []) ++
  (if c.pc = 19 then [c.l "x"] else []) ++
  (if (c.pc = 28 ∧ c.l "ok" = c.l "k") ∨ c.pc = 29 then [c.l "x"] else []) ++
  (if putP c 38 then [c.l "x"] else []) ++
  (if c.pc = 64 ∨ c.pc = 73 ∨ c.pc = 75 ∨ c.pc = 76 ∨ c.pc = 77 then [c.l "x"] else []) ++
  (if (99 ≤ c.pc ∧ c.pc ≤ 127 ∧ c.pc ≠ 108) ∨ putP c 128 then [c.l "x2"] else []) ++
  (if 118 ≤ c.pc ∧ c.pc ≤ 120 then [c.l "x"] else []) ++
  (if (154 ≤ c.pc ∧ c.pc ≤ 176) ∨ putP c 177 then [c.l "nd"] else [])

/-- A link counted whose record's word is not yet stored, or a word
cleared whose link is not yet counted down. -/
def heldN (c : Cpu) : List Nat :=
  (if c.pc = 120 then [c.l "x"] else []) ++
  (if c.pc = 169 ∨ c.pc = 170 then [c.l "nd"] else [])

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur    : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me     : meP c.pc → c.l "me" = c.id
  self   : selfP c.pc → c.l "self" = c.id + 1
  lp     : lpP c.pc ∨ heldP c.pc → c.l "l" = 0
  holdsH : heldP c.pc → g "owner" (c.l "l") = c.id + 1
  holdsT : testP c.pc → c.l "old" = 0 → g "owner" (c.l "l") = c.id + 1
  d0     : (53 ≤ c.pc ∧ c.pc ≤ 76) ∨ (88 ≤ c.pc ∧ c.pc ≤ 125) ∨ (144 ≤ c.pc ∧ c.pc ≤ 175) ∨
             (193 ≤ c.pc ∧ c.pc ≤ 216) → c.l "d" = 0
  h0     : (6 ≤ c.pc ∧ c.pc ≤ 10) ∨ (24 ≤ c.pc ∧ c.pc ≤ 29) ∨ (51 ≤ c.pc ∧ c.pc ≤ 77) → c.l "hv" = 0
  hvnz   : c.pc = 36 ∨ (82 ≤ c.pc ∧ c.pc ≤ 127) → c.l "hv" ≠ 0
  k2     : c.pc = 27 → c.l "k" ≠ 0
  x3     : c.pc = 37 → c.l "x" = c.l "hv"
  xnz    : 37 ≤ c.pc ∧ c.pc ≤ 43 → c.l "x" ≠ 0
  xv     : 89 ≤ c.pc ∧ c.pc ≤ 125 → c.l "x" = c.l "hv"
  e83    : c.pc = 83 → c.l "e" < 3
  eb     : 84 ≤ c.pc ∧ c.pc ≤ 127 → 1 ≤ c.l "e" ∧ c.l "e" ≤ 3
  hasS   : has c ≠ 0 → g "estate" (has c) ≠ 0 ∧ has c ≤ 3
  blankW : blank c → g "enode" (has c) = 0
  lk0    : c.pc = 63 → c.l "x" = 0
  lkK    : c.pc = 66 → c.l "k" = g "ename" (c.l "cur")
  lkY    : c.pc = 67 ∨ c.pc = 68 ∨ c.pc = 71 → g "ename" (c.l "cur") = c.l "nm"
  lkN    : c.pc = 69 ∨ c.pc = 74 → g "ename" (c.l "cur") ≠ c.l "nm"
  lkO    : c.pc = 68 ∨ c.pc = 70 → (c.l "ok" ≠ 0 ∧ g "ename" (c.l "cur") = c.l "nm") ∨
             (c.l "ok" = 0 ∧ g "ename" (c.l "cur") ≠ c.l "nm")
  in0    : c.pc = 99 → c.l "x2" = 0
  inK    : c.pc = 102 → c.l "k" = g "ename" (c.l "cur")
  inY    : c.pc = 103 ∨ c.pc = 104 ∨ c.pc = 107 → g "ename" (c.l "cur") = c.l "nm"
  inN    : c.pc = 105 ∨ c.pc = 110 → g "ename" (c.l "cur") ≠ c.l "nm"
  inO    : c.pc = 104 ∨ c.pc = 106 → (c.l "ok" ≠ 0 ∧ g "ename" (c.l "cur") = c.l "nm") ∨
             (c.l "ok" = 0 ∧ g "ename" (c.l "cur") ≠ c.l "nm")
  inM    : 114 ≤ c.pc ∧ c.pc ≤ 123 → g "ename" (c.l "e") = c.l "nm"
  inC    : c.pc = 119 → c.l "c" = g "nlink" (c.l "x")
  inE    : 121 ≤ c.pc ∧ c.pc ≤ 123 → g "enode" (c.l "e") = c.l "x"
  inH    : c.pc = 122 → c.l "nx" = g "dhead" 0
  inL    : c.pc = 123 → g "enext" (c.l "e") = g "dhead" 0
  rm0    : c.pc = 154 ∨ c.pc = 155 ∨ (157 ≤ c.pc ∧ c.pc ≤ 168) ∨ c.pc = 172 ∨ c.pc = 173 → c.l "nd" = 0
  rmP    : c.pc = 155 → c.l "prev" = 0
  rmK    : c.pc = 158 → c.l "k" = g "ename" (c.l "cur")
  rmY    : c.pc = 159 ∨ c.pc = 160 ∨ (163 ≤ c.pc ∧ c.pc ≤ 165) ∨ c.pc = 167 → g "ename" (c.l "cur") = c.l "nm"
  rmN    : c.pc = 161 ∨ c.pc = 172 ∨ c.pc = 173 → g "ename" (c.l "cur") ≠ c.l "nm"
  rmO    : c.pc = 160 ∨ c.pc = 162 → (c.l "ok" ≠ 0 ∧ g "ename" (c.l "cur") = c.l "nm") ∨
             (c.l "ok" = 0 ∧ g "ename" (c.l "cur") ≠ c.l "nm")
  rmX    : c.pc = 164 ∨ c.pc = 165 ∨ c.pc = 167 → c.l "nx" = g "enext" (c.l "cur")
  rmV    : c.pc = 165 → c.l "prev" = 0
  rmW    : c.pc = 167 → c.l "prev" ≠ 0
  rmU    : c.pc = 166 ∨ c.pc = 168 → g "enode" (c.l "cur") ≠ 0
  rmL    : c.pc = 170 → c.l "c" = g "nlink" (c.l "nd")
  ndnz   : 169 ≤ c.pc ∧ c.pc ≤ 171 → c.l "nd" ≠ 0
  rmZ    : 175 ≤ c.pc ∧ c.pc ≤ 187 → c.l "nd" = 0 → c.l "cur" = 0
  nxN    : 206 ≤ c.pc ∧ c.pc ≤ 211 → c.l "cur" ≠ 0
  lkZ    : (65 ≤ c.pc ∧ c.pc ≤ 71) ∨ c.pc = 74 → c.l "x" = 0
  inZ    : (101 ≤ c.pc ∧ c.pc ≤ 107) ∨ c.pc = 110 ∨ (113 ≤ c.pc ∧ c.pc ≤ 124) → c.l "x2" = 0
  nx0    : c.pc = 203 → c.l "best" = 0
  cnz    : (157 ≤ c.pc ∧ c.pc ≤ 173) ∨ c.pc = 188 → c.l "cur" ≠ 0
  x2nz   : 127 ≤ c.pc ∧ c.pc ≤ 133 → c.l "x2" ≠ 0
  ndp    : 177 ≤ c.pc ∧ c.pc ≤ 182 → c.l "nd" ≠ 0

/-- The successor relation of the directory's list. -/
abbrev Nx (g : Store) (a b : Nat) : Prop := g "enext" a = b

/-- The list's structure. -/
structure LOK (g : Store) (L : List Nat) : Prop where
  ch   : Chain (Nx g) (g "dhead" 0) L
  nd   : L.Nodup
  rng  : ∀ a, a ∈ L → a ≤ 3
  live : ∀ a, a ∈ L → g "enode" a ≠ 0
  st   : ∀ a, a ∈ L → g "estate" a ≠ 0
  uq   : ∀ a, a ∈ L → ∀ b, b ∈ L → g "ename" a = g "ename" b → a = b

/-- A scan's place: the list is what it has passed and what is left
from its cursor, and nothing passed has the name. -/
def Scan (g : Store) (L : List Nat) (cur nm : Nat) : Prop :=
  ∃ pre post, L = pre ++ post ∧ Chain (Nx g) cur post ∧ ∀ a, a ∈ pre → g "ename" a ≠ nm

/-- The same with the record before the cursor. -/
def ScanP (g : Store) (L : List Nat) (cur nm prev : Nat) : Prop :=
  ∃ pre post, L = pre ++ post ∧ Chain (Nx g) cur post ∧ (∀ a, a ∈ pre → g "ename" a ≠ nm) ∧
    ((prev = 0 ∧ pre = []) ∨ pre.getLast? = some prev)

/-- What a scan found: a listed record of the name, naming `x`. -/
def Found (g : Store) (L : List Nat) (cur nm x : Nat) : Prop :=
  cur ∈ L ∧ g "ename" cur = nm ∧ g "enode" cur = x ∧ x ≠ 0

/-- No listed record has the name. -/
def Free (g : Store) (L : List Nat) (nm : Nat) : Prop := ∀ a, a ∈ L → g "ename" a ≠ nm

/-- A CPU's place in the list, by pc. -/
structure CurOK (g : Store) (L : List Nat) (c : Cpu) : Prop where
  hasL : has c ≠ 0 → has c ∉ L
  lkS  : c.pc = 64 ∨ c.pc = 75 →
           (c.l "x" = 0 ∧ Scan g L (c.l "cur") (c.l "nm")) ∨ Found g L (c.l "cur") (c.l "nm") (c.l "x")
  lkC  : (65 ≤ c.pc ∧ c.pc ≤ 70) ∨ c.pc = 74 →
           c.l "x" = 0 ∧ Scan g L (c.l "cur") (c.l "nm") ∧ c.l "cur" ≠ 0
  lkX  : c.pc = 71 → c.l "x" = 0 ∧ c.l "cur" ∈ L
  lkF  : c.pc = 72 ∨ c.pc = 73 → Found g L (c.l "cur") (c.l "nm") (c.l "x")
  lkR  : c.pc = 76 → Found g L (c.l "cur") (c.l "nm") (c.l "x") ∨ (c.l "x" = 0 ∧ Free g L (c.l "nm"))
  inS  : c.pc = 100 ∨ c.pc = 111 →
           (c.l "x2" = 0 ∧ Scan g L (c.l "cur") (c.l "nm")) ∨ Found g L (c.l "cur") (c.l "nm") (c.l "x2")
  inC  : (101 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 110 →
           c.l "x2" = 0 ∧ Scan g L (c.l "cur") (c.l "nm") ∧ c.l "cur" ≠ 0
  inX  : c.pc = 107 → c.l "x2" = 0 ∧ c.l "cur" ∈ L
  inF  : c.pc = 108 ∨ c.pc = 109 → Found g L (c.l "cur") (c.l "nm") (c.l "x2")
  inR  : c.pc = 112 → Found g L (c.l "cur") (c.l "nm") (c.l "x2") ∨ (c.l "x2" = 0 ∧ Free g L (c.l "nm"))
  inA  : 113 ≤ c.pc ∧ c.pc ≤ 123 → c.l "x2" = 0 ∧ Free g L (c.l "nm")
  inD  : c.pc = 124 ∨ c.pc = 125 → c.l "x2" = 0 →
           c.l "e" ∈ L ∧ g "ename" (c.l "e") = c.l "nm" ∧ g "enode" (c.l "e") = c.l "x"
  inB  : c.pc = 125 → c.l "x2" ≠ 0 → Found g L (c.l "cur") (c.l "nm") (c.l "x2")
  rmS  : c.pc = 156 ∨ c.pc = 174 → c.l "nd" = 0 → ScanP g L (c.l "cur") (c.l "nm") (c.l "prev")
  rmC  : (157 ≤ c.pc ∧ c.pc ≤ 165) ∨ c.pc = 167 ∨ c.pc = 172 →
           ScanP g L (c.l "cur") (c.l "nm") (c.l "prev") ∧ c.l "cur" ≠ 0
  rmT  : c.pc = 173 → Scan g L (c.l "cur") (c.l "nm") ∧ c.l "cur" ≠ 0 ∧ c.l "prev" = c.l "cur"
  rmG  : c.pc = 166 ∨ (168 ≤ c.pc ∧ c.pc ≤ 171) ∨ c.pc = 175 ∨ ((c.pc = 174 ∨ c.pc = 156) ∧ c.l "nd" ≠ 0) →
           Free g L (c.l "nm")
  nxC  : 205 ≤ c.pc ∧ c.pc ≤ 212 → c.l "cur" = 0 ∨ c.l "cur" ∈ L
  nxB  : 204 ≤ c.pc ∧ c.pc ≤ 216 → c.l "best" = 0 ∨ c.l "best" ∈ L
  nxU  : c.pc = 214 → c.l "best" ∈ L

structure Inv (s : Sys n) : Prop where
  ids  : ∀ c, (s.cpu c).id = c.val
  cpu  : ∀ c, CpuOK s.g (s.cpu c)
  dead : ∀ e, s.g "estate" e = 0 → s.g "enode" e = 0
  eq   : ∀ x, 1 ≤ x → s.g "vcnt" x = s.g "ext" x + countBelow s.g "enode" x 4 +
           cpuSum s.cpu (fun c => (heldV c).count x)
  nl   : ∀ x, 1 ≤ x → s.g "nlink" x = countBelow s.g "enode" x 4 +
           cpuSum s.cpu (fun c => (heldN c).count x)
  ox   : ∀ c c', c ≠ c' → has (s.cpu c) ≠ 0 → has (s.cpu c) ≠ has (s.cpu c')
  lst  : ∃ L, LOK s.g L ∧ ∀ c, CurOK s.g L (s.cpu c)


/-! ## Lemmas -/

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

/-- A holder is the only one: no other CPU is inside a section. -/
theorem Inv.not_held {s : Sys n} (h : Inv s) {k c : Fin n} (hk : holding (s.cpu k)) (hck : c ≠ k) :
    ¬ heldP (s.cpu c).pc := fun hc => hck (mutex h c k (Or.inl hc) hk)

/-- A CPU's clauses stand when the words they read do. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holding c → g' "owner" (c.l "l") = g "owner" (c.l "l"))
    (hhas : has c ≠ 0 → g' "estate" (has c) = g "estate" (has c) ∧ g' "enode" (has c) = g "enode" (has c))
    (htab : heldP c.pc → (∀ i, g' "ename" i = g "ename" i) ∧ (∀ i, g' "enode" i = g "enode" i) ∧
      (∀ i, g' "enext" i = g "enext" i) ∧ (∀ i, g' "dhead" i = g "dhead" i) ∧
      (∀ i, g' "nlink" i = g "nlink" i)) :
    CpuOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  holdsH := fun hp => by rw [hown (Or.inl hp)]; exact h.holdsH hp
  holdsT := fun hp ho => by rw [hown (Or.inr ⟨hp, ho⟩)]; exact h.holdsT hp ho
  hasS := fun hp => by rw [(hhas hp).1]; exact h.hasS hp
  blankW := fun hp => by rw [(hhas hp.1).2]; exact h.blankW hp
  me := h.me
  self := h.self
  lp := h.lp
  d0 := h.d0
  h0 := h.h0
  hvnz := h.hvnz
  k2 := h.k2
  x3 := h.x3
  xnz := h.xnz
  xv := h.xv
  e83 := h.e83
  eb := h.eb
  lk0 := h.lk0
  in0 := h.in0
  rm0 := h.rm0
  rmP := h.rmP
  rmV := h.rmV
  rmW := h.rmW
  ndnz := h.ndnz
  rmZ := h.rmZ
  nxN := h.nxN
  lkZ := h.lkZ
  inZ := h.inZ
  nx0 := h.nx0
  cnz := h.cnz
  x2nz := h.x2nz
  ndp := h.ndp
  lkK := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.lkK hp
  lkY := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.lkY hp
  lkN := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.lkN hp
  lkO := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.lkO hp
  inK := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.inK hp
  inY := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.inY hp
  inN := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.inN hp
  inO := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.inO hp
  inM := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.inM hp
  inC := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.inC hp
  inE := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.inE hp
  inH := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.inH hp
  inL := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.inL hp
  rmK := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.rmK hp
  rmY := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.rmY hp
  rmN := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.rmN hp
  rmO := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.rmO hp
  rmX := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.rmX hp
  rmU := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.rmU hp
  rmL := fun hp => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := htab (by unfold heldP; omega)
    simp only [e1, e2, e3, e4, e5]; exact h.rmL hp

/-- The list's structure reads the head and its own records' words. -/
theorem LOK.congr {g g' : Store} {L : List Nat} (h : LOK g L) (hd : g' "dhead" 0 = g "dhead" 0)
    (hx : ∀ a, a ∈ L → g' "enext" a = g "enext" a) (hn : ∀ a, a ∈ L → g' "enode" a = g "enode" a)
    (hm : ∀ a, a ∈ L → g' "ename" a = g "ename" a) (hs : ∀ a, a ∈ L → g' "estate" a ≠ 0) : LOK g' L where
  ch := by
    rw [hd]
    exact h.ch.congr_on (fun a ha b => by show g "enext" a = b ↔ g' "enext" a = b; rw [hx a ha])
  nd := h.nd
  rng := h.rng
  live := fun a ha => by rw [hn a ha]; exact h.live a ha
  st := hs
  uq := fun a ha b hb => by rw [hm a ha, hm b hb]; exact h.uq a ha b hb

theorem LOK.ne_zero {g : Store} {L : List Nat} (h : LOK g L) {a : Nat} (ha : a ∈ L) : a ≠ 0 :=
  h.ch.mem_ne_zero ha

theorem Scan.iff {g g' : Store} {L : List Nat} (cur nm : Nat)
    (hx : ∀ a, a ∈ L → g' "enext" a = g "enext" a) (hm : ∀ a, a ∈ L → g' "ename" a = g "ename" a) :
    Scan g' L cur nm ↔ Scan g L cur nm := by
  constructor
  · rintro ⟨pre, post, e, hc, hp⟩
    refine ⟨pre, post, e, hc.congr_on (fun a ha b => ?_), fun a ha => ?_⟩
    · show g' "enext" a = b ↔ g "enext" a = b
      rw [hx a (by rw [e]; exact List.mem_append_right _ ha)]
    · rw [← hm a (by rw [e]; exact List.mem_append_left _ ha)]; exact hp a ha
  · rintro ⟨pre, post, e, hc, hp⟩
    refine ⟨pre, post, e, hc.congr_on (fun a ha b => ?_), fun a ha => ?_⟩
    · show g "enext" a = b ↔ g' "enext" a = b
      rw [hx a (by rw [e]; exact List.mem_append_right _ ha)]
    · rw [hm a (by rw [e]; exact List.mem_append_left _ ha)]; exact hp a ha

theorem ScanP.iff {g g' : Store} {L : List Nat} (cur nm prev : Nat)
    (hx : ∀ a, a ∈ L → g' "enext" a = g "enext" a) (hm : ∀ a, a ∈ L → g' "ename" a = g "ename" a) :
    ScanP g' L cur nm prev ↔ ScanP g L cur nm prev := by
  constructor
  · rintro ⟨pre, post, e, hc, hp, hl⟩
    refine ⟨pre, post, e, hc.congr_on (fun a ha b => ?_), fun a ha => ?_, hl⟩
    · show g' "enext" a = b ↔ g "enext" a = b
      rw [hx a (by rw [e]; exact List.mem_append_right _ ha)]
    · rw [← hm a (by rw [e]; exact List.mem_append_left _ ha)]; exact hp a ha
  · rintro ⟨pre, post, e, hc, hp, hl⟩
    refine ⟨pre, post, e, hc.congr_on (fun a ha b => ?_), fun a ha => ?_, hl⟩
    · show g "enext" a = b ↔ g' "enext" a = b
      rw [hx a (by rw [e]; exact List.mem_append_right _ ha)]
    · rw [hm a (by rw [e]; exact List.mem_append_left _ ha)]; exact hp a ha

theorem Found.iff {g g' : Store} {L : List Nat} (cur nm x : Nat)
    (hn : ∀ a, a ∈ L → g' "enode" a = g "enode" a) (hm : ∀ a, a ∈ L → g' "ename" a = g "ename" a) :
    Found g' L cur nm x ↔ Found g L cur nm x := by
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, by rw [← hm _ a]; exact b, by rw [← hn _ a]; exact c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, by rw [hm _ a]; exact b, by rw [hn _ a]; exact c, d⟩

theorem Free.iff {g g' : Store} {L : List Nat} (nm : Nat)
    (hm : ∀ a, a ∈ L → g' "ename" a = g "ename" a) : Free g' L nm ↔ Free g L nm := by
  constructor
  · intro h a ha; rw [← hm a ha]; exact h a ha
  · intro h a ha; rw [hm a ha]; exact h a ha

/-- A CPU's place in the list stands when the listed records' words
do. -/
theorem CurOK.frame {g g' : Store} {L : List Nat} {c : Cpu} (h : CurOK g L c)
    (hx : ∀ a, a ∈ L → g' "enext" a = g "enext" a) (hn : ∀ a, a ∈ L → g' "enode" a = g "enode" a)
    (hm : ∀ a, a ∈ L → g' "ename" a = g "ename" a) : CurOK g' L c := by
  have e1 : ∀ cur nm, Scan g' L cur nm = Scan g L cur nm := fun cur nm => propext (Scan.iff cur nm hx hm)
  have e2 : ∀ cur nm prev, ScanP g' L cur nm prev = ScanP g L cur nm prev :=
    fun cur nm prev => propext (ScanP.iff cur nm prev hx hm)
  have e3 : ∀ cur nm x, Found g' L cur nm x = Found g L cur nm x :=
    fun cur nm x => propext (Found.iff cur nm x hn hm)
  have e4 : ∀ nm, Free g' L nm = Free g L nm := fun nm => propext (Free.iff nm hm)
  obtain ⟨q_hasL, q_lkS, q_lkC, q_lkX, q_lkF, q_lkR, q_inS, q_inC, q_inX, q_inF, q_inR, q_inA, q_inD, q_inB, q_rmS, q_rmC, q_rmT, q_rmG, q_nxC, q_nxB, q_nxU⟩ := h
  constructor <;> (try simp only [e1, e2, e3, e4]) <;> (first | assumption | skip)
  intro hp hz
  obtain ⟨m, a, b⟩ := q_inD hp hz
  exact ⟨m, by rw [hm _ m]; exact a, by rw [hn _ m]; exact b⟩

/-- A CPU outside every section has no place in the list but that
its record is not in it. -/
theorem CurOK.out {g : Store} {L : List Nat} {c : Cpu} (hp : ¬ heldP c.pc) (hh : has c ≠ 0 → has c ∉ L) :
    CurOK g L c := by
  constructor <;> (first | exact hh | (intro h; exfalso; apply hp; unfold heldP; omega) |
    (intro h _; exfalso; apply hp; unfold heldP; omega))

theorem ids_upd' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) :
    (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- A step of CPU `k` to the record `c'` and the store `g'` keeps the
invariant when each part holds after it. -/
theorem Inv.gen {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hk : CpuOK g' c')
    (hfr : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (hdead : ∀ e, g' "estate" e = 0 → g' "enode" e = 0)
    (heq : ∀ x, 1 ≤ x →
      g' "vcnt" x + (heldV (s.cpu k)).count x + s.g "ext" x + countBelow s.g "enode" x 4 =
      s.g "vcnt" x + (heldV c').count x + g' "ext" x + countBelow g' "enode" x 4)
    (hnl : ∀ x, 1 ≤ x →
      g' "nlink" x + (heldN (s.cpu k)).count x + countBelow s.g "enode" x 4 =
      s.g "nlink" x + (heldN c').count x + countBelow g' "enode" x 4)
    (hox : ∀ c, c ≠ k → has c' ≠ 0 → has (s.cpu c) ≠ 0 → has c' ≠ has (s.cpu c))
    (hlst : ∃ L, LOK g' L ∧ CurOK g' L c' ∧ ∀ c, c ≠ k → CurOK g' L (s.cpu c)) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  ids := ids_upd' h k c' hid
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hk
    · simpa [upd_ne _ _ _ _ hck] using hfr c hck
  dead := hdead
  eq := fun x hx => by
    have e1 := h.eq x hx
    have e2 := heq x hx
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldV c).count x)
    simp only at e3 ⊢
    omega
  nl := fun x hx => by
    have e1 := h.nl x hx
    have e2 := hnl x hx
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldN c).count x)
    simp only at e3 ⊢
    omega
  ox := fun c c₂ hcc h1 => by
    by_cases hc : c = k
    · subst hc; simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hcc)] at h1 ⊢
      by_cases h2 : has (s.cpu c₂) = 0
      · rw [h2]; exact h1
      · exact hox c₂ (Ne.symm hcc) h1 h2
    · by_cases hc2 : c₂ = k
      · subst hc2; simp only [upd_same, upd_ne _ _ _ _ hcc] at h1 ⊢
        by_cases h2 : has c' = 0
        · rw [h2]; exact h1
        · exact fun e => hox c hcc h2 h1 e.symm
      · simp only [upd_ne _ _ _ _ hc, upd_ne _ _ _ _ hc2] at h1 ⊢
        exact h.ox c c₂ hcc h1
  lst := by
    obtain ⟨L, hL, hkc, hoc⟩ := hlst
    refine ⟨L, hL, fun c => ?_⟩
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hkc
    · simpa [upd_ne _ _ _ _ hck] using hoc c hck

/-- `k`'s record is no other's when it is the one it had, or none. -/
theorem Inv.ox_mono {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (ho : has c' = has (s.cpu k) ∨ has c' = 0) :
    ∀ c, c ≠ k → has c' ≠ 0 → has (s.cpu c) ≠ 0 → has c' ≠ has (s.cpu c) := by
  intro c hck h1 _
  rcases ho with e | e
  · rw [e] at h1 ⊢; exact h.ox k c (Ne.symm hck) h1
  · exact absurd e h1

/-- A step that writes no word of the directory, of a record or of a
link count, and no word of another CPU's lock clauses. -/
theorem Inv.side {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, w ≠ "vcnt" → w ≠ "ext" → w ≠ "state" → w ≠ "owner" → w ≠ "current" → g' w i = s.g w i)
    (hoth : ∀ c, c ≠ k → g' "current" (s.cpu c).id = s.g "current" (s.cpu c).id ∧
      (holding (s.cpu c) → g' "owner" ((s.cpu c).l "l") = s.g "owner" ((s.cpu c).l "l")))
    (hk : CpuOK g' c')
    (heq : ∀ x, 1 ≤ x → g' "vcnt" x + (heldV (s.cpu k)).count x + s.g "ext" x =
      s.g "vcnt" x + (heldV c').count x + g' "ext" x)
    (hN : ∀ x, 1 ≤ x → (heldN c').count x = (heldN (s.cpu k)).count x)
    (hhas : has c' = has (s.cpu k) ∨ has c' = 0)
    (hcur : ∀ L, LOK s.g L → CurOK s.g L (s.cpu k) → CurOK s.g L c') :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have w : ∀ w, w ≠ "vcnt" → w ≠ "ext" → w ≠ "state" → w ≠ "owner" → w ≠ "current" → ∀ i, g' w i = s.g w i :=
    fun w a b c d e i => hg w i a b c d e
  have w1 := w "ename" (by decide) (by decide) (by decide) (by decide) (by decide)
  have w2 := w "enode" (by decide) (by decide) (by decide) (by decide) (by decide)
  have w3 := w "enext" (by decide) (by decide) (by decide) (by decide) (by decide)
  have w4 := w "dhead" (by decide) (by decide) (by decide) (by decide) (by decide)
  have w5 := w "nlink" (by decide) (by decide) (by decide) (by decide) (by decide)
  have w6 := w "estate" (by decide) (by decide) (by decide) (by decide) (by decide)
  have cb : ∀ x, countBelow g' "enode" x 4 = countBelow s.g "enode" x 4 :=
    fun x => countBelow_congr 4 (fun i _ => w2 i)
  obtain ⟨L, hL, hC⟩ := h.lst
  refine h.gen k c' g' hid hk (fun c hck => ?_) (fun e he => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (h.ox_mono k c' hhas) ⟨L, ?_, ?_, fun c _ => ?_⟩
  · exact (h.cpu c).frame (hoth c hck).1 (hoth c hck).2 (fun _ => ⟨w6 _, w2 _⟩)
      (fun _ => ⟨w1, w2, w3, w4, w5⟩)
  · rw [w2]; exact h.dead e (by rw [← w6]; exact he)
  · have e := heq x hx; rw [cb]; omega
  · rw [cb, w5, hN x hx]
  · exact hL.congr (w4 0) (fun a _ => w3 a) (fun a _ => w2 a) (fun a _ => w1 a)
      (fun a ha => by rw [w6]; exact hL.st a ha)
  · exact (hcur L hL (hC k)).frame (fun a _ => w3 a) (fun a _ => w2 a) (fun a _ => w1 a)
  · exact (hC c).frame (fun a _ => w3 a) (fun a _ => w2 a) (fun a _ => w1 a)

/-- A step that writes none of the words the clauses read: a local
step, a count's, or one to a word of no clause. -/
theorem Inv.quiet {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, w ≠ "vcnt" → w ≠ "ext" → w ≠ "state" → g' w i = s.g w i)
    (hk : CpuOK s.g c')
    (heq : ∀ x, 1 ≤ x → g' "vcnt" x + (heldV (s.cpu k)).count x + s.g "ext" x =
      s.g "vcnt" x + (heldV c').count x + g' "ext" x)
    (hN : ∀ x, 1 ≤ x → (heldN c').count x = (heldN (s.cpu k)).count x)
    (hhas : has c' = has (s.cpu k) ∨ has c' = 0)
    (hcur : ∀ L, LOK s.g L → CurOK s.g L (s.cpu k) → CurOK s.g L c') :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have w : ∀ w, w ≠ "vcnt" → w ≠ "ext" → w ≠ "state" → ∀ i, g' w i = s.g w i := fun w a b c i => hg w i a b c
  refine h.side k c' g' hid (fun w i a b c _ _ => hg w i a b c)
    (fun c _ => ⟨w _ (by decide) (by decide) (by decide) _, fun _ => w _ (by decide) (by decide) (by decide) _⟩)
    ?_ heq hN hhas hcur
  exact hk.frame (w _ (by decide) (by decide) (by decide) _) (fun _ => w _ (by decide) (by decide) (by decide) _)
    (fun _ => ⟨w _ (by decide) (by decide) (by decide) _, w _ (by decide) (by decide) (by decide) _⟩)
    (fun _ => ⟨w _ (by decide) (by decide) (by decide), w _ (by decide) (by decide) (by decide),
      w _ (by decide) (by decide) (by decide), w _ (by decide) (by decide) (by decide),
      w _ (by decide) (by decide) (by decide)⟩)

/-- What a CPU holds is counted in the vnode's count. -/
theorem Inv.held_pos {s : Sys n} (h : Inv s) (k : Fin n) {x : Nat} (hx : 1 ≤ x)
    (hh : 1 ≤ (heldV (s.cpu k)).count x) : 1 ≤ s.g "vcnt" x := by
  have e1 := h.eq x hx
  have e2 := cpuSum_ge s.cpu (fun c => (heldV c).count x) k
  omega

/-- A vnode a record names is counted. -/
theorem Inv.named_pos {s : Sys n} (h : Inv s) {x a : Nat} (hx : 1 ≤ x) (ha : a < 4)
    (hn : s.g "enode" a = x) : 1 ≤ s.g "vcnt" x := by
  have e1 := h.eq x hx
  have e2 := countBelow_pos s.g "enode" x 4 a ha hn
  omega

/-- An acquire's exchange that finds the lock free. -/
theorem Inv.acq {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hl : (s.cpu k).l "l" = 0)
    (hfree : s.g "owner" ((s.cpu k).l "l") = 0)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) c')
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hN : ∀ x, 1 ≤ x → (heldN c').count x = (heldN (s.cpu k)).count x)
    (hhas : has c' = has (s.cpu k) ∨ has c' = 0)
    (hcur : ∀ L, LOK s.g L → CurOK s.g L (s.cpu k) → CurOK s.g L c') :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self"), cpu := upd s.cpu k c',
          ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "owner" → ∀ i, (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.side k c' _ hid (fun w i _ _ _ d _ => hs w d i) (fun c hck => ⟨hs _ (by decide) _, fun hc => ?_⟩)
    hk (fun x hx => ?_) hN hhas hcur
  · exfalso
    have o1 : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
      rcases hc with hc | ⟨hc, ho⟩
      · exact (h.cpu c).holdsH hc
      · exact (h.cpu c).holdsT hc ho
    have l1 : (s.cpu c).l "l" = 0 := by
      rcases hc with hc | ⟨hc, _⟩
      · exact (h.cpu c).lp (Or.inr hc)
      · exact (h.cpu c).lp (Or.inl (by unfold testP at hc; unfold lpP; omega))
    rw [l1] at o1; rw [hl] at hfree; omega
  · rw [hV x hx, hs _ (by decide), hs _ (by decide)]

/-- A release. -/
theorem Inv.rel {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") 0) c')
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hN : ∀ x, 1 ≤ x → (heldN c').count x = (heldN (s.cpu k)).count x)
    (hhas : has c' = has (s.cpu k) ∨ has c' = 0)
    (hcur : ∀ L, LOK s.g L → CurOK s.g L (s.cpu k) → CurOK s.g L c') :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") 0, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "owner" → ∀ i, (s.g.set "owner" ((s.cpu k).l "l") 0) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.side k c' _ hid (fun w i _ _ _ d _ => hs w d i) (fun c hck => ⟨hs _ (by decide) _, fun hc => ?_⟩)
    hk (fun x hx => ?_) hN hhas hcur
  · exact absurd (mutex h c k hc (Or.inl hh)) hck
  · rw [hV x hx, hs _ (by decide), hs _ (by decide)]

/-- A CPU's store of its own `current` word. -/
theorem Inv.boot {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (u : Nat) (hid : c'.id = (s.cpu k).id)
    (hk : CpuOK (s.g.set "current" (s.cpu k).id u) c')
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hN : ∀ x, 1 ≤ x → (heldN c').count x = (heldN (s.cpu k)).count x)
    (hhas : has c' = has (s.cpu k) ∨ has c' = 0)
    (hcur : ∀ L, LOK s.g L → CurOK s.g L (s.cpu k) → CurOK s.g L c') :
    Inv { g := s.g.set "current" (s.cpu k).id u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "current" → ∀ i, (s.g.set "current" (s.cpu k).id u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.side k c' _ hid (fun w i _ _ _ _ e => hs w e i)
    (fun c hck => ⟨by simp [Store.set_def, id_ne h hck], fun _ => hs _ (by decide) _⟩)
    hk (fun x hx => ?_) hN hhas hcur
  rw [hV x hx, hs _ (by decide), hs _ (by decide)]

theorem Inv_init : Inv (init n) := by
  refine ⟨fun _ => rfl, fun c => ?_, fun e _ => rfl, fun x hx => ?_, fun x hx => ?_, fun c c' _ ho => ?_,
    ⟨[], ?_, fun c => ?_⟩⟩
  · constructor <;> simp [init, heldP, testP, meP, selfP, lpP, has, hasE, hasC, blank]
  · have hx0 : ¬ (0 = x) := by omega
    have e : cpuSum (init n).cpu (fun c => (heldV c).count x) = 0 :=
      cpuSum_eq_zero (fun c => by simp [init, heldV, putP, hx0])
    have z1 : countBelow (init n).g "enode" x 4 = 0 := by simp [countBelow, init, hx0]
    rw [e, z1]; simp [init]
  · have hx0 : ¬ (0 = x) := by omega
    have e : cpuSum (init n).cpu (fun c => (heldN c).count x) = 0 :=
      cpuSum_eq_zero (fun c => by simp [init, heldN])
    have z1 : countBelow (init n).g "enode" x 4 = 0 := by simp [countBelow, init, hx0]
    rw [e, z1]; simp [init]
  · simp [init, has, hasE, hasC] at ho
  · exact ⟨by simpa [init] using Chain.nil, List.nodup_nil, by simp, by simp, by simp, by simp⟩
  · constructor <;> simp [init, has, hasE, hasC]


/-! ## The list's lemmas -/

theorem Scan.start {g : Store} {L : List Nat} (h : LOK g L) (nm : Nat) : Scan g L (g "dhead" 0) nm :=
  ⟨[], L, rfl, h.ch, fun _ ha => absurd ha List.not_mem_nil⟩

theorem ScanP.start {g : Store} {L : List Nat} (h : LOK g L) (nm : Nat) : ScanP g L (g "dhead" 0) nm 0 :=
  ⟨[], L, rfl, h.ch, fun _ ha => absurd ha List.not_mem_nil, Or.inl ⟨rfl, rfl⟩⟩

theorem Scan.mem {g : Store} {L : List Nat} {cur nm : Nat} (h : Scan g L cur nm) (hc : cur ≠ 0) : cur ∈ L := by
  obtain ⟨pre, post, e, hch, _⟩ := h
  rw [e]; exact List.mem_append_right _ (hch.head_mem hc)

theorem Scan.next {g : Store} {L : List Nat} {cur nm : Nat} (h : Scan g L cur nm) (hc : cur ≠ 0)
    (hn : g "ename" cur ≠ nm) : Scan g L (g "enext" cur) nm := by
  obtain ⟨pre, post, e, hch, hp⟩ := h
  obtain ⟨h', L', e', hr, hch'⟩ := hch.uncons hc
  refine ⟨pre ++ [cur], L', by rw [e, e']; simp, ?_, fun a ha => ?_⟩
  · have : g "enext" cur = h' := hr
    rw [this]; exact hch'
  · rcases List.mem_append.1 ha with ha | ha
    · exact hp a ha
    · rw [List.mem_singleton.1 ha]; exact hn

theorem Scan.done {g : Store} {L : List Nat} {nm : Nat} (h : Scan g L 0 nm) : Free g L nm := by
  obtain ⟨pre, post, e, hch, hp⟩ := h
  rw [hch.zero, List.append_nil] at e
  intro a ha; exact hp a (e ▸ ha)

theorem ScanP.scan {g : Store} {L : List Nat} {cur nm prev : Nat} (h : ScanP g L cur nm prev) :
    Scan g L cur nm := by
  obtain ⟨pre, post, e, hch, hp, _⟩ := h
  exact ⟨pre, post, e, hch, hp⟩

/-- The cursor moved on with `prev` the record it stood on. -/
theorem Scan.nextP {g : Store} {L : List Nat} {cur nm : Nat} (h : Scan g L cur nm) (hc : cur ≠ 0)
    (hn : g "ename" cur ≠ nm) : ScanP g L (g "enext" cur) nm cur := by
  obtain ⟨pre, post, e, hch, hp⟩ := h
  obtain ⟨h', L', e', hr, hch'⟩ := hch.uncons hc
  refine ⟨pre ++ [cur], L', by rw [e, e']; simp, ?_, fun a ha => ?_, Or.inr (by simp)⟩
  · have : g "enext" cur = h' := hr
    rw [this]; exact hch'
  · rcases List.mem_append.1 ha with ha | ha
    · exact hp a ha
    · rw [List.mem_singleton.1 ha]; exact hn

/-- What a scan stands on, of the name, is found. -/
theorem Found.of {g : Store} {L : List Nat} {cur nm : Nat} (hL : LOK g L) (hm : cur ∈ L)
    (hn : g "ename" cur = nm) : Found g L cur nm (g "enode" cur) :=
  ⟨hm, hn, rfl, hL.live cur hm⟩

/-- A listed record's successor is a listed record or NULL. -/
theorem LOK.next_cases {g : Store} {L : List Nat} (h : LOK g L) {a : Nat} (ha : a ∈ L) :
    g "enext" a = 0 ∨ g "enext" a ∈ L := by
  have key : ∀ (hd : Nat) (M : List Nat), Chain (Nx g) hd M → a ∈ M → g "enext" a = 0 ∨ g "enext" a ∈ M := by
    intro hd M hc
    induction hc with
    | nil => intro hm; exact absurd hm List.not_mem_nil
    | cons h0 hr hc' ih =>
      intro hm
      rcases List.mem_cons.1 hm with e | hm'
      · subst e
        have e2 : g "enext" a = _ := hr
        rw [e2]
        rcases hc'.head_cases with z | m
        · exact Or.inl z
        · exact Or.inr (List.mem_cons_of_mem _ m)
      · rcases ih hm' with z | m
        · exact Or.inl z
        · exact Or.inr (List.mem_cons_of_mem _ m)
  exact key _ _ h.ch ha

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
             obtain ⟨c_cur, c_me, c_self, c_lp, c_holdsH, c_holdsT, c_d0, c_h0, c_hvnz, c_k2, c_x3, c_xnz, c_xv, c_e83, c_eb, c_hasS, c_blankW, c_lk0, c_lkK, c_lkY, c_lkN, c_lkO, c_in0, c_inK, c_inY, c_inN, c_inO, c_inM, c_inC, c_inE, c_inH, c_inL, c_rm0, c_rmP, c_rmK, c_rmY, c_rmN, c_rmO, c_rmX, c_rmV, c_rmW, c_rmU, c_rmL, c_ndnz, c_rmZ, c_nxN, c_lkZ, c_inZ, c_nx0, c_cnz, c_x2nz, c_ndp⟩ := hk))

set_option hygiene false in
/-- The stepping CPU's clauses at the new pc, from those at the old. -/
macro "ecl " hp:ident : tactic =>
  `(tactic| (kfacts
             cut_clauses [$hp:ident, upd_apply, Store.set_def, heldP, testP, meP, selfP, lpP, has, hasE, hasC,
               blank, Nat.reduceAdd, Nat.reduceMul, String.reduceEq] <;>
               (first | assumption | omega | (by_cases hv : v < 3 <;> simp [hv] <;> omega) |
                 (simp_all; done) | (simp_all <;> omega) | skip)))

set_option hygiene false in
/-- The stepping CPU's place in the list at the new pc, from that at
the old; what is left is the case's own. -/
macro "ecur0 " hp:ident : tactic =>
  `(tactic| (intro L hL hC
             kfacts
             obtain ⟨q_hasL, q_lkS, q_lkC, q_lkX, q_lkF, q_lkR, q_inS, q_inC, q_inX, q_inF, q_inR, q_inA, q_inD, q_inB, q_rmS, q_rmC, q_rmT, q_rmG, q_nxC, q_nxB, q_nxU⟩ := hC
             cut_clauses2 [$hp:ident, upd_apply, has, hasE, hasC, Nat.reduceAdd, Nat.reduceMul,
               String.reduceEq] <;>
               (first | assumption | omega | (intro hm; first | exact q_rmG _ hm | exact q_rmG (by assumption) _ hm) |
                 (simp_all; done) | skip)))

set_option hygiene false in
/-- The held list's count before against after, `x` introduced. -/
macro "hcore " hp:ident : tactic =>
  `(tactic| (
    (try simp only [Store.set_def, String.reduceEq, true_and, false_and, ite_false]) <;>
    (try simp only [heldV, heldN, putP, $hp:ident, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and,
      and_true, false_and, and_false, or_false, false_or, or_true, true_or, ite_true, ite_false, ne_eq,
      not_true_eq_false, not_false_eq_true]) <;>
    (try simp only [upd_apply, String.reduceEq, ite_true, ite_false, List.count_cons, List.count_nil,
      List.count_append, List.nil_append, List.append_nil, List.cons_append, List.singleton_append, beq_iff_eq,
      count_ite, Nat.add_zero, Nat.zero_add]) <;>
      (repeat' split) <;> (first | omega | (subst_vars; omega) | (simp_all; done) | (simp_all <;> omega))))

set_option hygiene false in
/-- The counts balance. -/
macro "heq0 " hp:ident : tactic =>
  `(tactic| (intro x hx
             have c_h0 := (h.cpu k).h0
             have c_hvnz := (h.cpu k).hvnz
             have c_k2 := (h.cpu k).k2
             have c_x3 := (h.cpu k).x3
             have c_xnz := (h.cpu k).xnz
             have c_xv := (h.cpu k).xv
             have c_lk0 := (h.cpu k).lk0
             have c_in0 := (h.cpu k).in0
             have c_rm0 := (h.cpu k).rm0
             have c_ndnz := (h.cpu k).ndnz
             have c_lkZ := (h.cpu k).lkZ
             have c_inZ := (h.cpu k).inZ
             simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
               true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true,
               true_or] at c_h0 c_hvnz c_k2 c_x3 c_xnz c_xv c_lk0 c_in0 c_rm0 c_ndnz c_lkZ c_inZ
             hcore $hp))

set_option hygiene false in
/-- The link windows the same before and after. -/
macro "hn0 " hp:ident : tactic =>
  `(tactic| (intro x hx
             hcore $hp))

set_option hygiene false in
/-- The record in hand the same before and after, or given up. -/
macro "ehas " hp:ident : tactic =>
  `(tactic| (have c_rm0 := (h.cpu k).rm0
             have c_ndnz := (h.cpu k).ndnz
             have c_ndp := (h.cpu k).ndp
             have c_x2nz := (h.cpu k).x2nz
             have c_inZ := (h.cpu k).inZ
             have c_rmZ := (h.cpu k).rmZ
             simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
               true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true,
               true_or] at c_rm0 c_ndnz c_ndp c_x2nz c_inZ c_rmZ
             simp only [has, hasE, hasC, $hp:ident, upd_apply, String.reduceEq, Nat.reduceLeDiff,
               Nat.reduceEqDiff, true_and, and_true, false_and, and_false, true_implies, false_implies,
               implies_true, and_self, or_false, false_or, or_true, true_or, ite_true, ite_false, ne_eq,
               not_false_eq_true, not_true_eq_false, ↓reduceIte] <;>
             (first | (left; rfl) | (right; rfl) | omega | (simp_all; done) | (simp_all <;> omega) | skip)))

set_option hygiene false in
macro "efr" : tactic =>
  `(tactic| first | (intro w i _ _ _; rfl) | (intro w i h1 h2 h3; simp [Store.set_def, h1, h2, h3]; done))

set_option hygiene false in
/-- What is left of a quiet step once the state is explicit. -/
macro "mq " hp:ident : tactic =>
  `(tactic| (refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_
             · efr
             · ecl $hp
             · heq0 $hp
             · hn0 $hp
             · ehas $hp
             · ecur0 $hp))

set_option hygiene false in
/-- A quiet step whose place in the list is the case's own: the
tactic closes what `ecur0` leaves. -/
macro "mqw " hp:ident t:tactic : tactic =>
  `(tactic| (refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_
             · efr
             · ecl $hp
             · heq0 $hp
             · hn0 $hp
             · ehas $hp
             · (ecur0 $hp) <;> ($t:tactic)))

set_option hygiene false in
/-- An instruction that writes no word a clause reads and does not
branch. -/
macro "mloc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             mq $hp))

set_option hygiene false in
macro "mlocw " hp:ident t:tactic : tactic =>
  `(tactic| (step_simp $hp prog_eq
             mqw $hp $t))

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
/-- A branch whose place in the list is the case's own, `hc` the
arm's. -/
macro "mbrw " hp:ident t:tactic : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;>
             (try (rename_i hc
                   first | (replace hc := of_decide_eq_true hc)
                         | (replace hc := show ¬ _ from fun hx => hc (decide_eq_true hx))
                         | (simp at hc) | skip)) <;>
             mqw $hp $t))

set_option hygiene false in
/-- An acquire's exchange. -/
macro "macq " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "owner" ((s.cpu k).l "l") = 0
             · simp only [hc, ite_true]
               refine Inv.acq h k _ rfl ((h.cpu k).lp (by simp [lpP, heldP, $hp:ident])) hc ?_ ?_ ?_ ?_ ?_
               · ecl $hp
               · heq0 $hp
               · hn0 $hp
               · ehas $hp
               · ecur0 $hp
             · simp only [hc, ite_false]
               mq $hp))

set_option hygiene false in
/-- A release; the tactic closes what is left of the place in the
list. -/
macro "mrel " hp:ident t:tactic : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.rel h k _ rfl (by simp [heldP, $hp:ident]) ?_ ?_ ?_ ?_ ?_
             · ecl $hp
             · heq0 $hp
             · hn0 $hp
             · ehas $hp
             · (ecur0 $hp) <;> ($t:tactic)))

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
             refine Inv.boot h k _ _ rfl ?_ ?_ ?_ ?_ ?_
             · ecl $hp
             · heq0 $hp
             · hn0 $hp
             · ehas $hp
             · ecur0 $hp))


/-! ## The stores of a section -/

/-- A CPU's place after the insert's last store. -/
theorem CurOK.at124 {g : Store} {L : List Nat} {c : Cpu} (hp : c.pc = 124)
    (h : c.l "x2" = 0 → c.l "e" ∈ L ∧ g "ename" (c.l "e") = c.l "nm" ∧ g "enode" (c.l "e") = c.l "x") :
    CurOK g L c := by
  constructor
  case hasL => intro hh; exfalso; apply hh; simp [has, hasE, hasC, hp]
  case inD => intro _; exact h
  all_goals (first | (intro hh; exfalso; omega) | (intro hh _; exfalso; omega))

/-- A CPU's place after the remove's unlink. -/
theorem CurOK.atU {g : Store} {L : List Nat} {c : Cpu} (hp : c.pc = 166 ∨ c.pc = 168)
    (h1 : c.l "cur" ∉ L) (h2 : Free g L (c.l "nm")) : CurOK g L c := by
  have hh : has c = c.l "cur" := by rcases hp with hp | hp <;> simp [has, hasE, hasC, hp]
  constructor
  case hasL => intro _; rw [hh]; exact h1
  case rmG => intro _; exact h2
  all_goals (first | (intro hh; exfalso; omega) | (intro hh _; exfalso; omega))


/-- A store off the list: to a word no clause of the list reads, or
to a record that is not listed. -/
theorem LOK.off {g : Store} {L : List Nat} (hL : LOK g L) (w : String) (i u : Nat)
    (hoff : w = "enext" ∨ w = "enode" ∨ w = "ename" ∨ w = "estate" → i ∉ L) (hw : w ≠ "dhead") :
    LOK (g.set w i u) L ∧ ∀ c, CurOK g L c → CurOK (g.set w i u) L c := by
  have pt : ∀ w' a, w' = "enext" ∨ w' = "enode" ∨ w' = "ename" ∨ w' = "estate" → a ∈ L →
      (g.set w i u) w' a = g w' a := by
    intro w' a hw' ha
    simp only [Store.set_def]
    split
    · rename_i hh
      exact absurd (hh.2 ▸ ha) (hoff (hh.1 ▸ hw'))
    · rfl
  refine ⟨hL.congr ?_ (fun a ha => pt _ a (Or.inl rfl) ha) (fun a ha => pt _ a (Or.inr (Or.inl rfl)) ha)
    (fun a ha => pt _ a (Or.inr (Or.inr (Or.inl rfl))) ha)
    (fun a ha => by rw [pt _ a (Or.inr (Or.inr (Or.inr rfl))) ha]; exact hL.st a ha),
    fun c hc => hc.frame (fun a ha => pt _ a (Or.inl rfl) ha) (fun a ha => pt _ a (Or.inr (Or.inl rfl)) ha)
      (fun a ha => pt _ a (Or.inr (Or.inr (Or.inl rfl))) ha)⟩
  simp [Store.set_def, Ne.symm hw]

/-- The insert's last store: the record at the head. -/
theorem LOK.push {g : Store} {L : List Nat} (hL : LOK g L) {e nm : Nat} (he : e ≠ 0) (hb : e ≤ 3)
    (hoff : e ∉ L) (hx : g "enext" e = g "dhead" 0) (hn : g "enode" e ≠ 0) (hs : g "estate" e ≠ 0)
    (hm : g "ename" e = nm) (hf : Free g L nm) : LOK (g.set "dhead" 0 e) (e :: L) := by
  have pt : ∀ w' a, w' ≠ "dhead" → (g.set "dhead" 0 e) w' a = g w' a := fun w' a hw' => by
    simp [Store.set_def, hw']
  refine ⟨?_, List.nodup_cons.2 ⟨hoff, hL.nd⟩, ?_, ?_, ?_, ?_⟩
  · have e1 : (g.set "dhead" 0 e) "dhead" 0 = e := by simp [Store.set_def]
    rw [e1]
    refine .cons he (show (g.set "dhead" 0 e) "enext" e = g "dhead" 0 by rw [pt _ _ (by decide)]; exact hx) ?_
    exact hL.ch.congr_on (fun a _ b => by
      show g "enext" a = b ↔ (g.set "dhead" 0 e) "enext" a = b
      rw [pt _ _ (by decide)])
  · intro a ha
    rcases List.mem_cons.1 ha with e1 | ha
    · rw [e1]; exact hb
    · exact hL.rng a ha
  · intro a ha
    rw [pt _ _ (by decide)]
    rcases List.mem_cons.1 ha with e1 | ha
    · rw [e1]; exact hn
    · exact hL.live a ha
  · intro a ha
    rw [pt _ _ (by decide)]
    rcases List.mem_cons.1 ha with e1 | ha
    · rw [e1]; exact hs
    · exact hL.st a ha
  · intro a ha b hb'
    rw [pt _ _ (by decide), pt _ _ (by decide)]
    rcases List.mem_cons.1 ha with e1 | ha <;> rcases List.mem_cons.1 hb' with e2 | hb'
    · intro _; rw [e1, e2]
    · intro e3; rw [e1, hm] at e3; exact absurd e3.symm (hf b hb')
    · intro e3; rw [e2, hm] at e3; exact absurd e3 (hf a ha)
    · exact hL.uq a ha b hb'

/-- A chain with the node after `prev` taken out: `R'` is `R` but at
`prev`, whose successor is now the node's. -/
theorem chain_remove {R R' : Nat → Nat → Prop} (hf : ∀ a b b', R a b → R a b' → b = b') {cur nx prev : Nat}
    {post : List Nat} (hr : R cur nx) :
    ∀ (pre : List Nat) (hd : Nat), Chain R hd (pre ++ cur :: post) → (pre ++ cur :: post).Nodup →
      pre.getLast? = some prev → (∀ a, a ≠ prev → ∀ b, R a b ↔ R' a b) → R' prev nx →
      Chain R' hd (pre ++ post)
  | [], _, _, _, hl, _, _ => by simp at hl
  | [p], hd, hc, hnd, hl, hR, hp => by
    simp at hl; subst hl
    cases hc with
    | cons h0 hr1 hc1 =>
      cases hc1 with
      | cons h1 hr2 hc2 =>
        have e := hf _ _ _ hr hr2
        subst e
        have hnd' : ([p] ++ cur :: post).Nodup := hnd
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hnd'
        exact .cons h0 hp (hc2.congr_on (fun a ha b => hR a (fun e => hnd'.1.2 (e ▸ ha)) b))
  | p :: q :: rest, hd, hc, hnd, hl, hR, hp => by
    rw [List.getLast?_cons_cons] at hl
    cases hc with
    | cons h0 hr1 hc1 =>
      have hnd' := List.nodup_cons.1 hnd
      have hpp : p ≠ prev := fun e => hnd'.1 (by
        rw [e]; exact List.mem_append_left _ (mem_of_getLast? hl))
      exact .cons h0 ((hR p hpp _).1 hr1) (chain_remove hf hr (q :: rest) _ hc1 hnd'.2 hl hR hp)

/-- The remove's unlink: the store of the record's successor into the
head, or into the record before it. -/
theorem LOK.unlink {g : Store} {L : List Nat} {cur nm prev : Nat} (hL : LOK g L)
    (hs : ScanP g L cur nm prev) (hc : cur ≠ 0) (hn : g "ename" cur = nm) (w : String) (i : Nat)
    (hwi : (prev = 0 ∧ w = "dhead" ∧ i = 0) ∨ (prev ≠ 0 ∧ w = "enext" ∧ i = prev)) :
    ∃ L', LOK (g.set w i (g "enext" cur)) L' ∧ cur ∉ L' ∧ Free (g.set w i (g "enext" cur)) L' nm ∧
      ∀ a, a ∈ L' → a ∈ L := by
  obtain ⟨pre, post, e, hch, hp, hl⟩ := hs
  obtain ⟨h', post', e', hr, hch'⟩ := hch.uncons hc
  have hx : g "enext" cur = h' := hr
  subst e'
  have hnd : (pre ++ cur :: post').Nodup := e ▸ hL.nd
  have hsub : ∀ a, a ∈ pre ++ post' → a ∈ L := by
    intro a ha; rw [e]
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
  have hcur : cur ∉ pre ++ post' := by
    intro ha
    have := List.nodup_append.1 hnd
    rcases List.mem_append.1 ha with ha | ha
    · exact this.2.2 cur ha cur List.mem_cons_self rfl
    · exact (List.nodup_cons.1 this.2.1).1 ha
  have hcm : cur ∈ L := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
  have pt : ∀ w' a, w' ≠ "dhead" → w' ≠ "enext" → (g.set w i (g "enext" cur)) w' a = g w' a := by
    intro w' a h1 h2
    rcases hwi with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp [Store.set_def, h1, h2]
  have hfree : Free (g.set w i (g "enext" cur)) (pre ++ post') nm := by
    intro a ha
    rw [pt _ _ (by decide) (by decide)]
    intro e3
    exact hcur (hL.uq a (hsub a ha) cur hcm (e3.trans hn.symm) ▸ ha)
  refine ⟨pre ++ post', ⟨?_, ?_, fun a ha => hL.rng a (hsub a ha), fun a ha => ?_, fun a ha => ?_,
    fun a ha b hb => ?_⟩, hcur, hfree, hsub⟩
  · rcases hwi with ⟨hp0, rfl, rfl⟩ | ⟨hp0, rfl, hi⟩
    · have hpre : pre = [] := by
        rcases hl with ⟨_, hl⟩ | hl
        · exact hl
        · exfalso
          have : prev ∈ L := by rw [e]; exact List.mem_append_left _ (mem_of_getLast? hl)
          exact hL.ne_zero this hp0
      subst hpre
      have e1 : (g.set "dhead" 0 (g "enext" cur)) "dhead" 0 = h' := by simp [Store.set_def, hx]
      rw [e1, List.nil_append]
      exact hch'.congr_on (fun a _ b => by
        show g "enext" a = b ↔ (g.set "dhead" 0 (g "enext" cur)) "enext" a = b
        simp [Store.set_def])
    · rw [hi]
      have hl' : pre.getLast? = some prev := by
        rcases hl with ⟨hl, _⟩ | hl
        · exact absurd hl hp0
        · exact hl
      have e1 : (g.set "enext" prev (g "enext" cur)) "dhead" 0 = g "dhead" 0 := by simp [Store.set_def]
      rw [e1]
      refine chain_remove (R := Nx g) (fun a b b' h1 h2 => h1.symm.trans h2) (nx := h') hr pre _
        (e ▸ hL.ch) hnd hl' (fun a ha b => ?_) ?_
      · show g "enext" a = b ↔ (g.set "enext" prev (g "enext" cur)) "enext" a = b
        simp [Store.set_def, ha]
      · show (g.set "enext" prev (g "enext" cur)) "enext" prev = h'
        simp [Store.set_def, hx]
  · have := List.nodup_append.1 hnd
    refine List.nodup_append.2 ⟨this.1, (List.nodup_cons.1 this.2.1).2, fun a ha b hb => ?_⟩
    exact this.2.2 a ha b (List.mem_cons_of_mem _ hb)
  · rw [pt _ _ (by decide) (by decide)]; exact hL.live a (hsub a ha)
  · rw [pt _ _ (by decide) (by decide)]; exact hL.st a (hsub a ha)
  · rw [pt _ _ (by decide) (by decide), pt _ _ (by decide) (by decide)]
    exact hL.uq a (hsub a ha) b (hsub b hb)

/-- A holder's exchange of a word of the directory, of a record or
of a link count: no other CPU is in a section, and a record's node
word written is that of the record in the holder's hand. -/
theorem Inv.dirw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (i u : Nat)
    (hw : w = "ename" ∨ w = "enode" ∨ w = "enext" ∨ w = "dhead" ∨ w = "dnextc" ∨ w = "ecookie" ∨ w = "nlink")
    (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc)
    (hi : w = "enode" → i = has (s.cpu k) ∧ has (s.cpu k) ≠ 0)
    (hk : CpuOK (s.g.set w i u) c')
    (heq : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x + countBelow s.g "enode" x 4 =
      (heldV c').count x + countBelow (s.g.set w i u) "enode" x 4)
    (hnl : ∀ x, 1 ≤ x →
      (s.g.set w i u) "nlink" x + (heldN (s.cpu k)).count x + countBelow s.g "enode" x 4 =
      s.g "nlink" x + (heldN c').count x + countBelow (s.g.set w i u) "enode" x 4)
    (hox : ∀ c, c ≠ k → has c' ≠ 0 → has (s.cpu c) ≠ 0 → has c' ≠ has (s.cpu c))
    (hlst : ∃ L, LOK (s.g.set w i u) L ∧ CurOK (s.g.set w i u) L c' ∧
      ∀ c, c ≠ k → has (s.cpu c) ≠ 0 → has (s.cpu c) ∉ L) :
    Inv { g := s.g.set w i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ w → ∀ j, (s.g.set w i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  have n1 : "current" ≠ w := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have n2 : "owner" ≠ w := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have n3 : "estate" ≠ w := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have n5 : "vcnt" ≠ w := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have n6 : "ext" ≠ w := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨L, hL, hkc, hoc⟩ := hlst
  refine h.gen k c' _ hid hk (fun c hck => ?_) (fun e he => ?_) (fun x hx => ?_) hnl hox
    ⟨L, hL, hkc, fun c hck => CurOK.out (h.not_held (Or.inl hh) hck) (hoc c hck)⟩
  · refine (h.cpu c).frame (hs _ n1 _) (fun _ => hs _ n2 _) (fun ho => ⟨hs _ n3 _, ?_⟩)
      (fun hc => absurd hc (h.not_held (Or.inl hh) hck))
    by_cases e : w = "enode"
    · subst e
      have hne : has (s.cpu c) ≠ i := by
        rw [(hi rfl).1]; exact h.ox c k hck ho
      simp [Store.set_def, hne]
    · exact hs _ (fun e' => e e'.symm) _
  · rw [hs _ n3] at he
    by_cases e : w = "enode"
    · subst e
      by_cases e2 : e = i
      · exfalso
        rw [e2, (hi rfl).1] at he
        exact ((h.cpu k).hasS (hi rfl).2).1 he
      · simp only [Store.set_def, e2, and_false, ite_false]; exact h.dead _ he
    · rw [hs _ (fun e' => e e'.symm)]; exact h.dead _ he
  · rw [hs _ n5, hs _ n6]
    have e := heq x hx
    omega

/-- A write of a record's `estate`: the claim of a free record, or
the free of the CPU's own. -/
theorem Inv.esw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (i u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hi : s.g "estate" i = 0 ∨ (i = has (s.cpu k) ∧ has (s.cpu k) ≠ 0))
    (hk : CpuOK (s.g.set "estate" i u) c')
    (hd : u = 0 → s.g "enode" i = 0)
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hN : ∀ x, 1 ≤ x → (heldN c').count x = (heldN (s.cpu k)).count x)
    (hox : ∀ c, c ≠ k → has c' ≠ 0 → has (s.cpu c) ≠ 0 → has c' ≠ has (s.cpu c))
    (hcur : ∀ L, LOK s.g L → CurOK s.g L (s.cpu k) → CurOK s.g L c') :
    Inv { g := s.g.set "estate" i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ "estate" → ∀ j, (s.g.set "estate" i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  have cb : ∀ x, countBelow (s.g.set "estate" i u) "enode" x 4 = countBelow s.g "enode" x 4 :=
    fun x => countBelow_congr 4 (fun j _ => hs _ (by decide) j)
  obtain ⟨L, hL, hC⟩ := h.lst
  have hiL : i ∉ L := by
    rcases hi with h0 | ⟨e, hne⟩
    · exact fun hm => hL.st i hm h0
    · rw [e]; exact (hC k).hasL hne
  obtain ⟨hL', hfr⟩ := hL.off "estate" i u (fun _ => hiL) (by decide)
  refine h.gen k c' _ hid hk (fun c hck => ?_) (fun e he => ?_) (fun x hx => ?_) (fun x hx => ?_) hox
    ⟨L, hL', hfr _ (hcur L hL (hC k)), fun c _ => hfr _ (hC c)⟩
  · refine (h.cpu c).frame (hs _ (by decide) _) (fun _ => hs _ (by decide) _) (fun ho => ⟨?_, hs _ (by decide) _⟩)
      (fun _ => ⟨hs _ (by decide), hs _ (by decide), hs _ (by decide), hs _ (by decide), hs _ (by decide)⟩)
    have hne : has (s.cpu c) ≠ i := by
      rcases hi with h0 | ⟨e2, hne⟩
      · intro e3; rw [← e3] at h0; exact ((h.cpu c).hasS ho).1 h0
      · rw [e2]; exact h.ox c k hck ho
    simp [Store.set_def, hne]
  · rw [hs _ (by decide)]
    by_cases e2 : e = i
    · subst e2
      by_cases hu : u = 0
      · exact hd hu
      · simp [Store.set_def, hu] at he
    · exact h.dead e (by simpa [Store.set_def, e2] using he)
  · rw [hV x hx, hs _ (by decide), hs _ (by decide), cb]
  · rw [hN x hx, hs _ (by decide), cb]

set_option hygiene false in
/-- The stepping CPU's place in the list over any store, from `hCk`,
its place before. -/
macro "ecurg " hp:ident : tactic =>
  `(tactic| (kfacts
             obtain ⟨q_hasL, q_lkS, q_lkC, q_lkX, q_lkF, q_lkR, q_inS, q_inC, q_inX, q_inF, q_inR, q_inA, q_inD, q_inB, q_rmS, q_rmC, q_rmT, q_rmG, q_nxC, q_nxB, q_nxU⟩ := hCk
             cut_clauses2 [$hp:ident, upd_apply, Store.set_def, has, hasE, hasC, Nat.reduceAdd, Nat.reduceMul,
               String.reduceEq] <;>
               (first | assumption | omega | (intro hm; first | exact q_rmG _ hm | exact q_rmG (by assumption) _ hm) |
                 (simp_all; done) | skip)))

set_option hygiene false in
/-- A count's equation across a section's store, `x` introduced:
the stepping CPU's facts brought in, then `hcore`. -/
macro "hvq " hp:ident : tactic =>
  `(tactic| (
             have c_h0 := (h.cpu k).h0
             have c_hvnz := (h.cpu k).hvnz
             have c_k2 := (h.cpu k).k2
             have c_x3 := (h.cpu k).x3
             have c_xnz := (h.cpu k).xnz
             have c_xv := (h.cpu k).xv
             have c_lk0 := (h.cpu k).lk0
             have c_in0 := (h.cpu k).in0
             have c_rm0 := (h.cpu k).rm0
             have c_ndnz := (h.cpu k).ndnz
             have c_lkZ := (h.cpu k).lkZ
             have c_inZ := (h.cpu k).inZ
             simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
               true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true,
               true_or] at c_h0 c_hvnz c_k2 c_x3 c_xnz c_xv c_lk0 c_in0 c_rm0 c_ndnz c_lkZ c_inZ
             hcore $hp))

end Files.TmpfsDir
