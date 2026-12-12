-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_pages
import model.Cut
import model.Count
import model.TSO

/-!
# files/tmpfs_pages_inv.lean

The invariant of files/tmpfs_pages.lean's program, the lemmas a step
uses and the closers of files/tmpfs_pages_step.lean's cases.

`Inv` is, of every state:

* `cpu`: each CPU's facts by pc (`CpuOK`): the lock's; what a holder
  has read of its node's index (which stays so until its release:
  only the holder of a node's lock writes the node's root word or a
  slot of a frame of its index); what the CPU that frees a detached
  index knows of it (the slots it has passed are cleared).
* `fb`, `eq`: a frame has one referrer: its allocator's word is 0 or
  1, and is the root words naming it, the slots naming it and what
  the CPUs have in their hands (`heldF`). So no frame is in two
  slots, two indexes or two hands.
* `k1`, `k2`, `kz`, `kb`: the kinds along an index: a root word names
  a root; a root's slot names a leaf and a leaf's a page; a slot that
  is set is a slot of a root or a leaf, so a page's frame and a free
  frame have none set; a frame with a kind is taken.
* `ch`, `lm`: the mount's charge is the pages (the frames of kind 3)
  and the charges in flight (`chg`). With the free room and the
  capacity temporarily held by each CPU, it equals the current limit.

`ctl g c f`: CPU `c` controls frame `f`: it has it in its hand, or
it holds the lock of the node whose index's root, or a leaf of whose
index, `f` is. Two CPUs control no frame in common (`ctl_apart`),
which is what keeps a CPU's facts about a frame's slots across the
others' steps.

The clauses are run on executions by files/tmpfs_pages_sim.py, which
reads the program from files/tmpfs_pages.lean and has the clauses by
hand under the names here.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.TmpfsPages
open Model

variable {n : Nat}

/-! ## Roles by pc -/

/-- The test of an acquire's exchange. -/
abbrev testP (p : Nat) : Prop := p = 15 ∨ p = 37 ∨ p = 140
/-- Inside a section of a node's lock, past the exchange's test. -/
abbrev heldP (p : Nat) : Prop :=
  p = 16 ∨ (19 ≤ p ∧ p ≤ 29) ∨ p = 38 ∨ (41 ≤ p ∧ p ≤ 133) ∨ p = 141 ∨ (144 ≤ p ∧ p ≤ 247)
abbrev meP (p : Nat) : Prop := (12 ≤ p ∧ p ≤ 18) ∨ (34 ≤ p ∧ p ≤ 40) ∨ (137 ≤ p ∧ p ≤ 143)
abbrev selfP (p : Nat) : Prop := (13 ≤ p ∧ p ≤ 18) ∨ (35 ≤ p ∧ p ≤ 40) ∨ (138 ≤ p ∧ p ≤ 143)
abbrev lpP (p : Nat) : Prop := (11 ≤ p ∧ p ≤ 18) ∨ (33 ≤ p ∧ p ≤ 40) ∨ (136 ≤ p ∧ p ≤ 143)

/-- This CPU's thread owns its node's lock. -/
def holding (c : Cpu) : Prop := heldP c.pc ∨ (testP c.pc ∧ c.l "old" = 0)

/-- The frames a CPU has in its hand: taken and not yet in a slot or
a root word, or taken out of one and not yet freed. -/
def heldF (c : Cpu) : List Nat :=
  (if (c.pc = 48 ∧ c.l "ok" = 0) ∨ c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 52 ∨ c.pc = 55 ∨ c.pc = 56 ∨
      c.pc = 148 ∨ c.pc = 149 ∨ (244 ≤ c.pc ∧ c.pc ≤ 278) then [c.l "rt"] else []) ++
  (if (c.pc = 64 ∧ c.l "ok" = 0) ∨ c.pc = 66 ∨ c.pc = 67 ∨ c.pc = 68 ∨ c.pc = 71 ∨ c.pc = 72 ∨
      c.pc = 237 ∨ (215 ≤ c.pc ∧ c.pc ≤ 235) ∨ (252 ≤ c.pc ∧ c.pc ≤ 272) then [c.l "lf"] else []) ++
  (if (c.pc = 94 ∧ c.l "ok" = 0) ∨ c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 98 ∨ c.pc = 108 ∨ c.pc = 109 ∨
      (196 ≤ c.pc ∧ c.pc ≤ 199) ∨ (220 ≤ c.pc ∧ c.pc ≤ 223) ∨ (256 ≤ c.pc ∧ c.pc ≤ 259)
    then [c.l "f"] else []) ++
  (if 186 ≤ c.pc ∧ c.pc ≤ 243 then [c.l "w"] else [])

/-- A charge's give-back in flight, from its load at `a` to the
exchange that takes the count down. -/
abbrev decP (c : Cpu) (a : Nat) : Prop :=
  c.pc = a ∨ c.pc = a + 1 ∨ c.pc = a + 3 ∨ c.pc = a + 4 ∨
    ((c.pc = a + 2 ∨ c.pc = a + 5) ∧ c.l "c" ≠ c.l "u")

/-- A charge made for a page that is not yet one, or kept for one
that no longer is. -/
def chgP (c : Cpu) : Prop :=
  c.pc = 84 ∨ c.pc = 85 ∨
    ((c.pc = 87 ∨ c.pc = 89 ∨ c.pc = 79) ∧ c.l "ok" ≠ 0) ∨ (c.pc = 90 ∧ c.l "r" = 0) ∨
    (91 ≤ c.pc ∧ c.pc ≤ 98) ∨ c.pc = 108 ∨ decP c 99 ∨
    c.pc = 198 ∨ c.pc = 199 ∨ decP c 200 ∨ c.pc = 222 ∨ c.pc = 223 ∨ decP c 224 ∨
    c.pc = 258 ∨ c.pc = 259 ∨ decP c 260

instance (c : Cpu) : Decidable (chgP c) := by unfold chgP decP; infer_instance

def chg (c : Cpu) : Nat := if chgP c then 1 else 0

/-- A successful decrement, up to and including the instruction
which gives the unit back to room. -/
abbrev refund (c : Cpu) (a : Nat) : Prop :=
  ((c.pc = a + 2 ∨ c.pc = a + 5) ∧ c.l "c" = c.l "u") ∨ c.pc = a + 6

/-- Capacity this CPU has taken out of room but not yet charged,
or owes back to room. The CAS result counts immediately, before
the branch and the assignment to take. -/
def heldRoom (c : Cpu) : Nat :=
  if (c.pc = 82 ∧ c.l "c" = c.l "u") ∨ c.pc = 83 ∨
    refund c 99 ∨ refund c 200 ∨ refund c 224 ∨ refund c 260 then 1
  else if (c.pc = 291 ∧ c.l "seen" = c.l "avail") ∨ c.pc = 292 then c.l "need"
  else if (c.pc = 304 ∧ c.l "seen" = c.l "prior") ∨ c.pc = 305 then
    c.l "take" + c.l "goal" - c.l "prior"
  else if 285 ≤ c.pc ∧ c.pc ≤ 310 then c.l "take"
  else 0

/-- The word of slot `i` of frame `f`. -/
abbrev sl (f i : Nat) : Nat := f * 512 + i

/-- The frame of page (a, b) of node `m`'s index: the root's slot `a`'s
slot `b`. 0 where the node has no root, or the root no leaf there, or
the leaf no page there: frame 0 has no slot set (`Inv.slot_dom`). -/
abbrev pathF (g : Store) (m a b : Nat) : Nat := g "slot" (sl (g "slot" (sl (g "proot" m) a)) b)

/-- Every byte of node `m`'s file at or past `sz` reads zero, by the
ghost: each frame of its index has no byte set (`fdirty` 0), or its
bytes past `fdirty` are zero and the page's offset plus `fdirty` is
at most `sz`. A hole reads zero by files/tmpfs.c's read. -/
def ZPat (g : Store) (m sz : Nat) : Prop :=
  ∀ a b, a < 512 → b < 512 → pathF g m a b ≠ 0 →
    g "fdirty" (pathF g m a b) = 0 ∨ (a * 512 + b) * 4096 + g "fdirty" (pathF g m a b) ≤ sz

/-- The page before `pg`, where node `m` has a frame for it, has no
byte set from `z` on. -/
def PP (g : Store) (m pg z : Nat) : Prop :=
  ∀ a b, a < 512 → b < 512 → a * 512 + b + 1 = pg → pathF g m a b ≠ 0 → g "fdirty" (pathF g m a b) ≤ z

/-- The first leaf slot past the partial leaf: `hi + 1` when the cut
starts inside leaf `hi`, `hi` when it starts at its first page. -/
abbrev cutFrom (c : Cpu) : Nat := if c.l "lo" = 0 then c.l "hi" else c.l "hi" + 1

/-- No page of leaf `hi` of node `m`'s index from `lo` on has a frame. -/
def TailClear (g : Store) (m hi lo : Nat) : Prop := ∀ i, lo ≤ i → i < 512 → pathF g m hi i = 0

/-- No slot of node `m`'s root from `j0` on names a leaf. -/
def RootClear (g : Store) (m j0 : Nat) : Prop := ∀ j, j0 ≤ j → j < 512 → g "slot" (sl (g "proot" m) j) = 0

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur    : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me     : meP c.pc → c.l "me" = c.id
  self   : selfP c.pc → c.l "self" = c.id + 1
  lp     : lpP c.pc ∨ heldP c.pc → c.l "l" = c.l "n"
  holdsH : heldP c.pc → g "owner" (c.l "l") = c.id + 1
  holdsT : testP c.pc → c.l "old" = 0 → g "owner" (c.l "l") = c.id + 1
  n5     : c.pc = 5 → c.l "n" < 2
  nb     : 6 ≤ c.pc → 1 ≤ c.l "n" ∧ c.l "n" ≤ 2
  tf0    : 9 ≤ c.pc → c.l "tf" = 0
  hl     : (21 ≤ c.pc ∧ c.pc ≤ 28) ∨ (42 ≤ c.pc ∧ c.pc ≤ 114) → c.l "hi" < 512 ∧ c.l "lo" < 512
  f1     : c.pc = 22 → c.l "rt" = g "proot" (c.l "n")
  f2     : 23 ≤ c.pc ∧ c.pc ≤ 25 → g "proot" (c.l "n") = c.l "rt" ∧ c.l "rt" ≠ 0
  f3     : c.pc = 24 → c.l "lf" = g "slot" (sl (c.l "rt") (c.l "hi"))
  f4     : c.pc = 25 → g "slot" (sl (c.l "rt") (c.l "hi")) = c.l "lf" ∧ c.l "lf" ≠ 0
  m1     : c.pc = 44 → c.l "rt" = g "proot" (c.l "n")
  m2     : 45 ≤ c.pc ∧ c.pc ≤ 56 → g "proot" (c.l "n") = 0
  m3     : c.pc = 55 ∨ c.pc = 56 → c.l "rt" ≠ 0
  m3k    : c.pc = 56 → g "fkind" (c.l "rt") = 1
  m3s    : c.pc = 55 ∨ c.pc = 56 → ∀ i, i < 512 → g "slot" (sl (c.l "rt") i) = 0
  m4     : c.pc = 57 ∨ c.pc = 58 → c.l "r" = 0 → g "proot" (c.l "n") = c.l "rt" ∧ c.l "rt" ≠ 0
  mE     : c.pc = 54 ∨ c.pc = 70 ∨ c.pc = 107 → c.l "r" ≠ 0
  m5     : (59 ≤ c.pc ∧ c.pc ≤ 72) ∨ (75 ≤ c.pc ∧ c.pc ≤ 110) → g "proot" (c.l "n") = c.l "rt" ∧ c.l "rt" ≠ 0
  m6     : c.pc = 60 → c.l "lf" = g "slot" (sl (c.l "rt") (c.l "hi"))
  m7     : 61 ≤ c.pc ∧ c.pc ≤ 72 → g "slot" (sl (c.l "rt") (c.l "hi")) = 0
  m8     : c.pc = 71 ∨ c.pc = 72 → c.l "lf" ≠ 0
  m8k    : c.pc = 72 → g "fkind" (c.l "lf") = 2
  m8s    : c.pc = 71 ∨ c.pc = 72 → ∀ i, i < 512 → g "slot" (sl (c.l "lf") i) = 0
  m9     : c.pc = 73 ∨ c.pc = 74 → c.l "r" = 0 →
             g "proot" (c.l "n") = c.l "rt" ∧ c.l "rt" ≠ 0 ∧
             g "slot" (sl (c.l "rt") (c.l "hi")) = c.l "lf" ∧ c.l "lf" ≠ 0
  m10    : 75 ≤ c.pc ∧ c.pc ≤ 110 → g "slot" (sl (c.l "rt") (c.l "hi")) = c.l "lf" ∧ c.l "lf" ≠ 0
  m11    : c.pc = 76 → c.l "f" = g "slot" (sl (c.l "lf") (c.l "lo"))
  m12    : 77 ≤ c.pc ∧ c.pc ≤ 109 → g "slot" (sl (c.l "lf") (c.l "lo")) = 0
  m13    : c.pc = 108 ∨ c.pc = 109 → c.l "f" ≠ 0
  m13k   : c.pc = 109 → g "fkind" (c.l "f") = 3
  rz     : (75 ≤ c.pc ∧ c.pc ≤ 78) ∨ (80 ≤ c.pc ∧ c.pc ≤ 87) → c.l "r" = 0
  okz    : (80 ≤ c.pc ∧ c.pc ≤ 83) ∨ c.pc = 86 ∨ c.pc = 88 → c.l "ok" = 0
  ok1    : c.pc = 85 → c.l "ok" ≠ 0
  okr    : c.pc = 79 ∨ c.pc = 87 ∨ c.pc = 89 → c.l "ok" ≠ 0 → c.l "r" = 0
  ul     : c.pc = 81 → 0 < c.l "u"
  reserve : c.pc = 290 → c.l "take" = 0 ∧ c.l "need" ≤ c.l "avail"
  drain   : c.pc = 298 → c.l "take" = 0
  publish : c.pc = 303 → c.l "prior" ≤ c.l "take" + c.l "goal"
  rb     : c.pc = 46 ∨ c.pc = 47 → c.l "rt" ≤ 4
  lb     : c.pc = 62 ∨ c.pc = 63 → c.l "lf" ≤ 4
  pb     : c.pc = 92 ∨ c.pc = 93 → c.l "f" ≤ 4
  z1     : (c.pc = 48 ∧ c.l "ok" = 0) ∨ c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 52 ∨ c.pc = 55 → c.l "rt" ≠ 0 → g "fkind" (c.l "rt") = 0
  z2     : (c.pc = 64 ∧ c.l "ok" = 0) ∨ c.pc = 66 ∨ c.pc = 67 ∨ c.pc = 68 ∨ c.pc = 71 → c.l "lf" ≠ 0 → g "fkind" (c.l "lf") = 0
  z3     : (c.pc = 94 ∧ c.l "ok" = 0) ∨ c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 98 ∨ c.pc = 108 → c.l "f" ≠ 0 → g "fkind" (c.l "f") = 0
  zd     : (c.pc = 94 ∧ c.l "ok" = 0) ∨ c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 98 ∨ c.pc = 108 ∨ c.pc = 109 →
             c.l "f" ≠ 0 → g "fdirty" (c.l "f") = 0
  t6j    : c.pc = 252 → c.l "lf" ≠ 0 → g "fkind" (c.l "lf") = 2
  t11j   : c.pc = 256 → c.l "f" ≠ 0 → g "fkind" (c.l "f") = 3
  dz     : c.pc = 148 ∨ c.pc = 149 → g "proot" (c.l "n") = 0
  hb     : ∀ f, f ∈ heldF c → f ≤ 4
  -- the write: the page tmpfs_page_make found or made, its bytes, the size first
  wa     : (110 ≤ c.pc ∧ c.pc ≤ 114) ∨ c.pc = 116 → c.l "r" = 0 →
             c.l "hi" < 512 ∧ c.l "lo" < 512 ∧ g "proot" (c.l "n") = c.l "rt" ∧ c.l "rt" ≠ 0 ∧
             g "slot" (sl (c.l "rt") (c.l "hi")) = c.l "lf" ∧ c.l "lf" ≠ 0 ∧
             g "slot" (sl (c.l "lf") (c.l "lo")) ≠ 0
  w1     : 117 ≤ c.pc ∧ c.pc ≤ 132 →
             c.l "hi" < 512 ∧ c.l "lo" < 512 ∧ g "proot" (c.l "n") = c.l "rt" ∧ c.l "rt" ≠ 0 ∧
             g "slot" (sl (c.l "rt") (c.l "hi")) = c.l "lf" ∧ c.l "lf" ≠ 0 ∧
             g "slot" (sl (c.l "lf") (c.l "lo")) ≠ 0
  w2     : 118 ≤ c.pc ∧ c.pc ≤ 132 → c.l "f" = g "slot" (sl (c.l "lf") (c.l "lo"))
  w3     : 119 ≤ c.pc ∧ c.pc ≤ 132 → c.l "in" < 4096
  w4     : 120 ≤ c.pc ∧ c.pc ≤ 121 → c.l "k" ≤ 4096
  w4b    : c.pc = 121 → 4096 - c.l "in" < c.l "k"
  w4c    : c.pc = 122 → c.l "in" + c.l "k" = 4096
  w5     : 123 ≤ c.pc ∧ c.pc ≤ 132 → c.l "in" + c.l "k" ≤ 4096
  w6     : 124 ≤ c.pc ∧ c.pc ≤ 132 → c.l "e" = (c.l "hi" * 512 + c.l "lo") * 4096 + (c.l "in" + c.l "k")
  w7     : c.pc = 125 → c.l "sz" = g "psize" (c.l "n")
  w8     : c.pc = 126 → c.l "sz" = g "psize" (c.l "n") ∧ c.l "sz" < c.l "e"
  w9     : 127 ≤ c.pc ∧ c.pc ≤ 132 → c.l "e" ≤ g "psize" (c.l "n")
  w10    : c.pc = 129 → c.l "d" = g "fdirty" (c.l "f")
  -- the truncation
  r0     : (145 ≤ c.pc ∧ c.pc ≤ 147) ∨ (150 ≤ c.pc ∧ c.pc ≤ 161) → c.l "rt" = 0
  tlo    : 151 ≤ c.pc ∧ c.pc ≤ 246 → c.l "lo" < 512
  tz     : 152 ≤ c.pc ∧ c.pc ≤ 245 → c.l "z" < 4096
  tpg    : (153 ≤ c.pc ∧ c.pc ≤ 165) ∨ (184 ≤ c.pc ∧ c.pc ≤ 245) → c.l "pg" = c.l "hi" * 512 + c.l "lo"
  tpz    : 156 ≤ c.pc ∧ c.pc ≤ 245 → c.l "pg" = 0 → c.l "z" = 0
  t154   : c.pc = 155 → c.l "z" = 0
  tz0    : c.pc = 157 ∨ c.pc = 158 → c.l "z" = 0
  tzn    : c.pc = 159 → c.l "z" ≠ 0
  tns    : c.pc = 158 ∨ (160 ≤ c.pc ∧ c.pc ≤ 245) →
             (c.l "z" = 0 → c.l "ns" = c.l "pg" * 4096) ∧ (c.l "z" ≠ 0 → c.l "ns" = (c.l "pg" - 1) * 4096 + c.l "z")
  tsz    : c.pc = 161 → c.l "sz" = g "psize" (c.l "n")
  tsh    : 162 ≤ c.pc ∧ c.pc ≤ 244 → c.l "ns" < g "psize" (c.l "n")
  tzz    : 163 ≤ c.pc ∧ c.pc ≤ 183 → c.l "z" ≠ 0
  tph    : 165 ≤ c.pc ∧ c.pc ≤ 183 → c.l "pg" = c.l "ph" * 512 + c.l "pl" ∧ c.l "pl" < 512
  t163   : c.pc = 164 → c.l "ph" = c.l "hi"
  t165   : c.pc = 166 → c.l "hi" = c.l "ph" ∧ c.l "lo" = 0 ∧ c.l "pl" = 0
  t166   : c.pc = 167 → c.l "hi" + 1 = c.l "ph" ∧ c.l "pl" = 0
  t167   : c.pc = 168 → c.l "hi" + 1 = c.l "ph" ∧ c.l "lo" = 511 ∧ c.l "pl" = 0
  t168   : c.pc = 169 → c.l "hi" = c.l "ph" ∧ c.l "lo" = c.l "pl" ∧ c.l "pl" ≠ 0
  tpp    : 170 ≤ c.pc ∧ c.pc ≤ 181 → c.l "hi" * 512 + c.l "lo" + 1 = c.l "pg" ∧ c.l "lo" < 512
  zb     : 171 ≤ c.pc ∧ c.pc ≤ 177 → c.l "hi" < 512
  z171   : c.pc = 172 → c.l "rt" = g "proot" (c.l "n")
  z172   : 173 ≤ c.pc ∧ c.pc ≤ 177 → g "proot" (c.l "n") = c.l "rt" ∧ c.l "rt" ≠ 0
  z173   : c.pc = 174 → c.l "lf" = g "slot" (sl (c.l "rt") (c.l "hi"))
  z174   : 175 ≤ c.pc ∧ c.pc ≤ 177 → g "slot" (sl (c.l "rt") (c.l "hi")) = c.l "lf" ∧ c.l "lf" ≠ 0
  z175   : c.pc = 176 → c.l "f" = g "slot" (sl (c.l "lf") (c.l "lo"))
  z176   : c.pc = 177 → g "slot" (sl (c.l "lf") (c.l "lo")) = c.l "f" ∧ c.l "f" ≠ 0
  t182   : c.pc = 183 → c.l "hi" = c.l "ph"
  zz     : 178 ≤ c.pc ∧ c.pc ≤ 244 → c.l "z" ≠ 0 → PP g (c.l "n") (c.l "pg") (c.l "z")
  -- the cut
  cw0    : c.pc = 186 → c.l "w" = 0
  cb     : 187 ≤ c.pc ∧ c.pc ≤ 242 → c.l "hi" < 512
  c1     : c.pc = 188 → c.l "rt" = g "proot" (c.l "n")
  c2     : 189 ≤ c.pc ∧ c.pc ≤ 241 → g "proot" (c.l "n") = c.l "rt" ∧ c.l "rt" ≠ 0
  c3     : 190 ≤ c.pc ∧ c.pc ≤ 210 → c.l "h" = c.l "hi"
  cwz    : 187 ≤ c.pc ∧ c.pc ≤ 212 → c.l "w" = 0
  pl1    : 191 ≤ c.pc ∧ c.pc ≤ 212 → c.l "lo" ≠ 0
  c3b    : c.pc = 212 → c.l "h" = c.l "hi" + 1
  pl1b   : c.pc = 192 → c.l "lf" = g "slot" (sl (c.l "rt") (c.l "hi"))
  pl1c   : 193 ≤ c.pc ∧ c.pc ≤ 209 → g "slot" (sl (c.l "rt") (c.l "hi")) = c.l "lf" ∧ c.l "lf" ≠ 0
  pl2    : 194 ≤ c.pc ∧ c.pc ≤ 209 → c.l "lo" ≤ c.l "j" ∧ c.l "j" ≤ 512 ∧
             ∀ i, c.l "lo" ≤ i → i < c.l "j" → g "slot" (sl (c.l "lf") i) = 0
  pl3    : c.pc = 195 → c.l "j" < 512
  pl3b   : 196 ≤ c.pc ∧ c.pc ≤ 208 → c.l "j" < 512 ∧ g "slot" (sl (c.l "lf") (c.l "j")) = 0
  pl4j   : c.pc = 196 → c.l "f" ≠ 0 → g "fkind" (c.l "f") = 3
  pl4    : 197 ≤ c.pc ∧ c.pc ≤ 199 → c.l "f" ≠ 0
  pl4k   : c.pc = 197 → g "fkind" (c.l "f") = 3
  pl4z   : c.pc = 198 ∨ c.pc = 199 → g "fkind" (c.l "f") = 0
  pl4d   : c.pc = 199 → g "fdirty" (c.l "f") = 0
  P1     : 210 ≤ c.pc ∧ c.pc ≤ 244 → c.l "lo" ≠ 0 → c.l "hi" < 512 → TailClear g (c.l "n") (c.l "hi") (c.l "lo")
  P2a    : 213 ≤ c.pc ∧ c.pc ≤ 241 → cutFrom c ≤ c.l "h" ∧ c.l "h" ≤ 512 ∧
             ∀ j, cutFrom c ≤ j → j < c.l "h" → g "slot" (sl (c.l "rt") j) = 0
  P2b    : 241 ≤ c.pc ∧ c.pc ≤ 244 → c.l "hi" < 512 → RootClear g (c.l "n") (cutFrom c)
  c4     : c.pc = 214 → c.l "h" < 512
  c5     : 215 ≤ c.pc ∧ c.pc ≤ 239 → c.l "h" < 512 ∧ g "slot" (sl (c.l "rt") (c.l "h")) = 0
  c6j    : c.pc = 215 → c.l "lf" ≠ 0 → g "fkind" (c.l "lf") = 2
  c6     : (216 ≤ c.pc ∧ c.pc ≤ 235) ∨ c.pc = 237 → c.l "lf" ≠ 0
  c6k    : (216 ≤ c.pc ∧ c.pc ≤ 234) ∨ c.pc = 237 → g "fkind" (c.l "lf") = 2
  c6w    : 217 ≤ c.pc ∧ c.pc ≤ 235 → c.l "w" = 0
  c7     : 218 ≤ c.pc ∧ c.pc ≤ 233 → c.l "j" ≤ 512 ∧ ∀ i, i < c.l "j" → g "slot" (sl (c.l "lf") i) = 0
  c7a    : c.pc = 219 → c.l "j" < 512
  c7b    : 220 ≤ c.pc ∧ c.pc ≤ 232 → c.l "j" < 512 ∧ g "slot" (sl (c.l "lf") (c.l "j")) = 0
  c7j    : c.pc = 220 → c.l "f" ≠ 0 → g "fkind" (c.l "f") = 3
  c7c    : 221 ≤ c.pc ∧ c.pc ≤ 223 → c.l "f" ≠ 0
  c7k    : c.pc = 221 → g "fkind" (c.l "f") = 3
  c7z    : c.pc = 222 ∨ c.pc = 223 → g "fkind" (c.l "f") = 0
  c7d    : c.pc = 223 → g "fdirty" (c.l "f") = 0
  c8     : c.pc = 234 ∨ c.pc = 235 → ∀ i, i < 512 → g "slot" (sl (c.l "lf") i) = 0
  c8k    : c.pc = 235 → g "fkind" (c.l "lf") = 1
  c9     : c.pc = 237 → c.l "w" ≠ 0
  wk     : 186 ≤ c.pc ∧ c.pc ≤ 243 → c.l "w" ≠ 0 → g "fkind" (c.l "w") = 1
  ws     : (213 ≤ c.pc ∧ c.pc ≤ 237) ∨ c.pc = 240 → c.l "w" ≠ 0 → ∀ j, c.l "h" ≤ j → j < 512 → g "slot" (sl (c.l "w") j) = 0
  ws2    : c.pc = 238 ∨ c.pc = 239 → c.l "w" ≠ 0 → ∀ j, c.l "h" < j → j < 512 → g "slot" (sl (c.l "w") j) = 0
  zpn    : c.pc = 245 → ZPat g (c.l "n") (c.l "ns")
  -- the free of a detached index
  t1     : 249 ≤ c.pc ∧ c.pc ≤ 278 → c.l "rt" ≠ 0
  t1k    : ((c.pc = 148 ∨ c.pc = 149 ∨ (244 ≤ c.pc ∧ c.pc ≤ 248)) ∧ c.l "rt" ≠ 0) ∨ (249 ≤ c.pc ∧ c.pc ≤ 276) →
             g "fkind" (c.l "rt") = 1
  t2     : 250 ≤ c.pc ∧ c.pc ≤ 275 → c.l "hi" ≤ 512 ∧ ∀ j, j < c.l "hi" → g "slot" (sl (c.l "rt") j) = 0
  t3     : c.pc = 251 → c.l "hi" < 512
  t4     : 252 ≤ c.pc ∧ c.pc ≤ 274 → c.l "hi" < 512 ∧ g "slot" (sl (c.l "rt") (c.l "hi")) = 0
  t5     : 276 ≤ c.pc ∧ c.pc ≤ 278 → ∀ j, j < 512 → g "slot" (sl (c.l "rt") j) = 0
  t6     : 253 ≤ c.pc ∧ c.pc ≤ 272 → c.l "lf" ≠ 0
  t6k    : 253 ≤ c.pc ∧ c.pc ≤ 270 → g "fkind" (c.l "lf") = 2
  t7     : 254 ≤ c.pc ∧ c.pc ≤ 269 → c.l "lo" ≤ 512 ∧ ∀ j, j < c.l "lo" → g "slot" (sl (c.l "lf") j) = 0
  t8     : c.pc = 255 → c.l "lo" < 512
  t9     : 256 ≤ c.pc ∧ c.pc ≤ 268 → c.l "lo" < 512 ∧ g "slot" (sl (c.l "lf") (c.l "lo")) = 0
  t10    : 270 ≤ c.pc ∧ c.pc ≤ 272 → ∀ j, j < 512 → g "slot" (sl (c.l "lf") j) = 0
  t11    : 257 ≤ c.pc ∧ c.pc ≤ 259 → c.l "f" ≠ 0
  t11k   : c.pc = 257 → g "fkind" (c.l "f") = 3
  t12k   : c.pc = 258 ∨ c.pc = 259 → g "fkind" (c.l "f") = 0
  t12d   : c.pc = 259 → g "fdirty" (c.l "f") = 0
  t13k   : c.pc = 271 ∨ c.pc = 272 → g "fkind" (c.l "lf") = 0
  t13d   : c.pc = 272 → g "fdirty" (c.l "lf") = 0
  t14k   : c.pc = 277 ∨ c.pc = 278 → g "fkind" (c.l "rt") = 0
  t14d   : c.pc = 278 → g "fdirty" (c.l "rt") = 0

structure Inv (s : Sys n) : Prop where
  ids  : ∀ c, (s.cpu c).id = c.val
  cpu  : ∀ c, CpuOK s.g (s.cpu c)
  fb   : ∀ f, s.g "fown" f ≤ 1
  kz   : ∀ f, s.g "fkind" f ≠ 0 → s.g "fown" f = 1
  kb   : ∀ f, s.g "fkind" f ≠ 0 → 1 ≤ f ∧ f ≤ 4
  k1   : ∀ m, s.g "proot" m ≠ 0 → s.g "fkind" (s.g "proot" m) = 1
  k2   : ∀ j, s.g "slot" j ≠ 0 →
           (s.g "fkind" (j / 512) = 1 ∧ s.g "fkind" (s.g "slot" j) = 2) ∨
           (s.g "fkind" (j / 512) = 2 ∧ s.g "fkind" (s.g "slot" j) = 3)
  eq   : ∀ f, 1 ≤ f → s.g "fown" f = countBelow s.g "proot" f 3 + countBelow s.g "slot" f 2560 +
           cpuSum s.cpu (fun c => (heldF c).count f)
  ch   : s.g "used" 0 = countBelow s.g "fkind" 3 5 + cpuSum s.cpu chg
  rd   : ∀ m, s.g "proot" m ≠ 0 → m < 3
  lm   : s.g "used" 0 + s.g "room" 0 + cpuSum s.cpu heldRoom = s.g "limit" 0
  fd0  : ∀ f, s.g "fown" f = 0 → s.g "fdirty" f = 0
  fdb  : ∀ f, s.g "fdirty" f ≤ 4096
  zp   : ∀ m, ZPat s.g m (s.g "psize" m)


/-! ## Counting -/

/-- Two words below the bound that hold the value are counted twice. -/
theorem countBelow_two (g : Store) (w : String) (x : Nat) :
    ∀ m j1 j2, j1 < m → j2 < m → j1 ≠ j2 → g w j1 = x → g w j2 = x → 2 ≤ countBelow g w x m
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, j1, j2, h1, h2, hne, e1, e2 => by
    simp only [countBelow]
    by_cases a : j1 = m
    · have t : (if g w m = x then 1 else 0) = 1 := by rw [← a]; simp [e1]
      have := countBelow_pos g w x m j2 (by omega) e2
      omega
    · by_cases b : j2 = m
      · have t : (if g w m = x then 1 else 0) = 1 := by rw [← b]; simp [e2]
        have := countBelow_pos g w x m j1 (by omega) e1
        omega
      · have := countBelow_two g w x m j1 j2 (by omega) (by omega) hne e1 e2
        omega

theorem count_pos_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : 1 ≤ L.count a :=
  List.count_pos_iff.2 h

theorem mem_of_count_pos {a : Nat} {L : List Nat} (h : 1 ≤ L.count a) : a ∈ L :=
  List.count_pos_iff.1 h

/-! ## Lemmas -/

/-- Two holders of one node's lock are one CPU. -/
theorem mutex {s : Sys n} (h : Inv s) (c c' : Fin n) (hc : holding (s.cpu c)) (hc' : holding (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  have o1 : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
    rcases hc with hc | ⟨hc, ho⟩
    · exact (h.cpu c).holdsH hc
    · exact (h.cpu c).holdsT hc ho
  have o2 : s.g "owner" ((s.cpu c').l "l") = (s.cpu c').id + 1 := by
    rcases hc' with hc' | ⟨hc', ho⟩
    · exact (h.cpu c').holdsH hc'
    · exact (h.cpu c').holdsT hc' ho
  rw [hl, o2, h.ids, h.ids] at o1
  exact Fin.ext (by omega)

/-- A slot that is set is a slot of one of the frames. -/
theorem Inv.slot_dom {s : Sys n} (h : Inv s) {j : Nat} (hj : s.g "slot" j ≠ 0) : j < 2560 := by
  have hk : s.g "fkind" (j / 512) ≠ 0 := by
    rcases h.k2 j hj with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] <;> decide
  have := (h.kb _ hk).2
  omega

/-- A frame of no kind, or a page's, has no slot set. -/
theorem Inv.blank_slots {s : Sys n} (h : Inv s) {f : Nat} (hk : s.g "fkind" f = 0 ∨ s.g "fkind" f = 3) :
    ∀ i, i < 512 → s.g "slot" (sl f i) = 0 := by
  intro i hi
  refine Classical.byContradiction (fun e => ?_)
  have e2 : sl f i / 512 = f := by unfold sl; omega
  have := h.k2 _ e
  rw [e2] at this
  omega

/-- A frame in a CPU's hand is taken. -/
theorem Inv.held_fown {s : Sys n} (h : Inv s) {k : Fin n} {f : Nat} (hf : f ≠ 0) (hm : f ∈ heldF (s.cpu k)) :
    s.g "fown" f = 1 := by
  have e := h.eq f (by omega)
  have b := h.fb f
  have p := count_pos_of_mem hm
  have g1 := cpuSum_ge s.cpu (fun c => (heldF c).count f) k
  omega

/-- A frame is in a CPU's hand at most once. -/
theorem Inv.held_once {s : Sys n} (h : Inv s) (k : Fin n) {f : Nat} (hf : f ≠ 0) :
    (heldF (s.cpu k)).count f ≤ 1 := by
  have e := h.eq f (by omega)
  have b := h.fb f
  have g1 := cpuSum_ge s.cpu (fun c => (heldF c).count f) k
  omega

/-- A CPU in a charge's window is counted in the charge. -/
theorem Inv.used_pos {s : Sys n} (h : Inv s) (k : Fin n) (hc : chg (s.cpu k) = 1) : 1 ≤ s.g "used" 0 := by
  have e := h.ch
  have g1 := cpuSum_ge s.cpu chg k
  omega

/-- A frame in a CPU's hand is named by no root word and no slot, and
is in no other hand. -/
theorem Inv.held_only {s : Sys n} (h : Inv s) {k : Fin n} {f : Nat} (hf : f ≠ 0) (hm : f ∈ heldF (s.cpu k)) :
    (∀ m, m < 3 → s.g "proot" m ≠ f) ∧ (∀ j, s.g "slot" j ≠ f) ∧ ∀ c, c ≠ k → f ∉ heldF (s.cpu c) := by
  have e := h.eq f (by omega)
  have b := h.fb f
  have p := count_pos_of_mem hm
  have g1 := cpuSum_ge s.cpu (fun c => (heldF c).count f) k
  refine ⟨fun m hm' e' => ?_, fun j e' => ?_, fun c hck hc => ?_⟩
  · have := countBelow_pos s.g "proot" f 3 m hm' e'
    omega
  · have := countBelow_pos s.g "slot" f 2560 j (h.slot_dom (by rw [e']; exact hf)) e'
    omega
  · have := cpuSum_ge2 s.cpu (fun c => (heldF c).count f) hck
    have := count_pos_of_mem hc
    omega

/-- A frame a root word names is named by no slot and no other root
word, and is in no hand. -/
theorem Inv.root_only {s : Sys n} (h : Inv s) {m f : Nat} (hf : f ≠ 0) (hm : m < 3) (e : s.g "proot" m = f) :
    (∀ m', m' < 3 → m' ≠ m → s.g "proot" m' ≠ f) ∧ (∀ j, s.g "slot" j ≠ f) ∧ ∀ c, f ∉ heldF (s.cpu c) := by
  have e0 := h.eq f (by omega)
  have b := h.fb f
  have p := countBelow_pos s.g "proot" f 3 m hm e
  refine ⟨fun m' hm' hne e' => ?_, fun j e' => ?_, fun c hc => ?_⟩
  · have := countBelow_two s.g "proot" f 3 m' m hm' hm hne e' e
    omega
  · have := countBelow_pos s.g "slot" f 2560 j (h.slot_dom (by rw [e']; exact hf)) e'
    omega
  · have := cpuSum_ge s.cpu (fun c => (heldF c).count f) c
    have := count_pos_of_mem hc
    omega

/-- A frame a slot names is named by no other slot and no root word,
and is in no hand. -/
theorem Inv.slot_only {s : Sys n} (h : Inv s) {j f : Nat} (hf : f ≠ 0) (e : s.g "slot" j = f) :
    (∀ j', j' ≠ j → s.g "slot" j' ≠ f) ∧ (∀ m, m < 3 → s.g "proot" m ≠ f) ∧ ∀ c, f ∉ heldF (s.cpu c) := by
  have e0 := h.eq f (by omega)
  have b := h.fb f
  have hj := h.slot_dom (by rw [e]; exact hf)
  have p := countBelow_pos s.g "slot" f 2560 j hj e
  refine ⟨fun j' hne e' => ?_, fun m hm e' => ?_, fun c hc => ?_⟩
  · have := countBelow_two s.g "slot" f 2560 j' j (h.slot_dom (by rw [e']; exact hf)) hj hne e' e
    omega
  · have := countBelow_pos s.g "proot" f 3 m hm e'
    omega
  · have := cpuSum_ge s.cpu (fun c => (heldF c).count f) c
    have := count_pos_of_mem hc
    omega

/-- CPU `c` controls frame `f`: it has it in its hand, or holds the
lock of the node whose index's root, or a leaf of whose index, it
is. -/
def ctl (g : Store) (c : Cpu) (f : Nat) : Prop :=
  f ∈ heldF c ∨ (heldP c.pc ∧ g "proot" (c.l "n") = f) ∨
    (heldP c.pc ∧ g "proot" (c.l "n") ≠ 0 ∧ ∃ i, i < 512 ∧ g "slot" (sl (g "proot" (c.l "n")) i) = f)

/-- Two holders' nodes have different roots. -/
theorem Inv.roots_apart {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) (hc : heldP (s.cpu c).pc)
    (hk : heldP (s.cpu k).pc) (hz : s.g "proot" ((s.cpu c).l "n") ≠ 0) :
    s.g "proot" ((s.cpu c).l "n") ≠ s.g "proot" ((s.cpu k).l "n") := by
  intro e
  have nc := (h.cpu c).nb (by unfold heldP at hc; omega)
  have nk := (h.cpu k).nb (by unfold heldP at hk; omega)
  by_cases hn : (s.cpu c).l "n" = (s.cpu k).l "n"
  · have lc := (h.cpu c).lp (Or.inr hc)
    have lk := (h.cpu k).lp (Or.inr hk)
    exact hck (mutex h c k (Or.inl hc) (Or.inl hk) (by rw [lc, lk, hn]))
  · exact (h.root_only hz (by omega) e.symm).1 _ (by omega) hn rfl

/-- Two CPUs control no frame in common. -/
theorem Inv.ctl_apart {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) {f : Nat} (hf : f ≠ 0)
    (hc : ctl s.g (s.cpu c) f) (hk : ctl s.g (s.cpu k) f) : False := by
  have nb : ∀ c, heldP (s.cpu c).pc → (s.cpu c).l "n" < 3 := fun c hc => by
    have := (h.cpu c).nb (by unfold heldP at hc; omega); omega
  rcases hc with hc | ⟨pc, ec⟩ | ⟨pc, zc, i, hi, ec⟩ <;> rcases hk with hk | ⟨pk, ek⟩ | ⟨pk, zk, i', hi', ek⟩
  · exact (h.held_only hf hc).2.2 k (Ne.symm hck) hk
  · exact (h.held_only hf hc).1 _ (nb k pk) ek
  · exact (h.held_only hf hc).2.1 _ ek
  · exact (h.held_only hf hk).1 _ (nb c pc) ec
  · exact h.roots_apart hck pc pk (by rw [ec]; exact hf) (ec.trans ek.symm)
  · exact (h.root_only hf (nb c pc) ec).2.1 _ ek
  · exact (h.held_only hf hk).2.1 _ ec
  · exact (h.root_only hf (nb k pk) ek).2.1 _ ec
  · by_cases hj : sl (s.g "proot" ((s.cpu c).l "n")) i = sl (s.g "proot" ((s.cpu k).l "n")) i'
    · apply h.roots_apart hck pc pk zc
      unfold sl at hj; omega
    · exact (h.slot_only hf ek).1 _ hj ec

theorem mem_rt {c : Cpu} (hp : (c.pc = 48 ∧ c.l "ok" = 0) ∨ c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 52 ∨ c.pc = 55 ∨
    c.pc = 56 ∨ c.pc = 148 ∨ c.pc = 149 ∨ (244 ≤ c.pc ∧ c.pc ≤ 278)) : c.l "rt" ∈ heldF c := by
  simp [heldF, hp]

theorem mem_lf {c : Cpu} (hp : (c.pc = 64 ∧ c.l "ok" = 0) ∨ c.pc = 66 ∨ c.pc = 67 ∨ c.pc = 68 ∨ c.pc = 71 ∨
    c.pc = 72 ∨ c.pc = 237 ∨ (215 ≤ c.pc ∧ c.pc ≤ 235) ∨ (252 ≤ c.pc ∧ c.pc ≤ 272)) : c.l "lf" ∈ heldF c := by
  simp [heldF, hp]

theorem mem_f {c : Cpu} (hp : (c.pc = 94 ∧ c.l "ok" = 0) ∨ c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 98 ∨ c.pc = 108 ∨
    c.pc = 109 ∨ (196 ≤ c.pc ∧ c.pc ≤ 199) ∨ (220 ≤ c.pc ∧ c.pc ≤ 223) ∨ (256 ≤ c.pc ∧ c.pc ≤ 259)) :
    c.l "f" ∈ heldF c := by
  simp [heldF, hp]

theorem mem_w {c : Cpu} (hp : 186 ≤ c.pc ∧ c.pc ≤ 243) : c.l "w" ∈ heldF c := by
  simp [heldF, hp]

/-- A slot's word names its frame and index. -/
theorem sl_inj {f i f' i' : Nat} (hi : i < 512) (hi' : i' < 512) (e : sl f i = sl f' i') : f = f' ∧ i = i' := by
  unfold sl at e; omega

/-- CPU `c` holds its node's lock and `f` is the frame of a page of
the node's index: the frames whose ghost `fdirty` a holder writes. -/
def pctl (g : Store) (c : Cpu) (f : Nat) : Prop :=
  heldP c.pc ∧ ∃ a b, a < 512 ∧ b < 512 ∧ pathF g (c.l "n") a b = f

/-- Frame 0 has no slot set. -/
theorem Inv.slot0 {s : Sys n} (h : Inv s) (j : Nat) (hj : j < 512) : s.g "slot" j = 0 :=
  Classical.byContradiction (fun e => by
    have hk : s.g "fkind" (j / 512) ≠ 0 := by
      rcases h.k2 j e with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] <;> decide
    have := (h.kb _ hk).1
    have : j / 512 = 0 := by omega
    omega)

/-- A page's frame: the leaf and the root on its way, each set. -/
theorem Inv.path_links {s : Sys n} (h : Inv s) {m a b : Nat} (ha : a < 512) (hb : b < 512)
    (hz : pathF s.g m a b ≠ 0) :
    s.g "proot" m ≠ 0 ∧ s.g "slot" (sl (s.g "proot" m) a) ≠ 0 := by
  have l1 : s.g "slot" (sl (s.g "proot" m) a) ≠ 0 := fun e => by
    unfold pathF at hz; rw [e] at hz; exact hz (h.slot0 _ (by unfold sl; omega))
  refine ⟨fun e => ?_, l1⟩
  rw [e] at l1; exact l1 (h.slot0 _ (by unfold sl; omega))

/-- Two CPUs' hands and pages share no frame. -/
theorem Inv.dctl_apart {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) {f : Nat} (hf : f ≠ 0)
    (hc : f ∈ heldF (s.cpu c) ∨ pctl s.g (s.cpu c) f) (hk : f ∈ heldF (s.cpu k) ∨ pctl s.g (s.cpu k) f) :
    False := by
  rcases hc with hc | ⟨pc, a, b, ha, hb, ec⟩ <;> rcases hk with hk | ⟨pk, a', b', ha', hb', ek⟩
  · exact (h.held_only hf hc).2.2 k (Ne.symm hck) hk
  · exact (h.held_only hf hc).2.1 _ ek
  · exact (h.held_only hf hk).2.1 _ ec
  · have zc := h.path_links ha hb (by rw [ec]; exact hf)
    have zk := h.path_links ha' hb' (by rw [ek]; exact hf)
    by_cases hj : sl (s.g "slot" (sl (s.g "proot" ((s.cpu c).l "n")) a)) b =
        sl (s.g "slot" (sl (s.g "proot" ((s.cpu k).l "n")) a')) b'
    · have e1 : s.g "slot" (sl (s.g "proot" ((s.cpu c).l "n")) a) =
          s.g "slot" (sl (s.g "proot" ((s.cpu k).l "n")) a') := (sl_inj hb hb' hj).1
      by_cases hj2 : sl (s.g "proot" ((s.cpu c).l "n")) a = sl (s.g "proot" ((s.cpu k).l "n")) a'
      · exact h.roots_apart hck pc pk zc.1 (sl_inj ha ha' hj2).1
      · exact (h.slot_only zc.2 rfl).1 _ (fun e => hj2 e.symm) e1.symm
    · exact (h.slot_only hf ek).1 _ hj ec

/-- A CPU's clauses stand when the words they read do: its lock's,
its node's root word and size under the lock, the slots
and the kind of each frame it controls, frame 0's slots, and the
ghost bytes of the frames in its hand and of its node's pages. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holding c → g' "owner" (c.l "l") = g "owner" (c.l "l"))
    (hroot : heldP c.pc → g' "proot" (c.l "n") = g "proot" (c.l "n"))
    (hctl : ∀ f, f ≠ 0 → ctl g c f →
      (∀ i, i < 512 → g' "slot" (sl f i) = g "slot" (sl f i)) ∧ g' "fkind" f = g "fkind" f)
    (h0s : ∀ j, j < 512 → g' "slot" j = g "slot" j)
    (hz0 : ∀ j, j < 512 → g "slot" j = 0)
    (hsize : heldP c.pc → g' "psize" (c.l "n") = g "psize" (c.l "n"))
    (hdirty : ∀ f, f ≠ 0 → f ∈ heldF c ∨ pctl g c f → g' "fdirty" f = g "fdirty" f) :
    CpuOK g' c := by
  have H : ∀ f, f ≠ 0 → f ∈ heldF c →
      (∀ i, i < 512 → g' "slot" (sl f i) = g "slot" (sl f i)) ∧ g' "fkind" f = g "fkind" f :=
    fun f hf hm => hctl f hf (Or.inl hm)
  have R : heldP c.pc → g "proot" (c.l "n") = c.l "rt" → c.l "rt" ≠ 0 →
      ∀ i, i < 512 → g' "slot" (sl (c.l "rt") i) = g "slot" (sl (c.l "rt") i) :=
    fun hp e hz => (hctl _ hz (Or.inr (Or.inl ⟨hp, e⟩))).1
  have Lf : heldP c.pc → g "proot" (c.l "n") = c.l "rt" → c.l "rt" ≠ 0 → c.l "hi" < 512 →
      g "slot" (sl (c.l "rt") (c.l "hi")) = c.l "lf" → c.l "lf" ≠ 0 →
      ∀ i, i < 512 → g' "slot" (sl (c.l "lf") i) = g "slot" (sl (c.l "lf") i) :=
    fun hp e hz hh e2 hz2 =>
      (hctl _ hz2 (Or.inr (Or.inr ⟨hp, by rw [e]; exact hz, c.l "hi", hh, by rw [e]; exact e2⟩))).1
  have RS : heldP c.pc → ∀ a, a < 512 →
      g' "slot" (sl (g' "proot" (c.l "n")) a) = g "slot" (sl (g "proot" (c.l "n")) a) := fun hp a ha => by
    rw [hroot hp]
    by_cases e : g "proot" (c.l "n") = 0
    · rw [e]; exact h0s _ (by unfold sl; omega)
    · exact (hctl _ e (Or.inr (Or.inl ⟨hp, rfl⟩))).1 a ha
  have PS : heldP c.pc → ∀ a b, a < 512 → b < 512 → pathF g' (c.l "n") a b = pathF g (c.l "n") a b :=
    fun hp a b ha hb => by
      unfold pathF
      rw [RS hp a ha]
      by_cases eL : g "slot" (sl (g "proot" (c.l "n")) a) = 0
      · rw [eL]; exact h0s _ (by unfold sl; omega)
      · have hr : g "proot" (c.l "n") ≠ 0 := fun e => by
          rw [e] at eL; exact eL (hz0 _ (by unfold sl; omega))
        exact (hctl _ eL (Or.inr (Or.inr ⟨hp, hr, a, ha, rfl⟩))).1 b hb
  have PD : heldP c.pc → ∀ a b, a < 512 → b < 512 → pathF g (c.l "n") a b ≠ 0 →
      g' "fdirty" (pathF g (c.l "n") a b) = g "fdirty" (pathF g (c.l "n") a b) :=
    fun hp a b ha hb hz => hdirty _ hz (Or.inr ⟨hp, a, b, ha, hb, rfl⟩)
  have D : ∀ f, f ≠ 0 → f ∈ heldF c → g' "fdirty" f = g "fdirty" f := fun f hf hm => hdirty f hf (Or.inl hm)
  have ZP : heldP c.pc → ∀ sz, ZPat g (c.l "n") sz → ZPat g' (c.l "n") sz := fun hp sz hz a b ha hb hne => by
    rw [PS hp a b ha hb] at hne ⊢
    rw [PD hp a b ha hb hne]
    exact hz a b ha hb hne
  have PPf : heldP c.pc → ∀ pg z, PP g (c.l "n") pg z → PP g' (c.l "n") pg z :=
    fun hp pg z hz a b ha hb e hne => by
      rw [PS hp a b ha hb] at hne ⊢
      rw [PD hp a b ha hb hne]
      exact hz a b ha hb e hne
  exact
  { cur := fun hp => by rw [hcur]; exact h.cur hp
    me := h.me
    self := h.self
    lp := h.lp
    holdsH := fun hp => by rw [hown (Or.inl hp)]; exact h.holdsH hp
    holdsT := fun hp ho => by rw [hown (Or.inr ⟨hp, ho⟩)]; exact h.holdsT hp ho
    n5 := h.n5
    nb := h.nb
    tf0 := h.tf0
    hl := h.hl
    f1 := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.f1 hp
    f2 := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.f2 hp
    f3 := fun hp => by
      have a := h.f2 (by omega)
      rw [R (by unfold heldP; omega) a.1 a.2 _ (h.hl (by omega)).1]; exact h.f3 hp
    f4 := fun hp => by
      have a := h.f2 (by omega)
      rw [R (by unfold heldP; omega) a.1 a.2 _ (h.hl (by omega)).1]; exact h.f4 hp
    m1 := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.m1 hp
    m2 := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.m2 hp
    m3 := h.m3
    m3k := fun hp => by rw [(H _ (h.m3 (Or.inr hp)) (mem_rt (by omega))).2]; exact h.m3k hp
    m3s := fun hp i hi => by
      rw [(H _ (h.m3 hp) (mem_rt (by omega))).1 i hi]; exact h.m3s hp i hi
    m4 := fun hp hr => by rw [hroot (by unfold heldP; omega)]; exact h.m4 hp hr
    mE := h.mE
    m5 := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.m5 hp
    m6 := fun hp => by
      have a := h.m5 (by omega)
      rw [R (by unfold heldP; omega) a.1 a.2 _ (h.hl (by omega)).1]; exact h.m6 hp
    m7 := fun hp => by
      have a := h.m5 (by omega)
      rw [R (by unfold heldP; omega) a.1 a.2 _ (h.hl (by omega)).1]; exact h.m7 hp
    m8 := h.m8
    m8k := fun hp => by rw [(H _ (h.m8 (Or.inr hp)) (mem_lf (by omega))).2]; exact h.m8k hp
    m8s := fun hp i hi => by
      rw [(H _ (h.m8 hp) (mem_lf (by omega))).1 i hi]; exact h.m8s hp i hi
    m9 := fun hp hr => by
      have a := h.m9 hp hr
      rw [hroot (by unfold heldP; omega), R (by unfold heldP; omega) a.1 a.2.1 _ (h.hl (by omega)).1]
      exact a
    m10 := fun hp => by
      have a := h.m5 (by omega)
      rw [R (by unfold heldP; omega) a.1 a.2 _ (h.hl (by omega)).1]; exact h.m10 hp
    m11 := fun hp => by
      have a := h.m5 (by omega)
      have b := h.m10 (by omega)
      have hh := h.hl (by omega)
      rw [Lf (by unfold heldP; omega) a.1 a.2 hh.1 b.1 b.2 _ hh.2]; exact h.m11 hp
    m12 := fun hp => by
      have a := h.m5 (by omega)
      have b := h.m10 (by omega)
      have hh := h.hl (by omega)
      rw [Lf (by unfold heldP; omega) a.1 a.2 hh.1 b.1 b.2 _ hh.2]; exact h.m12 hp
    m13 := h.m13
    m13k := fun hp => by rw [(H _ (h.m13 (Or.inr hp)) (mem_f (by omega))).2]; exact h.m13k hp
    rz := h.rz
    okz := h.okz
    ok1 := h.ok1
    okr := h.okr
    ul := h.ul
    reserve := h.reserve
    drain := h.drain
    publish := h.publish
    rb := h.rb
    lb := h.lb
    pb := h.pb
    z1 := fun hp hz => by rw [(H _ hz (mem_rt (by omega))).2]; exact h.z1 hp hz
    z2 := fun hp hz => by rw [(H _ hz (mem_lf (by omega))).2]; exact h.z2 hp hz
    z3 := fun hp hz => by rw [(H _ hz (mem_f (by omega))).2]; exact h.z3 hp hz
    zd := fun hp hz => by rw [D _ hz (mem_f (by omega))]; exact h.zd hp hz
    t6j := fun hp hz => by rw [(H _ hz (mem_lf (by omega))).2]; exact h.t6j hp hz
    t11j := fun hp hz => by rw [(H _ hz (mem_f (by omega))).2]; exact h.t11j hp hz
    dz := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.dz hp
    hb := h.hb
    wa := fun hp hr => by
      have a := h.wa hp hr
      have hP : heldP c.pc := by unfold heldP; omega
      rw [hroot hP, R hP a.2.2.1 a.2.2.2.1 _ a.1,
        Lf hP a.2.2.1 a.2.2.2.1 a.1 a.2.2.2.2.1 a.2.2.2.2.2.1 _ a.2.1]
      exact a
    w1 := fun hp => by
      have a := h.w1 hp
      have hP : heldP c.pc := by unfold heldP; omega
      rw [hroot hP, R hP a.2.2.1 a.2.2.2.1 _ a.1,
        Lf hP a.2.2.1 a.2.2.2.1 a.1 a.2.2.2.2.1 a.2.2.2.2.2.1 _ a.2.1]
      exact a
    w2 := fun hp => by
      have a := h.w1 (by omega)
      have hP : heldP c.pc := by unfold heldP; omega
      rw [Lf hP a.2.2.1 a.2.2.2.1 a.1 a.2.2.2.2.1 a.2.2.2.2.2.1 _ a.2.1]
      exact h.w2 hp
    w3 := h.w3
    w4 := h.w4
    w4b := h.w4b
    w4c := h.w4c
    w5 := h.w5
    w6 := h.w6
    w7 := fun hp => by rw [hsize (by unfold heldP; omega)]; exact h.w7 hp
    w8 := fun hp => by rw [hsize (by unfold heldP; omega)]; exact h.w8 hp
    w9 := fun hp => by rw [hsize (by unfold heldP; omega)]; exact h.w9 hp
    w10 := fun hp => by
      have a := h.w1 (by omega)
      have e := h.w2 (by omega)
      have hP : heldP c.pc := by unfold heldP; omega
      have ep : pathF g (c.l "n") (c.l "hi") (c.l "lo") = c.l "f" := by
        unfold pathF; rw [a.2.2.1, a.2.2.2.2.1, e]
      have hz : c.l "f" ≠ 0 := by rw [e]; exact a.2.2.2.2.2.2
      rw [hdirty _ hz (Or.inr ⟨hP, _, _, a.1, a.2.1, ep⟩)]; exact h.w10 hp
    r0 := h.r0
    tlo := h.tlo
    tz := h.tz
    tpg := h.tpg
    tpz := h.tpz
    t154 := h.t154
    tz0 := h.tz0
    tzn := h.tzn
    tns := h.tns
    tsz := fun hp => by rw [hsize (by unfold heldP; omega)]; exact h.tsz hp
    tsh := fun hp => by rw [hsize (by unfold heldP; omega)]; exact h.tsh hp
    tzz := h.tzz
    tph := h.tph
    t163 := h.t163
    t165 := h.t165
    t166 := h.t166
    t167 := h.t167
    t168 := h.t168
    tpp := h.tpp
    zb := h.zb
    z171 := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.z171 hp
    z172 := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.z172 hp
    z173 := fun hp => by
      have a := h.z172 (by omega)
      rw [R (by unfold heldP; omega) a.1 a.2 _ (h.zb (by omega))]; exact h.z173 hp
    z174 := fun hp => by
      have a := h.z172 (by omega)
      rw [R (by unfold heldP; omega) a.1 a.2 _ (h.zb (by omega))]; exact h.z174 hp
    z175 := fun hp => by
      have a := h.z172 (by omega)
      have b := h.z174 (by omega)
      rw [Lf (by unfold heldP; omega) a.1 a.2 (h.zb (by omega)) b.1 b.2 _ (h.tpp (by omega)).2]
      exact h.z175 hp
    z176 := fun hp => by
      have a := h.z172 (by omega)
      have b := h.z174 (by omega)
      rw [Lf (by unfold heldP; omega) a.1 a.2 (h.zb (by omega)) b.1 b.2 _ (h.tpp (by omega)).2]
      exact h.z176 hp
    t182 := h.t182
    zz := fun hp hz => PPf (by unfold heldP; omega) _ _ (h.zz hp hz)
    cw0 := h.cw0
    cb := h.cb
    c1 := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.c1 hp
    c2 := fun hp => by rw [hroot (by unfold heldP; omega)]; exact h.c2 hp
    c3 := h.c3
    cwz := h.cwz
    pl1 := h.pl1
    c3b := h.c3b
    pl1b := fun hp => by
      have a := h.c2 (by omega)
      rw [R (by unfold heldP; omega) a.1 a.2 _ (h.cb (by omega))]; exact h.pl1b hp
    pl1c := fun hp => by
      have a := h.c2 (by omega)
      rw [R (by unfold heldP; omega) a.1 a.2 _ (h.cb (by omega))]; exact h.pl1c hp
    pl2 := fun hp => by
      have a := h.c2 (by omega)
      have b := h.pl1c (by omega)
      have L := Lf (by unfold heldP; omega) a.1 a.2 (h.cb (by omega)) b.1 b.2
      have p := h.pl2 hp
      exact ⟨p.1, p.2.1, fun i h1 h2 => by rw [L i (by omega)]; exact p.2.2 i h1 h2⟩
    pl3 := h.pl3
    pl3b := fun hp => by
      have a := h.c2 (by omega)
      have b := h.pl1c (by omega)
      have p := h.pl3b hp
      rw [Lf (by unfold heldP; omega) a.1 a.2 (h.cb (by omega)) b.1 b.2 _ p.1]; exact p
    pl4j := fun hp hz => by rw [(H _ hz (mem_f (by omega))).2]; exact h.pl4j hp hz
    pl4 := h.pl4
    pl4k := fun hp => by rw [(H _ (h.pl4 (by omega)) (mem_f (by omega))).2]; exact h.pl4k hp
    pl4z := fun hp => by rw [(H _ (h.pl4 (by omega)) (mem_f (by omega))).2]; exact h.pl4z hp
    pl4d := fun hp => by rw [D _ (h.pl4 (by omega)) (mem_f (by omega))]; exact h.pl4d hp
    P1 := fun hp hl hh i h1 h2 => by
      show pathF g' _ _ _ = 0
      rw [PS (by unfold heldP; omega) (c.l "hi") i hh (by omega)]; exact h.P1 hp hl hh i h1 h2
    P2a := fun hp => by
      have a := h.c2 (by omega)
      have p := h.P2a hp
      exact ⟨p.1, p.2.1, fun j h1 h2 => by
        rw [R (by unfold heldP; omega) a.1 a.2 j (by omega)]; exact p.2.2 j h1 h2⟩
    P2b := fun hp hh j h1 h2 => by
      show g' "slot" _ = 0
      rw [RS (by unfold heldP; omega) j h2]; exact h.P2b hp hh j h1 h2
    c4 := h.c4
    c5 := fun hp => by
      have a := h.c2 (by omega)
      have p := h.c5 hp
      rw [R (by unfold heldP; omega) a.1 a.2 _ p.1]; exact p
    c6j := fun hp hz => by rw [(H _ hz (mem_lf (by omega))).2]; exact h.c6j hp hz
    c6 := h.c6
    c6k := fun hp => by rw [(H _ (h.c6 (by omega)) (mem_lf (by omega))).2]; exact h.c6k hp
    c6w := h.c6w
    c7 := fun hp => by
      have p := h.c7 hp
      exact ⟨p.1, fun i hi => by
        rw [(H _ (h.c6 (by omega)) (mem_lf (by omega))).1 i (by omega)]; exact p.2 i hi⟩
    c7a := h.c7a
    c7b := fun hp => by
      have p := h.c7b hp
      rw [(H _ (h.c6 (by omega)) (mem_lf (by omega))).1 _ p.1]; exact p
    c7j := fun hp hz => by rw [(H _ hz (mem_f (by omega))).2]; exact h.c7j hp hz
    c7c := h.c7c
    c7k := fun hp => by rw [(H _ (h.c7c (by omega)) (mem_f (by omega))).2]; exact h.c7k hp
    c7z := fun hp => by rw [(H _ (h.c7c (by omega)) (mem_f (by omega))).2]; exact h.c7z hp
    c7d := fun hp => by rw [D _ (h.c7c (by omega)) (mem_f (by omega))]; exact h.c7d hp
    c8 := fun hp i hi => by
      rw [(H _ (h.c6 (by omega)) (mem_lf (by omega))).1 i hi]; exact h.c8 hp i hi
    c8k := fun hp => by rw [(H _ (h.c6 (by omega)) (mem_lf (by omega))).2]; exact h.c8k hp
    c9 := h.c9
    wk := fun hp hz => by rw [(H _ hz (mem_w hp)).2]; exact h.wk hp hz
    ws := fun hp hz j h1 h2 => by
      rw [(H _ hz (mem_w (by omega))).1 j h2]; exact h.ws hp hz j h1 h2
    ws2 := fun hp hz j h1 h2 => by
      rw [(H _ hz (mem_w (by omega))).1 j h2]; exact h.ws2 hp hz j h1 h2
    zpn := fun hp => ZP (by unfold heldP; omega) _ (h.zpn hp)
    t1 := h.t1
    t1k := fun hp => by
      have hz : c.l "rt" ≠ 0 := by
        rcases hp with ⟨_, hz⟩ | hp
        · exact hz
        · exact h.t1 (by omega)
      rw [(H _ hz (mem_rt (by omega))).2]; exact h.t1k hp
    t2 := fun hp => by
      have a := h.t2 hp
      refine ⟨a.1, fun j hj => ?_⟩
      rw [(H _ (h.t1 (by omega)) (mem_rt (by omega))).1 j (by omega)]; exact a.2 j hj
    t3 := h.t3
    t4 := fun hp => by
      have a := h.t4 hp
      rw [(H _ (h.t1 (by omega)) (mem_rt (by omega))).1 _ a.1]; exact a
    t5 := fun hp j hj => by
      rw [(H _ (h.t1 (by omega)) (mem_rt (by omega))).1 j hj]; exact h.t5 hp j hj
    t6 := h.t6
    t6k := fun hp => by rw [(H _ (h.t6 (by omega)) (mem_lf (by omega))).2]; exact h.t6k hp
    t7 := fun hp => by
      have a := h.t7 hp
      refine ⟨a.1, fun j hj => ?_⟩
      rw [(H _ (h.t6 (by omega)) (mem_lf (by omega))).1 j (by omega)]; exact a.2 j hj
    t8 := h.t8
    t9 := fun hp => by
      have a := h.t9 hp
      rw [(H _ (h.t6 (by omega)) (mem_lf (by omega))).1 _ a.1]; exact a
    t10 := fun hp j hj => by
      rw [(H _ (h.t6 (by omega)) (mem_lf (by omega))).1 j hj]; exact h.t10 hp j hj
    t11 := h.t11
    t11k := fun hp => by rw [(H _ (h.t11 (by omega)) (mem_f (by omega))).2]; exact h.t11k hp
    t12k := fun hp => by rw [(H _ (h.t11 (by omega)) (mem_f (by omega))).2]; exact h.t12k hp
    t12d := fun hp => by rw [D _ (h.t11 (by omega)) (mem_f (by omega))]; exact h.t12d hp
    t13k := fun hp => by rw [(H _ (h.t6 (by omega)) (mem_lf (by omega))).2]; exact h.t13k hp
    t13d := fun hp => by rw [D _ (h.t6 (by omega)) (mem_lf (by omega))]; exact h.t13d hp
    t14k := fun hp => by rw [(H _ (h.t1 (by omega)) (mem_rt (by omega))).2]; exact h.t14k hp
    t14d := fun hp => by rw [D _ (h.t1 (by omega)) (mem_rt (by omega))]; exact h.t14d hp }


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
    (hfb : ∀ f, g' "fown" f ≤ 1)
    (hkz : ∀ f, g' "fkind" f ≠ 0 → g' "fown" f = 1)
    (hkb : ∀ f, g' "fkind" f ≠ 0 → 1 ≤ f ∧ f ≤ 4)
    (hk1 : ∀ m, g' "proot" m ≠ 0 → g' "fkind" (g' "proot" m) = 1)
    (hk2 : ∀ j, g' "slot" j ≠ 0 →
      (g' "fkind" (j / 512) = 1 ∧ g' "fkind" (g' "slot" j) = 2) ∨
      (g' "fkind" (j / 512) = 2 ∧ g' "fkind" (g' "slot" j) = 3))
    (heq : ∀ f, 1 ≤ f →
      g' "fown" f + (heldF (s.cpu k)).count f + countBelow s.g "proot" f 3 + countBelow s.g "slot" f 2560 =
      s.g "fown" f + (heldF c').count f + countBelow g' "proot" f 3 + countBelow g' "slot" f 2560)
    (hch : g' "used" 0 + chg (s.cpu k) + countBelow s.g "fkind" 3 5 =
      s.g "used" 0 + chg c' + countBelow g' "fkind" 3 5)
    (hrd : ∀ m, g' "proot" m ≠ 0 → m < 3)
    (hlm : g' "used" 0 + g' "room" 0 + heldRoom c' + s.g "limit" 0 =
      s.g "used" 0 + s.g "room" 0 + heldRoom (s.cpu k) + g' "limit" 0)
    (hfd0 : ∀ f, g' "fown" f = 0 → g' "fdirty" f = 0)
    (hfdb : ∀ f, g' "fdirty" f ≤ 4096)
    (hzp : ∀ m, ZPat g' m (g' "psize" m)) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  ids := ids_upd' h k c' hid
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hk
    · simpa [upd_ne _ _ _ _ hck] using hfr c hck
  fb := hfb
  kz := hkz
  kb := hkb
  k1 := hk1
  k2 := hk2
  eq := fun f hf => by
    have e1 := h.eq f hf
    have e2 := heq f hf
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldF c).count f)
    simp only at e3 ⊢
    omega
  ch := by
    have e1 := h.ch
    have e3 := cpuSum_upd s.cpu k c' chg
    simp only at e3 ⊢
    omega
  rd := hrd
  lm := by
    have e := h.lm
    have e' := cpuSum_upd s.cpu k c' heldRoom
    simp only at e' ⊢
    omega
  fd0 := hfd0
  fdb := hfdb
  zp := hzp

/-- The other CPUs' clauses across a step of `k` that writes a root
word or a size only as the holder of its node's lock, a slot or a
kind only of a frame it controls, and a frame's ghost bytes only of
a frame in its hand or a page of its node. -/
theorem Inv.others {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store)
    (hcur : ∀ c, c ≠ k → g' "current" (s.cpu c).id = s.g "current" (s.cpu c).id)
    (hown : ∀ c, c ≠ k → holding (s.cpu c) →
      g' "owner" ((s.cpu c).l "l") = s.g "owner" ((s.cpu c).l "l"))
    (hroot : ∀ m, g' "proot" m ≠ s.g "proot" m → heldP (s.cpu k).pc ∧ m = (s.cpu k).l "n")
    (hsl : ∀ j, g' "slot" j ≠ s.g "slot" j → ∃ f i, f ≠ 0 ∧ i < 512 ∧ j = sl f i ∧ ctl s.g (s.cpu k) f)
    (hkd : ∀ f, g' "fkind" f ≠ s.g "fkind" f → f ≠ 0 ∧ ctl s.g (s.cpu k) f)
    (hps : ∀ m, g' "psize" m ≠ s.g "psize" m → heldP (s.cpu k).pc ∧ m = (s.cpu k).l "n")
    (hfd : ∀ f, g' "fdirty" f ≠ s.g "fdirty" f → f ≠ 0 ∧ (f ∈ heldF (s.cpu k) ∨ pctl s.g (s.cpu k) f)) :
    ∀ c, c ≠ k → CpuOK g' (s.cpu c) := by
  intro c hck
  have same : ∀ m, heldP (s.cpu c).pc → heldP (s.cpu k).pc → m = (s.cpu k).l "n" → m = (s.cpu c).l "n" →
      False := fun m hp hpk e1 e2 => by
    have lc := (h.cpu c).lp (Or.inr hp)
    have lk := (h.cpu k).lp (Or.inr hpk)
    exact hck (mutex h c k (Or.inl hp) (Or.inl hpk) (by rw [lc, lk, ← e1, ← e2]))
  refine (h.cpu c).frame (hcur c hck) (hown c hck) (fun hp => ?_) (fun f hf hc => ⟨fun i hi => ?_, ?_⟩)
    (fun j hj => ?_) h.slot0 (fun hp => ?_) (fun f hf hc => ?_)
  · by_cases e : g' "proot" ((s.cpu c).l "n") = s.g "proot" ((s.cpu c).l "n")
    · exact e
    · exfalso
      obtain ⟨hpk, en⟩ := hroot _ e
      exact same _ hp hpk en rfl
  · by_cases e : g' "slot" (sl f i) = s.g "slot" (sl f i)
    · exact e
    · exfalso
      obtain ⟨f', i', _, hi', ej, hc'⟩ := hsl _ e
      have ef : f = f' := by unfold sl at ej; omega
      subst ef
      exact h.ctl_apart hck hf hc hc'
  · by_cases e : g' "fkind" f = s.g "fkind" f
    · exact e
    · exfalso
      exact h.ctl_apart hck hf hc (hkd _ e).2
  · by_cases e : g' "slot" j = s.g "slot" j
    · exact e
    · exfalso
      obtain ⟨f', i', hf', _, ej, _⟩ := hsl _ e
      unfold sl at ej; omega
  · by_cases e : g' "psize" ((s.cpu c).l "n") = s.g "psize" ((s.cpu c).l "n")
    · exact e
    · exfalso
      obtain ⟨hpk, en⟩ := hps _ e
      exact same _ hp hpk en rfl
  · by_cases e : g' "fdirty" f = s.g "fdirty" f
    · exact e
    · exfalso
      exact h.dctl_apart hck hf hc (hfd _ e).2

/-- ZPat reads the root words, the slots, the ghost bytes and its
bound alone. -/
theorem zpat_congr {g g' : Store} {m sz : Nat}
    (hp : ∀ i, g' "proot" i = g "proot" i) (hs : ∀ i, g' "slot" i = g "slot" i)
    (hd : ∀ i, g' "fdirty" i = g "fdirty" i) (hz : ZPat g m sz) : ZPat g' m sz := by
  intro a b ha hb hne
  unfold pathF at hne ⊢
  simp only [hp, hs, hd] at hne ⊢
  exact hz a b ha hb hne

/-- A step that writes no word of an index, of a frame, of a size or
of the charge. -/
theorem Inv.side {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, w ≠ "state" → w ≠ "owner" → w ≠ "current" → g' w i = s.g w i)
    (hoth : ∀ c, c ≠ k → g' "current" (s.cpu c).id = s.g "current" (s.cpu c).id ∧
      (holding (s.cpu c) → g' "owner" ((s.cpu c).l "l") = s.g "owner" ((s.cpu c).l "l")))
    (hk : CpuOK g' c')
    (hF : ∀ f, 1 ≤ f → (heldF c').count f = (heldF (s.cpu k)).count f)
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have w : ∀ w, w ≠ "state" → w ≠ "owner" → w ≠ "current" → ∀ i, g' w i = s.g w i :=
    fun w a b c i => hg w i a b c
  have w1 := w "fown" (by decide) (by decide) (by decide)
  have w2 := w "fkind" (by decide) (by decide) (by decide)
  have w3 := w "proot" (by decide) (by decide) (by decide)
  have w4 := w "slot" (by decide) (by decide) (by decide)
  have w5 := w "used" (by decide) (by decide) (by decide)
  have w6 := w "limit" (by decide) (by decide) (by decide)
  have w7 := w "psize" (by decide) (by decide) (by decide)
  have w8 := w "fdirty" (by decide) (by decide) (by decide)
  refine h.gen k c' g' hid hk
    (h.others k g' (fun c hck => (hoth c hck).1) (fun c hck => (hoth c hck).2)
      (fun m e => absurd (w3 m) e) (fun j e => absurd (w4 j) e) (fun f e => absurd (w2 f) e)
      (fun m e => absurd (w7 m) e) (fun f e => absurd (w8 f) e))
    (fun f => by rw [w1]; exact h.fb f) (fun f => by rw [w1, w2]; exact h.kz f)
    (fun f => by rw [w2]; exact h.kb f) (fun m => by rw [w3, w2]; exact h.k1 m)
    (fun j => by rw [w4, w2, w2]; exact h.k2 j) (fun f hf => ?_) ?_ (fun m => by rw [w3]; exact h.rd m)
    (by rw [w5, w6, w "room" (by decide) (by decide) (by decide), hC.2]) (fun f => by rw [w1, w8]; exact h.fd0 f) (fun f => by rw [w8]; exact h.fdb f)
    (fun m => by rw [w7]; exact zpat_congr w3 w4 w8 (h.zp m))
  · rw [w1, hF f hf, countBelow_congr 3 (fun i _ => w3 i), countBelow_congr 2560 (fun i _ => w4 i)]
  · rw [w5, hC.1, countBelow_congr 5 (fun i _ => w2 i)]

/-- A step that writes no word a clause reads. -/
theorem Inv.quiet {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, w ≠ "state" → g' w i = s.g w i)
    (hk : CpuOK s.g c')
    (hF : ∀ f, 1 ≤ f → (heldF c').count f = (heldF (s.cpu k)).count f)
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine h.side k c' g' hid (fun w i a _ _ => hg w i a)
    (fun c _ => ⟨hg _ _ (by decide), fun _ => hg _ _ (by decide)⟩) ?_ hF hC
  exact hk.frame (hg _ _ (by decide)) (fun _ => hg _ _ (by decide)) (fun _ => hg _ _ (by decide))
    (fun f _ _ => ⟨fun i _ => hg _ _ (by decide), hg _ _ (by decide)⟩)
    (fun j _ => hg _ j (by decide)) h.slot0 (fun _ => hg _ _ (by decide)) (fun f _ _ => hg _ _ (by decide))

/-- An acquire's exchange that finds the lock free. -/
theorem Inv.acq {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hfree : s.g "owner" ((s.cpu k).l "l") = 0)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) c')
    (hF : ∀ f, 1 ≤ f → (heldF c').count f = (heldF (s.cpu k)).count f)
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self"), cpu := upd s.cpu k c',
          ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "owner" → ∀ i, (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.side k c' _ hid (fun w i _ b _ => hs w b i) (fun c hck => ⟨hs _ (by decide) _, fun hc => ?_⟩)
    hk hF hC
  by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
  · exfalso
    have o1 : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
      rcases hc with hc | ⟨hc, ho⟩
      · exact (h.cpu c).holdsH hc
      · exact (h.cpu c).holdsT hc ho
    rw [e, hfree] at o1; omega
  · simp [Store.set_def, e]

/-- A release. -/
theorem Inv.rel {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc)
    (hk : CpuOK (s.g.set "owner" ((s.cpu k).l "l") 0) c')
    (hF : ∀ f, 1 ≤ f → (heldF c').count f = (heldF (s.cpu k)).count f)
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := s.g.set "owner" ((s.cpu k).l "l") 0, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "owner" → ∀ i, (s.g.set "owner" ((s.cpu k).l "l") 0) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  refine h.side k c' _ hid (fun w i _ b _ => hs w b i) (fun c hck => ⟨hs _ (by decide) _, fun hc => ?_⟩)
    hk hF hC
  by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
  · exact absurd (mutex h c k hc (Or.inl hh) e) hck
  · simp [Store.set_def, e]

/-- A CPU's store of its own `current` word. -/
theorem Inv.boot {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (u : Nat) (hid : c'.id = (s.cpu k).id)
    (hk : CpuOK (s.g.set "current" (s.cpu k).id u) c')
    (hF : ∀ f, 1 ≤ f → (heldF c').count f = (heldF (s.cpu k)).count f)
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := s.g.set "current" (s.cpu k).id u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "current" → ∀ i, (s.g.set "current" (s.cpu k).id u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  exact h.side k c' _ hid (fun w i _ _ c => hs w c i)
    (fun c hck => ⟨by simp [Store.set_def, id_ne h hck], fun _ => hs _ (by decide) _⟩) hk hF hC

theorem Inv_init : Inv (init n) := by
  refine ⟨fun _ => rfl, fun c => ?_, by simp [init], by simp [init], by simp [init], by simp [init],
    by simp [init], fun f hf => ?_, ?_, by simp [init], ?_, by simp [init], by simp [init],
    fun m a b _ _ hne => by simp [init, pathF] at hne⟩
  · constructor <;> simp [init, heldP, testP, meP, selfP, lpP, heldF]
  · have hf0 : ¬ (0 = f) := by omega
    have e : cpuSum (init n).cpu (fun c => (heldF c).count f) = 0 :=
      cpuSum_eq_zero (fun c => by simp [init, heldF])
    have z : ∀ m, countBelow (init n).g "proot" f m = 0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => simp only [countBelow, ih]; simp [init, hf0]
    have z2 : ∀ m, countBelow (init n).g "slot" f m = 0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => simp only [countBelow, ih]; simp [init, hf0]
    rw [e, z, z2]; simp [init]
  · have e : cpuSum (init n).cpu chg = 0 := cpuSum_eq_zero (fun c => by simp [init, chg, chgP, decP])
    have z : countBelow (init n).g "fkind" 3 5 = 0 := by simp [countBelow, init]
    rw [e, z]; simp [init]
  · have e : cpuSum (init n).cpu heldRoom = 0 :=
      cpuSum_eq_zero (fun c => by simp [init, heldRoom, refund])
    rw [e]; simp [init]


/-! ## The stores -/

/-- A store of a frame's allocator word: the claim of a free frame,
or the free of one in hand. -/
theorem Inv.fownw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (f0 u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hu : u ≤ 1)
    (hz : u = 0 → s.g "fkind" f0 = 0)
    (hdz : u = 0 → s.g "fdirty" f0 = 0)
    (hk : CpuOK (s.g.set "fown" f0 u) c')
    (heq : ∀ f, 1 ≤ f → (if f = f0 then u else s.g "fown" f) + (heldF (s.cpu k)).count f =
      s.g "fown" f + (heldF c').count f)
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := s.g.set "fown" f0 u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "fown" → ∀ i, (s.g.set "fown" f0 u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  have w2 := hs "fkind" (by decide)
  have w3 := hs "proot" (by decide)
  have w4 := hs "slot" (by decide)
  have w7 := hs "psize" (by decide)
  have w8 := hs "fdirty" (by decide)
  refine h.gen k c' _ hid hk
    (h.others k _ (fun c _ => hs _ (by decide) _) (fun c _ _ => hs _ (by decide) _)
      (fun m e => absurd (w3 m) e) (fun j e => absurd (w4 j) e) (fun f e => absurd (w2 f) e)
      (fun m e => absurd (w7 m) e) (fun f e => absurd (w8 f) e))
    (fun f => ?_) (fun f hf => ?_) (fun f => by rw [w2]; exact h.kb f) (fun m => by rw [w3, w2]; exact h.k1 m)
    (fun j => by rw [w4, w2, w2]; exact h.k2 j) (fun f hf => ?_) ?_ (fun m => by rw [w3]; exact h.rd m)
    (by rw [hs _ (by decide), hs _ (by decide), hs _ (by decide), hC.2]) (fun f hf => ?_) (fun f => by rw [w8]; exact h.fdb f)
    (fun m => by rw [w7]; exact zpat_congr w3 w4 w8 (h.zp m))
  · simp only [Store.set_def, true_and]
    split
    · exact hu
    · exact h.fb f
  · rw [w2] at hf
    simp only [Store.set_def, true_and]
    split
    · rename_i e
      have := h.fb f
      by_cases hu0 : u = 0
      · exact absurd (hz hu0) (e ▸ hf)
      · omega
    · exact h.kz f hf
  · have e := heq f hf
    simp only [Store.set_def, true_and]
    rw [countBelow_congr 3 (fun i _ => w3 i), countBelow_congr 2560 (fun i _ => w4 i)]
    omega
  · rw [hs _ (by decide), hC.1, countBelow_congr 5 (fun i _ => w2 i)]
  · rw [w8]
    simp only [Store.set_def, true_and] at hf
    split at hf
    · rename_i e; rw [e]; exact hdz hf
    · exact h.fd0 f hf

/-- A store of a frame's kind, of a frame in the CPU's hand whose
slots are all clear. -/
theorem Inv.kindw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (f0 u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hf0 : f0 ≠ 0) (hm : f0 ∈ heldF (s.cpu k))
    (hz : ∀ i, i < 512 → s.g "slot" (sl f0 i) = 0)
    (hk : CpuOK (s.g.set "fkind" f0 u) c')
    (hF : ∀ f, 1 ≤ f → (heldF c').count f = (heldF (s.cpu k)).count f)
    (hC : heldRoom c' = heldRoom (s.cpu k))
    (hch : chg (s.cpu k) + (if s.g "fkind" f0 = 3 then 1 else 0) = chg c' + (if u = 3 then 1 else 0)) :
    Inv { g := s.g.set "fkind" f0 u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "fkind" → ∀ i, (s.g.set "fkind" f0 u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  have w1 := hs "fown" (by decide)
  have w3 := hs "proot" (by decide)
  have w4 := hs "slot" (by decide)
  have w7 := hs "psize" (by decide)
  have w8 := hs "fdirty" (by decide)
  have ho := h.held_only hf0 hm
  have hb := (h.cpu k).hb f0 hm
  have kk : ∀ f, f ≠ f0 → (s.g.set "fkind" f0 u) "fkind" f = s.g "fkind" f :=
    fun f hf => by simp [Store.set_def, hf]
  refine h.gen k c' _ hid hk
    (h.others k _ (fun c _ => hs _ (by decide) _) (fun c _ _ => hs _ (by decide) _)
      (fun m e => absurd (w3 m) e) (fun j e => absurd (w4 j) e) (fun f e => ?_)
      (fun m e => absurd (w7 m) e) (fun f e => absurd (w8 f) e))
    (fun f => by rw [w1]; exact h.fb f) (fun f hf => ?_) (fun f hf => ?_) (fun m hm' => ?_) (fun j hj => ?_)
    (fun f hf => ?_) ?_ (fun m => by rw [w3]; exact h.rd m)
    (by rw [hs _ (by decide), hs _ (by decide), hs _ (by decide), hC]) (fun f => by rw [w1, w8]; exact h.fd0 f)
    (fun f => by rw [w8]; exact h.fdb f) (fun m => by rw [w7]; exact zpat_congr w3 w4 w8 (h.zp m))
  · by_cases e2 : f = f0
    · rw [e2]; exact ⟨hf0, Or.inl hm⟩
    · exact absurd (kk f e2) e
  · rw [w1]
    by_cases e2 : f = f0
    · rw [e2]
      have e := h.eq f0 (by omega)
      have b := h.fb f0
      have p := count_pos_of_mem hm
      have g1 := cpuSum_ge s.cpu (fun c => (heldF c).count f0) k
      omega
    · rw [kk f e2] at hf; exact h.kz f hf
  · by_cases e2 : f = f0
    · rw [e2]; exact ⟨by omega, hb⟩
    · rw [kk f e2] at hf; exact h.kb f hf
  · rw [w3] at hm' ⊢
    rw [kk _ (fun e => ho.1 m (h.rd m hm') e)]
    exact h.k1 m hm'
  · rw [w4] at hj ⊢
    have n1 : j / 512 ≠ f0 := fun e => hj (by
      have := hz (j % 512) (by omega)
      have e3 : sl f0 (j % 512) = j := by unfold sl; omega
      rw [e3] at this; exact this)
    rw [kk _ n1, kk _ (fun e => ho.2.1 j e)]
    exact h.k2 j hj
  · rw [w1, hF f hf, countBelow_congr 3 (fun i _ => w3 i), countBelow_congr 2560 (fun i _ => w4 i)]
  · have cs := countBelow_set s.g "fkind" 3 f0 u 5 (by omega)
    rw [hs _ (by decide)]
    omega

/-! ### The ghost of a file's bytes across the stores of an index -/

/-- With a root word changed to 0, or to a frame with no slot set,
the node has no page. -/
theorem zp_root {s : Sys n} (h : Inv s) (m0 u : Nat) (hu : ∀ i, i < 512 → s.g "slot" (sl u i) = 0) :
    ∀ m, ZPat (s.g.set "proot" m0 u) m ((s.g.set "proot" m0 u) "psize" m) := by
  intro m a b ha hb hne
  have w4 : ∀ i, (s.g.set "proot" m0 u) "slot" i = s.g "slot" i := fun i => by simp [Store.set_def]
  have w8 : ∀ i, (s.g.set "proot" m0 u) "fdirty" i = s.g "fdirty" i := fun i => by simp [Store.set_def]
  have w7 : ∀ i, (s.g.set "proot" m0 u) "psize" i = s.g "psize" i := fun i => by simp [Store.set_def]
  by_cases em : m = m0
  · exfalso
    subst em
    unfold pathF at hne
    simp only [w4] at hne
    have e1 : (s.g.set "proot" m u) "proot" m = u := by simp [Store.set_def]
    rw [e1, hu a ha] at hne
    exact hne (h.slot0 _ (by unfold sl; omega))
  · have e1 : ∀ x, (s.g.set "proot" m0 u) "proot" x = if x = m0 then u else s.g "proot" x := fun x => by
      simp [Store.set_def]
    have hz := h.zp m a b ha hb
    unfold pathF at hne hz ⊢
    simp only [w4, w8, w7, e1, em, ite_false] at hne hz ⊢
    exact hz hne

/-- A slot cleared: fewer pages, none other changed. -/
theorem zp_slot_clear {s : Sys n} (h : Inv s) (j : Nat) (hj : 512 ≤ j) :
    ∀ m, ZPat (s.g.set "slot" j 0) m ((s.g.set "slot" j 0) "psize" m) := by
  intro m a b ha hb hne
  have w3 : ∀ i, (s.g.set "slot" j 0) "proot" i = s.g "proot" i := fun i => by simp [Store.set_def]
  have w8 : ∀ i, (s.g.set "slot" j 0) "fdirty" i = s.g "fdirty" i := fun i => by simp [Store.set_def]
  have w7 : ∀ i, (s.g.set "slot" j 0) "psize" i = s.g "psize" i := fun i => by simp [Store.set_def]
  have e4 : ∀ x, (s.g.set "slot" j 0) "slot" x = if x = j then 0 else s.g "slot" x := fun x => by
    simp [Store.set_def]
  have hz := h.zp m a b ha hb
  unfold pathF at hne hz ⊢
  simp only [w3, w8, w7] at hne hz ⊢
  rw [e4 (sl (s.g "proot" m) a)] at hne ⊢
  by_cases e1 : sl (s.g "proot" m) a = j
  · exfalso
    simp only [e1, ite_true, e4] at hne
    have : sl 0 b ≠ j := by unfold sl; omega
    simp only [this, ite_false] at hne
    exact hne (h.slot0 _ (by unfold sl; omega))
  · simp only [e1, ite_false, e4] at hne ⊢
    by_cases e2 : sl (s.g "slot" (sl (s.g "proot" m) a)) b = j
    · simp [e2] at hne
    · simp only [e2, ite_false] at hne ⊢
      exact hz hne

/-- A slot of a frame that is not a root and not in a slot (one in a
hand) set: no page of any node is read through it. -/
theorem zp_slot_free {s : Sys n} (h : Inv s) (f0 i0 u : Nat) (hf0 : f0 ≠ 0) (hi : i0 < 512)
    (hr : ∀ m, m < 3 → s.g "proot" m ≠ f0) (hs : ∀ j, s.g "slot" j ≠ f0) :
    ∀ m, ZPat (s.g.set "slot" (sl f0 i0) u) m ((s.g.set "slot" (sl f0 i0) u) "psize" m) := by
  intro m a b ha hb hne
  have w3 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "proot" i = s.g "proot" i := fun i => by simp [Store.set_def]
  have w8 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "fdirty" i = s.g "fdirty" i := fun i => by simp [Store.set_def]
  have w7 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "psize" i = s.g "psize" i := fun i => by simp [Store.set_def]
  have e4 : ∀ x, (s.g.set "slot" (sl f0 i0) u) "slot" x = if x = sl f0 i0 then u else s.g "slot" x :=
    fun x => by simp [Store.set_def]
  have hz := h.zp m a b ha hb
  unfold pathF at hne hz ⊢
  simp only [w3, w8, w7] at hne hz ⊢
  have n1 : sl (s.g "proot" m) a ≠ sl f0 i0 := fun e => by
    have : s.g "proot" m = f0 := (sl_inj ha hi e).1
    by_cases hm : m < 3
    · exact hr m hm this
    · have := h.rd m; rw [‹s.g "proot" m = f0›] at this; exact hm (this hf0)
  have hR : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "proot" m) a) = s.g "slot" (sl (s.g "proot" m) a) := by
    rw [e4]; simp [n1]
  rw [hR] at hne ⊢
  have n2 : sl (s.g "slot" (sl (s.g "proot" m) a)) b ≠ sl f0 i0 := fun e => hs _ (sl_inj hb hi e).1
  have hL : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) =
      s.g "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) := by rw [e4]; simp [n2]
  rw [hL] at hne ⊢
  exact hz hne

/-- A root's slot set to a frame with no slot set (a new leaf). -/
theorem zp_slot_leaf {s : Sys n} (h : Inv s) (f0 i0 u : Nat) (hf0 : f0 ≠ 0) (hi : i0 < 512)
    (hroot : ∃ m0, m0 < 3 ∧ s.g "proot" m0 = f0) (hu0 : u ≠ f0)
    (hu : ∀ i, i < 512 → s.g "slot" (sl u i) = 0) :
    ∀ m, ZPat (s.g.set "slot" (sl f0 i0) u) m ((s.g.set "slot" (sl f0 i0) u) "psize" m) := by
  intro m a b ha hb hne
  obtain ⟨m0, hm0, e0⟩ := hroot
  have ro := h.root_only hf0 hm0 e0
  have w3 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "proot" i = s.g "proot" i := fun i => by simp [Store.set_def]
  have w8 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "fdirty" i = s.g "fdirty" i := fun i => by simp [Store.set_def]
  have w7 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "psize" i = s.g "psize" i := fun i => by simp [Store.set_def]
  have e4 : ∀ x, (s.g.set "slot" (sl f0 i0) u) "slot" x = if x = sl f0 i0 then u else s.g "slot" x :=
    fun x => by simp [Store.set_def]
  have hz := h.zp m a b ha hb
  unfold pathF at hne hz ⊢
  simp only [w3, w8, w7] at hne hz ⊢
  by_cases e1 : sl (s.g "proot" m) a = sl f0 i0
  · exfalso
    have hR : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "proot" m) a) = u := by rw [e4]; simp [e1]
    rw [hR] at hne
    have n2 : sl u b ≠ sl f0 i0 := fun e => hu0 (sl_inj hb hi e).1
    have hL : (s.g.set "slot" (sl f0 i0) u) "slot" (sl u b) = s.g "slot" (sl u b) := by rw [e4]; simp [n2]
    rw [hL, hu b hb] at hne
    exact hne rfl
  · have hR : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "proot" m) a) = s.g "slot" (sl (s.g "proot" m) a) := by
      rw [e4]; simp [e1]
    rw [hR] at hne ⊢
    have n2 : sl (s.g "slot" (sl (s.g "proot" m) a)) b ≠ sl f0 i0 := fun e => ro.2.1 _ (sl_inj hb hi e).1
    have hL : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) =
        s.g "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) := by rw [e4]; simp [n2]
    rw [hL] at hne ⊢
    exact hz hne

/-- A leaf's slot set to a frame with no byte set (a new page). -/
theorem zp_slot_page {s : Sys n} (h : Inv s) (f0 i0 u : Nat) (hf0 : f0 ≠ 0) (hi0 : i0 < 512)
    (hleaf : ∃ j, s.g "slot" j = f0) (hu : s.g "fdirty" u = 0) :
    ∀ m, ZPat (s.g.set "slot" (sl f0 i0) u) m ((s.g.set "slot" (sl f0 i0) u) "psize" m) := by
  intro m a b ha hb hne
  obtain ⟨j0, e0⟩ := hleaf
  have so := h.slot_only hf0 e0
  have w3 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "proot" i = s.g "proot" i := fun i => by simp [Store.set_def]
  have w8 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "fdirty" i = s.g "fdirty" i := fun i => by simp [Store.set_def]
  have w7 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "psize" i = s.g "psize" i := fun i => by simp [Store.set_def]
  have e4 : ∀ x, (s.g.set "slot" (sl f0 i0) u) "slot" x = if x = sl f0 i0 then u else s.g "slot" x :=
    fun x => by simp [Store.set_def]
  have hz := h.zp m a b ha hb
  unfold pathF at hne hz ⊢
  simp only [w3, w8, w7] at hne hz ⊢
  have n1 : sl (s.g "proot" m) a ≠ sl f0 i0 := fun e => by
    have : s.g "proot" m = f0 := (sl_inj ha hi0 e).1
    by_cases hm : m < 3
    · exact so.2.1 m hm this
    · have := h.rd m; rw [‹s.g "proot" m = f0›] at this; exact hm (this hf0)
  have hR : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "proot" m) a) = s.g "slot" (sl (s.g "proot" m) a) := by
    rw [e4]; simp [n1]
  rw [hR] at hne ⊢
  by_cases e2 : sl (s.g "slot" (sl (s.g "proot" m) a)) b = sl f0 i0
  · have hL : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) = u := by
      rw [e4]; simp [e2]
    rw [hL]; left; exact hu
  · have hL : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) =
        s.g "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) := by rw [e4]; simp [e2]
    rw [hL] at hne ⊢
    exact hz hne

/-- A ghost byte bound of a frame no page of any node is: the hand's. -/
theorem zp_dirty_free {s : Sys n} (h : Inv s) (f0 u : Nat) (_hf0 : f0 ≠ 0) (hs : ∀ j, s.g "slot" j ≠ f0) :
    ∀ m, ZPat (s.g.set "fdirty" f0 u) m ((s.g.set "fdirty" f0 u) "psize" m) := by
  intro m a b ha hb hne
  have w3 : ∀ i, (s.g.set "fdirty" f0 u) "proot" i = s.g "proot" i := fun i => by simp [Store.set_def]
  have w4 : ∀ i, (s.g.set "fdirty" f0 u) "slot" i = s.g "slot" i := fun i => by simp [Store.set_def]
  have w7 : ∀ i, (s.g.set "fdirty" f0 u) "psize" i = s.g "psize" i := fun i => by simp [Store.set_def]
  have hz := h.zp m a b ha hb
  unfold pathF at hne hz ⊢
  simp only [w3, w4, w7] at hne hz ⊢
  have n : s.g "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) ≠ f0 := hs _
  simp only [Store.set_def, true_and, n, ite_false]
  exact hz hne

/-- A ghost byte bound cut to nothing. -/
theorem zp_dirty_zero {s : Sys n} (h : Inv s) (f0 : Nat) :
    ∀ m, ZPat (s.g.set "fdirty" f0 0) m ((s.g.set "fdirty" f0 0) "psize" m) := by
  intro m a b ha hb hne
  have w3 : ∀ i, (s.g.set "fdirty" f0 0) "proot" i = s.g "proot" i := fun i => by simp [Store.set_def]
  have w4 : ∀ i, (s.g.set "fdirty" f0 0) "slot" i = s.g "slot" i := fun i => by simp [Store.set_def]
  have w7 : ∀ i, (s.g.set "fdirty" f0 0) "psize" i = s.g "psize" i := fun i => by simp [Store.set_def]
  have hz := h.zp m a b ha hb
  unfold pathF at hne hz ⊢
  simp only [w3, w4, w7] at hne hz ⊢
  by_cases e : s.g "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) = f0
  · left; simp [Store.set_def, e]
  · simp only [Store.set_def, true_and, e, ite_false]; exact hz hne

/-- The page's frame of one node at one place: a frame is in one slot
and a leaf in one slot of one root. -/
theorem Inv.path_once {s : Sys n} (h : Inv s) {m a b m' a' b' : Nat} (ha : a < 512) (hb : b < 512)
    (ha' : a' < 512) (hb' : b' < 512) (hz : pathF s.g m a b ≠ 0) (e : pathF s.g m a b = pathF s.g m' a' b') :
    m = m' ∧ a = a' ∧ b = b' := by
  have l1 := h.path_links ha hb hz
  have l2 := h.path_links ha' hb' (by rw [← e]; exact hz)
  unfold pathF at e hz
  by_cases hj : sl (s.g "slot" (sl (s.g "proot" m) a)) b = sl (s.g "slot" (sl (s.g "proot" m') a')) b'
  · have eb : b = b' := (sl_inj hb hb' hj).2
    have eL : s.g "slot" (sl (s.g "proot" m) a) = s.g "slot" (sl (s.g "proot" m') a') := (sl_inj hb hb' hj).1
    by_cases hj2 : sl (s.g "proot" m) a = sl (s.g "proot" m') a'
    · have ea : a = a' := (sl_inj ha ha' hj2).2
      have eR : s.g "proot" m = s.g "proot" m' := (sl_inj ha ha' hj2).1
      have hm := h.rd m l1.1
      have hm' := h.rd m' l2.1
      by_cases em : m = m'
      · exact ⟨em, ea, eb⟩
      · exact absurd eR.symm ((h.root_only l1.1 hm rfl).1 m' hm' (Ne.symm em))
    · exact absurd eL.symm ((h.slot_only l1.2 rfl).1 _ (Ne.symm hj2))
  · exact absurd e.symm ((h.slot_only hz rfl).1 _ (Ne.symm hj))

/-- A ghost byte bound of a page of node `m0` at (a0, b0), within the
node's size. -/
theorem zp_dirty_page {s : Sys n} (h : Inv s) (m0 a0 b0 u : Nat) (ha0 : a0 < 512) (hb0 : b0 < 512)
    (hz0 : pathF s.g m0 a0 b0 ≠ 0) (hu : u = 0 ∨ (a0 * 512 + b0) * 4096 + u ≤ s.g "psize" m0) :
    ∀ m, ZPat (s.g.set "fdirty" (pathF s.g m0 a0 b0) u) m
      ((s.g.set "fdirty" (pathF s.g m0 a0 b0) u) "psize" m) := by
  intro m a b ha hb hne
  have w3 : ∀ i, (s.g.set "fdirty" (pathF s.g m0 a0 b0) u) "proot" i = s.g "proot" i := fun i => by
    simp [Store.set_def]
  have w4 : ∀ i, (s.g.set "fdirty" (pathF s.g m0 a0 b0) u) "slot" i = s.g "slot" i := fun i => by
    simp [Store.set_def]
  have w7 : ∀ i, (s.g.set "fdirty" (pathF s.g m0 a0 b0) u) "psize" i = s.g "psize" i := fun i => by
    simp [Store.set_def]
  have hz := h.zp m a b ha hb
  have ep : pathF (s.g.set "fdirty" (pathF s.g m0 a0 b0) u) m a b = pathF s.g m a b := by
    unfold pathF; simp only [w3, w4]
  rw [ep] at hne ⊢
  rw [w7]
  by_cases e : pathF s.g m a b = pathF s.g m0 a0 b0
  · obtain ⟨e1, e2, e3⟩ := h.path_once ha hb ha0 hb0 hne e
    subst e1; subst e2; subst e3
    rw [e]; simp only [Store.set_def, true_and, ite_true]; exact hu
  · simp only [Store.set_def, true_and, e, ite_false]; exact hz hne

/-- A bound on the ghost bytes holds of a larger size. -/
theorem zpat_mono {g : Store} {m sz sz' : Nat} (hle : sz ≤ sz') (hz : ZPat g m sz) : ZPat g m sz' :=
  fun a b ha hb hne => (hz a b ha hb hne).elim Or.inl (fun x => Or.inr (by omega))

/-- A node with no root has no page. -/
theorem zpat_none {s : Sys n} (h : Inv s) {m sz : Nat} (hd : s.g "proot" m = 0) : ZPat s.g m sz := by
  intro a b ha hb hne
  exfalso
  have := h.path_links ha hb hne
  exact this.1 hd

/-- A frame a slot names is taken. -/
theorem Inv.slot_fown {s : Sys n} (h : Inv s) {j f : Nat} (hf : f ≠ 0) (e : s.g "slot" j = f) :
    s.g "fown" f = 1 := by
  have e0 := h.eq f (by omega)
  have b := h.fb f
  have p := countBelow_pos s.g "slot" f 2560 j (h.slot_dom (by rw [e]; exact hf)) e
  omega

set_option maxRecDepth 8000 in
/-- After the cut, under the lock: the bound holds of the new size.
Every page at or past `pg` is gone (the partial leaf's from `lo`, the
root's slots from `h0`), the page before `pg` has no byte set from `z`
on, and every other page lies wholly below the new size. -/
theorem zpat_cut {s : Sys n} (h : Inv s) {m hi lo pg z ns : Nat} (hlo : lo < 512)
    (hpg : pg = hi * 512 + lo)
    (hns : (z = 0 → ns = pg * 4096) ∧ (z ≠ 0 → ns = (pg - 1) * 4096 + z))
    (hP1 : lo ≠ 0 → hi < 512 → ∀ i, lo ≤ i → i < 512 →
      s.g "slot" (sl (s.g "slot" (sl (s.g "proot" m) hi)) i) = 0)
    (hP2 : hi < 512 → ∀ j, (if lo = 0 then hi else hi + 1) ≤ j → j < 512 →
      s.g "slot" (sl (s.g "proot" m) j) = 0)
    (hPP : z ≠ 0 → PP s.g m pg z) : ZPat s.g m ns := by
  intro a b ha hb hne
  have hd := h.fdb (pathF s.g m a b)
  by_cases past : pg ≤ a * 512 + b
  · exfalso
    have hhi : hi < 512 := by omega
    by_cases eq : a = hi
    · subst eq
      by_cases hl : lo = 0
      · have := hP2 hhi a (by simp [hl]) ha
        unfold pathF at hne; rw [this] at hne; exact hne (h.slot0 _ (by unfold sl; omega))
      · have := hP1 hl hhi b (by omega) hb
        unfold pathF at hne; exact hne this
    · have := hP2 hhi a (by split <;> omega) ha
      unfold pathF at hne; rw [this] at hne; exact hne (h.slot0 _ (by unfold sl; omega))
  · right
    have hPP' := fun (hz : z ≠ 0) (last : a * 512 + b + 1 = pg) => hPP hz a b ha hb last hne
    generalize s.g "fdirty" (pathF s.g m a b) = d at hd hPP' ⊢
    clear hne hPP hP1 hP2
    by_cases hz : z = 0
    · have := hns.1 hz; rw [this]
      have : a * 512 + b + 1 ≤ pg := by omega
      have : (a * 512 + b + 1) * 4096 ≤ pg * 4096 := Nat.mul_le_mul_right _ this
      omega
    · have e := hns.2 hz
      by_cases last : a * 512 + b + 1 = pg
      · have := hPP' hz last
        rw [e]
        have : (a * 512 + b) * 4096 = (pg - 1) * 4096 := by rw [← last]; rfl
        omega
      · rw [e]
        have : a * 512 + b + 1 ≤ pg - 1 := by omega
        have : (a * 512 + b + 1) * 4096 ≤ (pg - 1) * 4096 := Nat.mul_le_mul_right _ this
        omega

/-! ### The partial page's bound across the cut -/

/-- PP reads the root words, the slots and the ghost bytes alone. -/
theorem pp_side {g g' : Store} {m pg z : Nat}
    (hp : ∀ i, g' "proot" i = g "proot" i) (hs : ∀ i, g' "slot" i = g "slot" i)
    (hd : ∀ i, g' "fdirty" i = g "fdirty" i) (hz : PP g m pg z) : PP g' m pg z := by
  intro a b ha hb e hne
  unfold pathF at hne ⊢
  simp only [hp, hs, hd] at hne ⊢
  exact hz a b ha hb e hne

/-- No frame for the page before `pg`: nothing to bound. -/
theorem pp_none {g : Store} {m pg z : Nat}
    (h0 : ∀ a b, a < 512 → b < 512 → a * 512 + b + 1 = pg → pathF g m a b = 0) : PP g m pg z :=
  fun a b ha hb e hne => absurd (h0 a b ha hb e) hne

/-- The page before `pg` is (a0, b0), b0 below a leaf's slots. -/
theorem pp_at {a b a0 b0 pg : Nat} (hb : b < 512) (hb0 : b0 < 512) (e : a * 512 + b + 1 = pg)
    (e0 : a0 * 512 + b0 + 1 = pg) : a = a0 ∧ b = b0 := by omega

/-- A ghost bound cut to nothing keeps it. -/
theorem pp_dirty_zero {g : Store} {m pg z f : Nat} (hz : PP g m pg z) : PP (g.set "fdirty" f 0) m pg z := by
  intro a b ha hb e hne
  have w3 : ∀ i, (g.set "fdirty" f 0) "proot" i = g "proot" i := fun i => by simp [Store.set_def]
  have w4 : ∀ i, (g.set "fdirty" f 0) "slot" i = g "slot" i := fun i => by simp [Store.set_def]
  unfold pathF at hne ⊢
  simp only [w3, w4] at hne ⊢
  by_cases e2 : g "slot" (sl (g "slot" (sl (g "proot" m) a)) b) = f
  · simp [Store.set_def, e2]
  · simp only [Store.set_def, true_and, e2, ite_false]; exact hz a b ha hb e hne

/-- The zeroing's own: the frame of the page before `pg` cut to `z`. -/
theorem pp_dirty_page {s : Sys n} {m pg z a0 b0 : Nat} (ha0 : a0 < 512) (hb0 : b0 < 512)
    (e0 : a0 * 512 + b0 + 1 = pg) :
    PP (s.g.set "fdirty" (pathF s.g m a0 b0) z) m pg z := by
  intro a b ha hb e hne
  obtain ⟨ea, eb⟩ := pp_at hb hb0 e e0
  subst ea; subst eb
  have w3 : ∀ i, (s.g.set "fdirty" (pathF s.g m a b) z) "proot" i = s.g "proot" i := fun i => by
    simp [Store.set_def]
  have w4 : ∀ i, (s.g.set "fdirty" (pathF s.g m a b) z) "slot" i = s.g "slot" i := fun i => by
    simp [Store.set_def]
  have ep : pathF (s.g.set "fdirty" (pathF s.g m a b) z) m a b = pathF s.g m a b := by
    unfold pathF; simp only [w3, w4]
  rw [ep]; simp [Store.set_def]

/-- A slot cleared keeps it. -/
theorem pp_slot_clear {s : Sys n} (h : Inv s) {m pg z j : Nat} (hj : 512 ≤ j) (hz : PP s.g m pg z) :
    PP (s.g.set "slot" j 0) m pg z := by
  intro a b ha hb e hne
  have w3 : ∀ i, (s.g.set "slot" j 0) "proot" i = s.g "proot" i := fun i => by simp [Store.set_def]
  have w8 : ∀ i, (s.g.set "slot" j 0) "fdirty" i = s.g "fdirty" i := fun i => by simp [Store.set_def]
  have e4 : ∀ x, (s.g.set "slot" j 0) "slot" x = if x = j then 0 else s.g "slot" x := fun x => by
    simp [Store.set_def]
  unfold pathF at hne ⊢
  simp only [w3, w8] at hne ⊢
  by_cases e1 : sl (s.g "proot" m) a = j
  · exfalso
    have hR : (s.g.set "slot" j 0) "slot" (sl (s.g "proot" m) a) = 0 := by rw [e4]; simp [e1]
    rw [hR] at hne
    have : sl 0 b ≠ j := by unfold sl; omega
    rw [e4] at hne; simp only [this, ite_false] at hne
    exact hne (h.slot0 _ (by unfold sl; omega))
  · have hR : (s.g.set "slot" j 0) "slot" (sl (s.g "proot" m) a) = s.g "slot" (sl (s.g "proot" m) a) := by
      rw [e4]; simp [e1]
    rw [hR] at hne ⊢
    by_cases e2 : sl (s.g "slot" (sl (s.g "proot" m) a)) b = j
    · exfalso; rw [e4] at hne; simp [e2] at hne
    · have hL : (s.g.set "slot" j 0) "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) =
          s.g "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) := by rw [e4]; simp [e2]
      rw [hL] at hne ⊢
      exact hz a b ha hb e hne

/-- A slot of a frame no page is read through (one in a hand) set:
keeps it. -/
theorem pp_slot_free {s : Sys n} (h : Inv s) {m pg z f0 i0 u : Nat} (hf0 : f0 ≠ 0) (hi : i0 < 512)
    (hr : ∀ m, m < 3 → s.g "proot" m ≠ f0) (hs : ∀ j, s.g "slot" j ≠ f0) (hz : PP s.g m pg z) :
    PP (s.g.set "slot" (sl f0 i0) u) m pg z := by
  intro a b ha hb e hne
  have w3 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "proot" i = s.g "proot" i := fun i => by simp [Store.set_def]
  have w8 : ∀ i, (s.g.set "slot" (sl f0 i0) u) "fdirty" i = s.g "fdirty" i := fun i => by simp [Store.set_def]
  have e4 : ∀ x, (s.g.set "slot" (sl f0 i0) u) "slot" x = if x = sl f0 i0 then u else s.g "slot" x :=
    fun x => by simp [Store.set_def]
  unfold pathF at hne ⊢
  simp only [w3, w8] at hne ⊢
  have n1 : sl (s.g "proot" m) a ≠ sl f0 i0 := fun e => by
    have : s.g "proot" m = f0 := (sl_inj ha hi e).1
    by_cases hm : m < 3
    · exact hr m hm this
    · have := h.rd m; rw [‹s.g "proot" m = f0›] at this; exact hm (this hf0)
  have hR : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "proot" m) a) = s.g "slot" (sl (s.g "proot" m) a) := by
    rw [e4]; simp [n1]
  rw [hR] at hne ⊢
  have n2 : sl (s.g "slot" (sl (s.g "proot" m) a)) b ≠ sl f0 i0 := fun e => hs _ (sl_inj hb hi e).1
  have hL : (s.g.set "slot" (sl f0 i0) u) "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) =
      s.g "slot" (sl (s.g "slot" (sl (s.g "proot" m) a)) b) := by rw [e4]; simp [n2]
  rw [hL] at hne ⊢
  exact hz a b ha hb e hne

/-! ### The partial leaf's tail across the cut's stores -/

/-- TailClear reads the root words and the slots alone. -/
theorem tc_side {g g' : Store} {m hi lo : Nat}
    (hp : ∀ i, g' "proot" i = g "proot" i) (hs : ∀ i, g' "slot" i = g "slot" i) (hz : TailClear g m hi lo) :
    TailClear g' m hi lo := by
  intro i h1 h2
  unfold pathF
  simp only [hp, hs]
  exact hz i h1 h2

/-- A slot set that is not the root's slot `hi` and no slot of the
leaf there keeps it. -/
theorem tc_slot {g : Store} {m hi lo j u : Nat} (hR : j ≠ sl (g "proot" m) hi)
    (hL : ∀ i, i < 512 → j ≠ sl (g "slot" (sl (g "proot" m) hi)) i) (hz : TailClear g m hi lo) :
    TailClear (g.set "slot" j u) m hi lo := by
  intro i h1 h2
  have w3 : (g.set "slot" j u) "proot" m = g "proot" m := by simp [Store.set_def]
  have e1 : (g.set "slot" j u) "slot" (sl (g "proot" m) hi) = g "slot" (sl (g "proot" m) hi) := by
    simp [Store.set_def, Ne.symm hR]
  have e2 : (g.set "slot" j u) "slot" (sl (g "slot" (sl (g "proot" m) hi)) i) =
      g "slot" (sl (g "slot" (sl (g "proot" m) hi)) i) := by simp [Store.set_def, Ne.symm (hL i h2)]
  unfold pathF
  rw [w3, e1, e2]
  exact hz i h1 h2

/-- A slot of a frame in a hand set: keeps every node's tail. -/
theorem tc_slot_hand {s : Sys n} (h : Inv s) {k : Fin n} {m hi lo f0 i0 u : Nat} (hf0 : f0 ≠ 0)
    (hm : f0 ∈ heldF (s.cpu k)) (hi0 : i0 < 512) (hhi : hi < 512) (hz : TailClear s.g m hi lo) :
    TailClear (s.g.set "slot" (sl f0 i0) u) m hi lo := by
  have ho := h.held_only hf0 hm
  refine tc_slot (fun e => ?_) (fun i hi' e => ?_) hz
  · have := sl_inj hi0 hhi e
    by_cases hm3 : m < 3
    · exact ho.1 m hm3 this.1.symm
    · have := h.rd m; rw [← ‹f0 = s.g "proot" m ∧ i0 = hi›.1] at this; exact hm3 (this hf0)
  · exact ho.2.1 _ (sl_inj hi0 hi' e).1.symm

/-- A root's slot past `hi` cleared: keeps the tail of leaf `hi`. -/
theorem tc_slot_root {s : Sys n} (h : Inv s) {m hi lo hh : Nat} (hm : m < 3) (hr : s.g "proot" m ≠ 0)
    (hlt : hi < hh) (hh5 : hh < 512) (hz : TailClear s.g m hi lo) :
    TailClear (s.g.set "slot" (sl (s.g "proot" m) hh) 0) m hi lo := by
  refine tc_slot (fun e => ?_) (fun i hi' e => ?_) hz
  · have := (sl_inj hh5 (by omega) e).2; omega
  · have e2 := (sl_inj hh5 hi' e).1
    by_cases hL : s.g "slot" (sl (s.g "proot" m) hi) = 0
    · rw [hL] at e2; exact hr e2
    · exact (h.root_only hr hm rfl).2.1 _ e2.symm

/-- TailClear and RootClear for a node with no root. -/
theorem tc_noroot {s : Sys n} (h : Inv s) {m hi lo : Nat} (hhi : hi < 512) (hr : s.g "proot" m = 0) :
    TailClear s.g m hi lo := by
  intro i _ h2
  unfold pathF; rw [hr, h.slot0 (sl 0 hi) (by unfold sl; omega)]; exact h.slot0 _ (by unfold sl; omega)

theorem rc_noroot {s : Sys n} (h : Inv s) {m j0 : Nat} (hr : s.g "proot" m = 0) : RootClear s.g m j0 := by
  intro j _ h2
  rw [hr]; exact h.slot0 _ (by unfold sl; omega)

/-- A store no clause of the cut reads through: TailClear kept. -/
theorem tc_set_other {g : Store} {m hi lo : Nat} {w : String} {j x : Nat} (h1 : w ≠ "proot") (h2 : w ≠ "slot")
    (hz : TailClear g m hi lo) : TailClear (g.set w j x) m hi lo :=
  tc_side (fun i => by simp [Store.set_def, Ne.symm h1]) (fun i => by simp [Store.set_def, Ne.symm h2]) hz

/-- A store not of a root word, a slot or a ghost bound: PP kept. -/
theorem pp_set_other {g : Store} {m pg z : Nat} {w : String} {j x : Nat} (h1 : w ≠ "proot") (h2 : w ≠ "slot")
    (h3 : w ≠ "fdirty") (hz : PP g m pg z) : PP (g.set w j x) m pg z :=
  pp_side (fun i => by simp [Store.set_def, Ne.symm h1]) (fun i => by simp [Store.set_def, Ne.symm h2])
    (fun i => by simp [Store.set_def, Ne.symm h3]) hz

/-- A slot's word names a frame of a kind, so at most NF. -/
theorem Inv.slot_le4 {s : Sys n} (h : Inv s) (j : Nat) : s.g "slot" j ≤ 4 := by
  by_cases e : s.g "slot" j = 0
  · omega
  · have hk : s.g "fkind" (s.g "slot" j) ≠ 0 := by
      rcases h.k2 j e with ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] <;> decide
    exact (h.kb _ hk).2

/-- A holder's store of its node's root word. -/
theorem Inv.rootw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc)
    (hu : u ≠ 0 → s.g "fkind" u = 1)
    (hus : ∀ i, i < 512 → s.g "slot" (sl u i) = 0)
    (hk : CpuOK (s.g.set "proot" ((s.cpu k).l "n") u) c')
    (heq : ∀ f, 1 ≤ f → (heldF (s.cpu k)).count f + (if s.g "proot" ((s.cpu k).l "n") = f then 1 else 0) =
      (heldF c').count f + (if u = f then 1 else 0))
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := s.g.set "proot" ((s.cpu k).l "n") u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "proot" → ∀ i, (s.g.set "proot" ((s.cpu k).l "n") u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  have w1 := hs "fown" (by decide)
  have w2 := hs "fkind" (by decide)
  have w4 := hs "slot" (by decide)
  have w7 := hs "psize" (by decide)
  have w8 := hs "fdirty" (by decide)
  have nb := (h.cpu k).nb (by unfold heldP at hh; omega)
  have pp : ∀ m, m ≠ (s.cpu k).l "n" → (s.g.set "proot" ((s.cpu k).l "n") u) "proot" m = s.g "proot" m :=
    fun m hm => by simp [Store.set_def, hm]
  have pe : (s.g.set "proot" ((s.cpu k).l "n") u) "proot" ((s.cpu k).l "n") = u := by simp [Store.set_def]
  refine h.gen k c' _ hid hk
    (h.others k _ (fun c _ => hs _ (by decide) _) (fun c _ _ => hs _ (by decide) _)
      (fun m e => ⟨hh, Classical.byContradiction (fun hne => e (pp m hne))⟩)
      (fun j e => absurd (w4 j) e) (fun f e => absurd (w2 f) e)
      (fun m e => absurd (w7 m) e) (fun f e => absurd (w8 f) e))
    (fun f => by rw [w1]; exact h.fb f) (fun f => by rw [w1, w2]; exact h.kz f)
    (fun f => by rw [w2]; exact h.kb f) (fun m hm => ?_) (fun j => by rw [w4, w2, w2]; exact h.k2 j)
    (fun f hf => ?_) ?_ (fun m hm => ?_) (by rw [hs _ (by decide), hs _ (by decide), hs _ (by decide), hC.2])
    (fun f => by rw [w1, w8]; exact h.fd0 f) (fun f => by rw [w8]; exact h.fdb f)
    (zp_root h _ u hus)
  · rw [w2]
    by_cases e : m = (s.cpu k).l "n"
    · rw [e, pe] at hm ⊢; exact hu hm
    · rw [pp m e] at hm ⊢; exact h.k1 m hm
  · have e := heq f hf
    have cs := countBelow_set s.g "proot" f ((s.cpu k).l "n") u 3 (by omega)
    rw [w1, countBelow_congr 2560 (fun i _ => w4 i)]
    omega
  · rw [hs _ (by decide), hC.1, countBelow_congr 5 (fun i _ => w2 i)]
  · by_cases e : m = (s.cpu k).l "n"
    · rw [e]; omega
    · rw [pp m e] at hm; exact h.rd m hm

/-- A store of a slot of a frame the CPU controls. -/
theorem Inv.slotw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (f0 i0 u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hf0 : f0 ≠ 0) (hi : i0 < 512) (hb : f0 ≤ 4)
    (hc : ctl s.g (s.cpu k) f0)
    (hu : u ≠ 0 → (s.g "fkind" f0 = 1 ∧ s.g "fkind" u = 2) ∨ (s.g "fkind" f0 = 2 ∧ s.g "fkind" u = 3))
    (hzp : ∀ m, ZPat (s.g.set "slot" (sl f0 i0) u) m ((s.g.set "slot" (sl f0 i0) u) "psize" m))
    (hk : CpuOK (s.g.set "slot" (sl f0 i0) u) c')
    (heq : ∀ f, 1 ≤ f → (heldF (s.cpu k)).count f + (if s.g "slot" (sl f0 i0) = f then 1 else 0) =
      (heldF c').count f + (if u = f then 1 else 0))
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := s.g.set "slot" (sl f0 i0) u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "slot" → ∀ i, (s.g.set "slot" (sl f0 i0) u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  have w1 := hs "fown" (by decide)
  have w2 := hs "fkind" (by decide)
  have w3 := hs "proot" (by decide)
  have w7 := hs "psize" (by decide)
  have w8 := hs "fdirty" (by decide)
  have pp : ∀ j, j ≠ sl f0 i0 → (s.g.set "slot" (sl f0 i0) u) "slot" j = s.g "slot" j :=
    fun j hj => by simp [Store.set_def, hj]
  have pe : (s.g.set "slot" (sl f0 i0) u) "slot" (sl f0 i0) = u := by simp [Store.set_def]
  refine h.gen k c' _ hid hk
    (h.others k _ (fun c _ => hs _ (by decide) _) (fun c _ _ => hs _ (by decide) _)
      (fun m e => absurd (w3 m) e)
      (fun j e => ⟨f0, i0, hf0, hi, Classical.byContradiction (fun hne => e (pp j hne)), hc⟩)
      (fun f e => absurd (w2 f) e) (fun m e => absurd (w7 m) e) (fun f e => absurd (w8 f) e))
    (fun f => by rw [w1]; exact h.fb f) (fun f => by rw [w1, w2]; exact h.kz f)
    (fun f => by rw [w2]; exact h.kb f) (fun m => by rw [w3, w2]; exact h.k1 m) (fun j hj => ?_)
    (fun f hf => ?_) ?_ (fun m => by rw [w3]; exact h.rd m)
    (by rw [hs _ (by decide), hs _ (by decide), hs _ (by decide), hC.2]) (fun f => by rw [w1, w8]; exact h.fd0 f)
    (fun f => by rw [w8]; exact h.fdb f) hzp
  · rw [w2, w2]
    by_cases e : j = sl f0 i0
    · rw [e, pe] at hj ⊢
      have e2 : sl f0 i0 / 512 = f0 := by unfold sl; omega
      rw [e2]; exact hu hj
    · rw [pp j e] at hj ⊢; exact h.k2 j hj
  · have e := heq f hf
    have cs := countBelow_set s.g "slot" f (sl f0 i0) u 2560 (by unfold sl; omega)
    rw [w1, countBelow_congr 3 (fun i _ => w3 i)]
    omega
  · rw [hs _ (by decide), hC.1, countBelow_congr 5 (fun i _ => w2 i)]

/-- A store of the mount's charge. -/
theorem Inv.quota {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hs : ∀ w, w ≠ "used" → w ≠ "room" → w ≠ "limit" → ∀ i, g' w i = s.g w i)
    (hk : CpuOK g' c')
    (hF : ∀ f, 1 ≤ f → (heldF c').count f = (heldF (s.cpu k)).count f)
    (hch : g' "used" 0 + chg (s.cpu k) = s.g "used" 0 + chg c')
    (hlm : g' "used" 0 + g' "room" 0 + heldRoom c' + s.g "limit" 0 =
      s.g "used" 0 + s.g "room" 0 + heldRoom (s.cpu k) + g' "limit" 0) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have w1 := hs "fown" (by decide) (by decide) (by decide)
  have w2 := hs "fkind" (by decide) (by decide) (by decide)
  have w3 := hs "proot" (by decide) (by decide) (by decide)
  have w4 := hs "slot" (by decide) (by decide) (by decide)
  have w7 := hs "psize" (by decide) (by decide) (by decide)
  have w8 := hs "fdirty" (by decide) (by decide) (by decide)
  refine h.gen k c' _ hid hk
    (h.others k _ (fun c _ => hs _ (by decide) (by decide) (by decide) _) (fun c _ _ => hs _ (by decide) (by decide) (by decide) _)
      (fun m e => absurd (w3 m) e) (fun j e => absurd (w4 j) e) (fun f e => absurd (w2 f) e)
      (fun m e => absurd (w7 m) e) (fun f e => absurd (w8 f) e))
    (fun f => by rw [w1]; exact h.fb f) (fun f => by rw [w1, w2]; exact h.kz f)
    (fun f => by rw [w2]; exact h.kb f) (fun m => by rw [w3, w2]; exact h.k1 m)
    (fun j => by rw [w4, w2, w2]; exact h.k2 j) (fun f hf => ?_) ?_ (fun m => by rw [w3]; exact h.rd m)
    hlm (fun f => by rw [w1, w8]; exact h.fd0 f)
    (fun f => by rw [w8]; exact h.fdb f) (fun m => by rw [w7]; exact zpat_congr w3 w4 w8 (h.zp m))
  · rw [w1, hF f hf, countBelow_congr 3 (fun i _ => w3 i), countBelow_congr 2560 (fun i _ => w4 i)]
  · rw [countBelow_congr 5 (fun i _ => w2 i)]; omega

/-- A store of a frame's ghost byte bound: of a frame in the CPU's
hand, or of a page of its node under the lock. -/
theorem Inv.dirtyw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (f0 u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hf0 : f0 ≠ 0) (hc : f0 ∈ heldF (s.cpu k) ∨ pctl s.g (s.cpu k) f0)
    (hub : u ≤ 4096) (hfd0 : s.g "fown" f0 = 0 → u = 0)
    (hzp : ∀ m, ZPat (s.g.set "fdirty" f0 u) m ((s.g.set "fdirty" f0 u) "psize" m))
    (hk : CpuOK (s.g.set "fdirty" f0 u) c')
    (hF : ∀ f, 1 ≤ f → (heldF c').count f = (heldF (s.cpu k)).count f)
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := s.g.set "fdirty" f0 u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "fdirty" → ∀ i, (s.g.set "fdirty" f0 u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  have w1 := hs "fown" (by decide)
  have w2 := hs "fkind" (by decide)
  have w3 := hs "proot" (by decide)
  have w4 := hs "slot" (by decide)
  have w7 := hs "psize" (by decide)
  have pd : ∀ f, f ≠ f0 → (s.g.set "fdirty" f0 u) "fdirty" f = s.g "fdirty" f :=
    fun f hf => by simp [Store.set_def, hf]
  refine h.gen k c' _ hid hk
    (h.others k _ (fun c _ => hs _ (by decide) _) (fun c _ _ => hs _ (by decide) _)
      (fun m e => absurd (w3 m) e) (fun j e => absurd (w4 j) e) (fun f e => absurd (w2 f) e)
      (fun m e => absurd (w7 m) e)
      (fun f e => by
        by_cases e2 : f = f0
        · rw [e2]; exact ⟨hf0, hc⟩
        · exact absurd (pd f e2) e))
    (fun f => by rw [w1]; exact h.fb f) (fun f => by rw [w1, w2]; exact h.kz f)
    (fun f => by rw [w2]; exact h.kb f) (fun m => by rw [w3, w2]; exact h.k1 m)
    (fun j => by rw [w4, w2, w2]; exact h.k2 j) (fun f hf => ?_) ?_ (fun m => by rw [w3]; exact h.rd m)
    (by rw [hs _ (by decide), hs _ (by decide), hs _ (by decide), hC.2]) (fun f hf => ?_) (fun f => ?_) hzp
  · rw [w1, hF f hf, countBelow_congr 3 (fun i _ => w3 i), countBelow_congr 2560 (fun i _ => w4 i)]
  · rw [hs _ (by decide), hC.1, countBelow_congr 5 (fun i _ => w2 i)]
  · rw [w1] at hf
    by_cases e2 : f = f0
    · subst e2; simp [Store.set_def, hfd0 hf]
    · rw [pd f e2]; exact h.fd0 f hf
  · by_cases e2 : f = f0
    · subst e2; simp [Store.set_def, hub]
    · rw [pd f e2]; exact h.fdb f

/-- A holder's store of its node's size. -/
theorem Inv.sizew {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hh : heldP (s.cpu k).pc)
    (hzp : ZPat s.g ((s.cpu k).l "n") u)
    (hk : CpuOK (s.g.set "psize" ((s.cpu k).l "n") u) c')
    (hF : ∀ f, 1 ≤ f → (heldF c').count f = (heldF (s.cpu k)).count f)
    (hC : chg c' = chg (s.cpu k) ∧ heldRoom c' = heldRoom (s.cpu k)) :
    Inv { g := s.g.set "psize" ((s.cpu k).l "n") u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w, w ≠ "psize" → ∀ i, (s.g.set "psize" ((s.cpu k).l "n") u) w i = s.g w i :=
    fun w hw i => by simp [Store.set_def, hw]
  have w1 := hs "fown" (by decide)
  have w2 := hs "fkind" (by decide)
  have w3 := hs "proot" (by decide)
  have w4 := hs "slot" (by decide)
  have w8 := hs "fdirty" (by decide)
  have pp : ∀ m, m ≠ (s.cpu k).l "n" → (s.g.set "psize" ((s.cpu k).l "n") u) "psize" m = s.g "psize" m :=
    fun m hm => by simp [Store.set_def, hm]
  have pe : (s.g.set "psize" ((s.cpu k).l "n") u) "psize" ((s.cpu k).l "n") = u := by simp [Store.set_def]
  refine h.gen k c' _ hid hk
    (h.others k _ (fun c _ => hs _ (by decide) _) (fun c _ _ => hs _ (by decide) _)
      (fun m e => absurd (w3 m) e) (fun j e => absurd (w4 j) e) (fun f e => absurd (w2 f) e)
      (fun m e => ⟨hh, Classical.byContradiction (fun hne => e (pp m hne))⟩) (fun f e => absurd (w8 f) e))
    (fun f => by rw [w1]; exact h.fb f) (fun f => by rw [w1, w2]; exact h.kz f)
    (fun f => by rw [w2]; exact h.kb f) (fun m => by rw [w3, w2]; exact h.k1 m)
    (fun j => by rw [w4, w2, w2]; exact h.k2 j) (fun f hf => ?_) ?_ (fun m => by rw [w3]; exact h.rd m)
    (by rw [hs _ (by decide), hs _ (by decide), hs _ (by decide), hC.2]) (fun f => by rw [w1, w8]; exact h.fd0 f)
    (fun f => by rw [w8]; exact h.fdb f) (fun m => ?_)
  · rw [w1, hF f hf, countBelow_congr 3 (fun i _ => w3 i), countBelow_congr 2560 (fun i _ => w4 i)]
  · rw [hs _ (by decide), hC.1, countBelow_congr 5 (fun i _ => w2 i)]
  · by_cases e : m = (s.cpu k).l "n"
    · rw [e, pe]; exact zpat_congr w3 w4 w8 hzp
    · rw [pp m e]; exact zpat_congr w3 w4 w8 (h.zp m)

/-! ## The closers of a step's cases -/

theorem count_ite (p : Prop) {_ : Decidable p} (x : Nat) (L M : List Nat) :
    List.count x (if p then L else M) = if p then List.count x L else List.count x M := by
  by_cases hp : p <;> simp [hp]

set_option hygiene false in
/-- The stepping CPU's clauses at the old pc, as facts. -/
macro "kfacts" : tactic =>
  `(tactic| (have hk := h.cpu k
             have hidk := h.ids k
             obtain ⟨c_cur, c_me, c_self, c_lp, c_holdsH, c_holdsT, c_n5, c_nb, c_tf0, c_hl, c_f1, c_f2, c_f3, c_f4, c_m1, c_m2, c_m3, c_m3k, c_m3s, c_m4, c_mE, c_m5, c_m6, c_m7, c_m8, c_m8k, c_m8s, c_m9, c_m10, c_m11, c_m12, c_m13, c_m13k, c_rz, c_okz, c_ok1, c_okr, c_ul, c_reserve, c_drain, c_publish, c_rb, c_lb, c_pb, c_z1, c_z2, c_z3, c_zd, c_t6j, c_t11j, c_dz, c_hb, c_wa, c_w1, c_w2, c_w3, c_w4, c_w4b, c_w4c, c_w5, c_w6, c_w7, c_w8, c_w9, c_w10, c_r0, c_tlo, c_tz, c_tpg, c_tpz, c_t154, c_tz0, c_tzn, c_tns, c_tsz, c_tsh, c_tzz, c_tph, c_t163, c_t165, c_t166, c_t167, c_t168, c_tpp, c_zb, c_z171, c_z172, c_z173, c_z174, c_z175, c_z176, c_t182, c_zz, c_cw0, c_cb, c_c1, c_c2, c_c3, c_cwz, c_pl1, c_c3b, c_pl1b, c_pl1c, c_pl2, c_pl3, c_pl3b, c_pl4j, c_pl4, c_pl4k, c_pl4z, c_pl4d, c_P1, c_P2a, c_P2b, c_c4, c_c5, c_c6j, c_c6, c_c6k, c_c6w, c_c7, c_c7a, c_c7b, c_c7j, c_c7c, c_c7k, c_c7z, c_c7d, c_c8, c_c8k, c_c9, c_wk, c_ws, c_ws2, c_zpn, c_t1, c_t1k, c_t2, c_t3, c_t4, c_t5, c_t6, c_t6k, c_t7, c_t8, c_t9, c_t10, c_t11, c_t11k, c_t12k, c_t12d, c_t13k, c_t13d, c_t14k, c_t14d⟩ := hk))

set_option hygiene false in
/-- The stepping CPU's clauses at the new pc, from those at the old. -/
macro "ecl " hp:ident : tactic =>
  `(tactic| (kfacts
             cut_clauses2 [$hp:ident, upd_apply, Store.set_def, heldP, testP, meP, selfP, lpP, heldF, sl,
               Nat.reduceAdd, Nat.reduceMul, String.reduceEq] <;>
               (first | assumption | omega | (by_cases hv : v < 2 <;> simp [hv] <;> omega) |
                 (by_cases hv : v < 5 <;> simp [hv] <;> omega) |
                 (by_cases hv : v < 4096 <;> simp [hv] <;> omega) |
                 (by_cases hv : v < 4097 <;> simp [hv] <;> omega) |
                 (simp only [decide_eq_true_eq] at hc; exact hc) |
                 (simp_all; done) | (simp_all <;> omega) | skip)))

set_option hygiene false in
/-- The frames in hand, before against after, `f` introduced. -/
macro "hcore " hp:ident : tactic =>
  `(tactic| (
    (try simp only [Store.set_def, String.reduceEq, true_and, false_and, ite_false]) <;>
    (try simp only [heldF, chg, chgP, decP, $hp:ident, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and,
      and_true, false_and, and_false, or_false, false_or, or_true, true_or, ite_true, ite_false, ne_eq,
      not_true_eq_false, not_false_eq_true]) <;>
    (try simp only [upd_apply, String.reduceEq, ite_true, ite_false, List.count_cons, List.count_nil,
      List.count_append, List.nil_append, List.append_nil, List.cons_append, List.singleton_append, beq_iff_eq,
      count_ite, Nat.add_zero, Nat.zero_add]) <;>
      (repeat' split) <;> (first | omega | (subst_vars; omega) | (simp_all; done) | (simp_all <;> omega))))

set_option hygiene false in
/-- The stepping CPU's facts a count's step reads, at the pc. -/
macro "pulls " hp:ident : tactic =>
  `(tactic| (
             have c_rz := (h.cpu k).rz
             have c_okz := (h.cpu k).okz
             have c_ok1 := (h.cpu k).ok1
             have c_okr := (h.cpu k).okr
             have c_t1 := (h.cpu k).t1
             have c_t6 := (h.cpu k).t6
             have c_t11 := (h.cpu k).t11
             have c_m3 := (h.cpu k).m3
             have c_m8 := (h.cpu k).m8
             have c_m13 := (h.cpu k).m13
             have c_pl4 := (h.cpu k).pl4
             have c_c6 := (h.cpu k).c6
             have c_c7c := (h.cpu k).c7c
             have c_c9 := (h.cpu k).c9
             have c_r0 := (h.cpu k).r0
             have c_c6w := (h.cpu k).c6w
             have c_cwz := (h.cpu k).cwz
             simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
               true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true,
               true_or] at c_rz c_okz c_ok1 c_okr c_t1 c_t6 c_t11 c_m3 c_m8 c_m13 c_pl4 c_c6 c_c7c c_c9 c_r0 c_c6w c_cwz))

set_option hygiene false in
macro "hF0 " hp:ident : tactic =>
  `(tactic| (intro f hf
             pulls $hp
             hcore $hp))

set_option hygiene false in
macro "room0 " hp:ident : tactic =>
  `(tactic| (simp [heldRoom, refund, $hp:ident, upd_apply] <;> omega))

set_option hygiene false in
macro "hC0 " hp:ident : tactic =>
  `(tactic| (constructor
             · pulls $hp
               hcore $hp
             · room0 $hp))

set_option hygiene false in
macro "efr" : tactic =>
  `(tactic| first | (intro w i _; rfl) | (intro w i h1; simp [Store.set_def, h1]; done))

set_option hygiene false in
/-- What is left of a quiet step once the state is explicit. -/
macro "mq " hp:ident : tactic =>
  `(tactic| (refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_
             · efr
             · ecl $hp
             · hF0 $hp
             · hC0 $hp))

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
               refine Inv.acq h k _ rfl hc ?_ ?_ ?_
               · ecl $hp
               · hF0 $hp
               · hC0 $hp
             · simp only [hc, ite_false]
               mq $hp))

set_option hygiene false in
/-- A release. -/
macro "mrel " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.rel h k _ rfl (by simp [heldP, $hp:ident]) ?_ ?_ ?_
             · ecl $hp
             · hF0 $hp
             · hC0 $hp))

set_option hygiene false in
/-- pc 0: a CPU names its thread. -/
macro "mboot " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.boot h k _ _ rfl ?_ ?_ ?_
             · ecl $hp
             · hF0 $hp
             · hC0 $hp))

set_option hygiene false in
/-- A quiet step with the case's own closing of what `ecl` leaves. -/
macro "mqw " hp:ident t:tactic : tactic =>
  `(tactic| (refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_
             · efr
             · (ecl $hp) <;> ($t:tactic)
             · hF0 $hp
             · hC0 $hp))

set_option hygiene false in
macro "mlocw " hp:ident t:tactic : tactic =>
  `(tactic| (step_simp $hp prog_eq
             mqw $hp $t))

set_option hygiene false in
/-- A branch with the case's own closing, `hc` the arm's. -/
macro "mbrw " hp:ident t:tactic : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;>
             (try (rename_i hc
                   first | (replace hc := of_decide_eq_true hc)
                         | (replace hc := show ¬ _ from fun hx => hc (decide_eq_true hx))
                         | (simp at hc) | skip)) <;>
             mqw $hp $t))

end Files.TmpfsPages
