-- Copyright 2026 Pebblebed Management Company, LLC.
import files.unixname
import model.Cut
import model.Count
import model.TSO

/-!
# files/unixname_inv.lean

The invariant of files/unixname.lean's program, the lemmas a step
uses and the closers of files/unixname_step.lean's cases.

`Inv` is, of every state:

* `cpu`: each CPU's facts by pc (`CpuOK`): the lock's (who owns it);
  what a record's owner knows of its record (`own`, `ownh`: its
  state word is the owner's token; `fresh`: claimed and not yet
  published, it has no name, no backlog and no connection; `ck0`,
  `cb0`, `dlt`, `dle`, `dz`, `d104`: unpublished at its close, and
  how far its drain has got); what a holder of the lock has read of
  the names, which stays so until its release (`bsl`, `bse`, `b37`,
  `b40`: no record scanned so far has the key; `cf`: the record
  found is published under the key); and the tests' facts.
* `uq`: no two published records have one key.
* `dead`: a free record has no name, no backlog and no connection.
* `eq`: the count's equation: a pair's count is the references kept
  elsewhere, the cells that name it, and what the CPUs hold
  (`holds`).

Who writes what, which is what the frame (`CpuOK.frame`) is made of:
a record's state word is written by the claim of a free record and
by its owner; its name by its owner inside a section of the lock;
its backlog by its owner; a cell is emptied by anyone, and filled
only in a record that is published.

The clauses are run on executions by files/unixname_sim.py, which
reads the program from files/unixname.lean and has the clauses by
hand under the names here.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Unixname
open Model

variable {n : Nat}

/-! ## Roles by pc -/

/-- The test of an acquire's exchange. -/
abbrev testP (p : Nat) : Prop := p = 24 ∨ p = 69 ∨ p = 155 ∨ p = 214
/-- Inside a section of the name lock, past the exchange's test. -/
abbrev heldP (p : Nat) : Prop :=
  p = 25 ∨ (28 ≤ p ∧ p ≤ 42) ∨ p = 70 ∨ (73 ≤ p ∧ p ≤ 75) ∨ p = 156 ∨ (159 ≤ p ∧ p ≤ 198) ∨
    p = 215 ∨ (218 ≤ p ∧ p ≤ 238)
abbrev scanP (p : Nat) : Prop := 222 ≤ p ∧ p ≤ 236
abbrev meP (p : Nat) : Prop :=
  (21 ≤ p ∧ p ≤ 27) ∨ (66 ≤ p ∧ p ≤ 72) ∨ (152 ≤ p ∧ p ≤ 158) ∨ (211 ≤ p ∧ p ≤ 217)
abbrev selfP (p : Nat) : Prop :=
  (22 ≤ p ∧ p ≤ 27) ∨ (67 ≤ p ∧ p ≤ 72) ∨ (153 ≤ p ∧ p ≤ 158) ∨ (212 ≤ p ∧ p ≤ 217)
abbrev lpP (p : Nat) : Prop :=
  (20 ≤ p ∧ p ≤ 27) ∨ (65 ≤ p ∧ p ≤ 72) ∨ (151 ≤ p ∧ p ≤ 158) ∨ (210 ≤ p ∧ p ≤ 217)

/-- This CPU's thread owns the name lock. -/
def holding (c : Cpu) : Prop := heldP c.pc ∨ (testP c.pc ∧ c.l "old" = 0)

/-- The record `r` is this CPU's: from the claim to the free, or to
its place in the hand. -/
def ownP (c : Cpu) : Prop :=
  (c.pc = 10 ∧ c.l "ok" = 0) ∨ c.pc = 11 ∨ (16 ≤ c.pc ∧ c.pc ≤ 44) ∨ c.pc = 46 ∨ (64 ≤ c.pc ∧ c.pc ≤ 104)

/-- The record `r` is this CPU's and has never been published. -/
def freshP (c : Cpu) : Prop :=
  (c.pc = 10 ∧ c.l "ok" = 0) ∨ c.pc = 11 ∨ (16 ≤ c.pc ∧ c.pc ≤ 40) ∨
    ((c.pc = 42 ∨ c.pc = 43) ∧ c.l "x" ≠ 0) ∨ c.pc = 44

theorem freshP.own {c : Cpu} (h : freshP c) : ownP c := by
  unfold freshP at h; unfold ownP; omega

/-- The hand's reference is given away: queued, or put. -/
def gone (c : Cpu) : Prop :=
  (c.pc = 192 ∧ c.l "ok" = 0) ∨ c.pc = 193 ∨ c.pc = 194 ∨ c.pc = 203 ∨
    (195 ≤ c.pc ∧ c.pc ≤ 202 ∧ c.l "x" = 0) ∨ ((c.pc = 138 ∨ c.pc = 141) ∧ c.l "sn" = c.l "ov") ∨ c.pc = 142

instance (c : Cpu) : Decidable (gone c) := by unfold gone; exact inferInstance

/-- A pair made or taken back, not yet in the hand. -/
def newP (c : Cpu) : Prop :=
  (c.pc = 112 ∧ c.l "ok" = 0) ∨ c.pc = 113 ∨ (c.pc = 127 ∧ c.l "ok" = c.l "ev") ∨ c.pc = 128

instance (c : Cpu) : Decidable (newP c) := by unfold newP; exact inferInstance

/-- A connection taken out of a cell, in `e`. -/
def eP (c : Cpu) : Prop :=
  c.pc = 81 ∨ c.pc = 82 ∨ c.pc = 86 ∨ c.pc = 87 ∨ c.pc = 98 ∨ c.pc = 99 ∨ c.pc = 103 ∨ (237 ≤ c.pc ∧ c.pc ≤ 242)

instance (c : Cpu) : Decidable (eP c) := by unfold eP; exact inferInstance

/-- A drained connection being put, in `g`. -/
def gP (c : Cpu) : Prop :=
  c.pc = 88 ∨ c.pc = 89 ∨ c.pc = 91 ∨ c.pc = 92 ∨ ((c.pc = 90 ∨ c.pc = 93) ∧ c.l "sn" ≠ c.l "ov")

instance (c : Cpu) : Decidable (gP c) := by unfold gP; exact inferInstance

/-- The references to the pair `x` the CPU holds. -/
def holds (x : Nat) (c : Cpu) : Nat :=
  (if c.l "hp" = x ∧ ¬ gone c then 1 else 0) + (if c.l "hp" = x ∧ c.pc = 115 then 1 else 0) +
  (if c.l "p" = x ∧ newP c then 1 else 0) + (if c.l "e" = x ∧ eP c then 1 else 0) +
  (if c.l "g" = x ∧ gP c then 1 else 0)

/-- Every cell of record `r` is empty. -/
def emptyR (g : Store) (r : Nat) : Prop := ∀ i, i / 32 = r → g "q" i = 0
/-- The cells of record `r` below `j` are empty. -/
def clearTo (g : Store) (r j : Nat) : Prop := ∀ i, i / 32 = r → i % 32 < j → g "q" i = 0
/-- No record 1..j-1 is published under `key`. -/
def noKey (g : Store) (key j : Nat) : Prop := ∀ j', 1 ≤ j' → j' < j → g "nkey" j' ≠ key

theorem noKey.mono {g : Store} {key j j2 : Nat} (h : noKey g key j) (hj : j2 ≤ j) : noKey g key j2 :=
  fun j' h1 h2 => h j' h1 (by omega)

theorem noKey.succ {g : Store} {key j : Nat} (h : noKey g key j) (hk : g "nkey" j ≠ key) : noKey g key (j + 1) :=
  fun j' h1 h2 => by
    by_cases e : j' = j
    · rw [e]; exact hk
    · exact h j' h1 (by omega)

theorem noKey.one (g : Store) (key : Nat) : noKey g key 1 := fun _ h1 h2 => by omega

theorem clearTo.zero (g : Store) (r : Nat) : clearTo g r 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem clearTo.all {g : Store} {r j : Nat} (h : clearTo g r j) (hj : 32 ≤ j) : emptyR g r :=
  fun i hi => h i hi (by have := Nat.mod_lt i (show 0 < 32 by decide); omega)

theorem emptyR.clear {g : Store} {r : Nat} (h : emptyR g r) (j : Nat) : clearTo g r j := fun i hi _ => h i hi

/-- Every occupied cell in the scanned prefix has a stamp at
least as large as the candidate's. A concurrent drain can only
remove cells, never introduce a smaller stamp. -/
def Best (g : Store) (r j hb bs : Nat) : Prop :=
  ∀ i, i < j → g "q" (r * 32 + i) ≠ 0 → hb ≠ 0 ∧ bs ≤ g "qs" (r * 32 + i)

theorem Best.skip {g : Store} {r j hb bs : Nat} (h : Best g r j hb bs)
    (e : g "q" (r * 32 + j) = 0 ∨ (hb ≠ 0 ∧ bs ≤ g "qs" (r * 32 + j))) :
    Best g r (j+1) hb bs := by
  intro i hi hn
  by_cases eq : i = j
  · subst i; exact e.resolve_left hn
  · exact h i (by omega) hn

theorem Best.take {g : Store} {r j hb bs : Nat} (h : Best g r j hb bs)
    (e : hb = 0 ∨ g "qs" (r * 32 + j) < bs) :
    Best g r (j+1) 1 (g "qs" (r * 32 + j)) := by
  intro i hi hn
  by_cases eq : i = j
  · subst i; exact ⟨by decide, Nat.le_refl _⟩
  · have := h i (by omega) hn; omega

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur    : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me     : meP c.pc → c.l "me" = c.id
  self   : selfP c.pc → c.l "self" = c.id + 1
  lp     : lpP c.pc ∨ heldP c.pc → c.l "l" = 0
  holdsH : heldP c.pc → g "owner" (c.l "l") = c.id + 1
  holdsT : testP c.pc → c.l "old" = 0 → g "owner" (c.l "l") = c.id + 1
  tokv   : 7 ≤ c.pc ∧ c.pc ≤ 14 → c.l "tok" = c.id + 1
  h0     : (6 ≤ c.pc ∧ c.pc ≤ 46) ∨ (64 ≤ c.pc ∧ c.pc ≤ 104) → c.l "hr" = 0
  rge    : 8 ≤ c.pc ∧ c.pc ≤ 14 → 1 ≤ c.l "r"
  rlt    : 9 ≤ c.pc ∧ c.pc ≤ 13 → c.l "r" < 65
  own    : ownP c → c.l "r" ≠ 0 → g "nst" (c.l "r") = c.id + 1 ∧ c.l "r" ≤ 64
  ownh   : c.l "hr" ≠ 0 → g "nst" (c.l "hr") = c.id + 1 ∧ c.l "hr" ≤ 64
  hnz    : c.pc = 52 ∨ c.pc = 62 → c.l "hr" ≠ 0
  rh     : (53 ≤ c.pc ∧ c.pc ≤ 57) ∨ c.pc = 63 → c.l "r" = c.l "hr" ∧ c.l "hr" ≠ 0
  fresh  : freshP c → c.l "r" ≠ 0 → g "nkey" (c.l "r") = 0 ∧ g "nbl" (c.l "r") = 0 ∧ emptyR g (c.l "r")
  x39    : c.pc = 39 → c.l "x" ≠ 0
  knz    : (19 ≤ c.pc ∧ c.pc ≤ 41) ∨ (150 ≤ c.pc ∧ c.pc ≤ 191) → c.l "key" ≠ 0
  rnz0   : 17 ≤ c.pc ∧ c.pc ≤ 46 → c.l "r" ≠ 0
  bk     : c.pc = 32 → c.l "k2" = g "nkey" (c.l "j")
  d34    : c.pc = 34 → c.l "dup" ≠ 0
  jl     : 30 ≤ c.pc ∧ c.pc ≤ 36 → 1 ≤ c.l "j"
  bsl    : c.pc = 30 ∨ c.pc = 31 ∨ c.pc = 32 ∨ c.pc = 36 → c.l "dup" = 0 → noKey g (c.l "key") (c.l "j")
  bse    : c.pc = 35 → c.l "dup" = 0 → noKey g (c.l "key") (c.l "j" + 1)
  b37    : c.pc = 37 → c.l "dup" = 0 → noKey g (c.l "key") 65
  b40    : c.pc = 40 → noKey g (c.l "key") 65
  crn    : 64 ≤ c.pc ∧ c.pc ≤ 104 → c.l "r" ≠ 0
  ck0    : 74 ≤ c.pc ∧ c.pc ≤ 104 → g "nkey" (c.l "r") = 0
  cb0    : 75 ≤ c.pc ∧ c.pc ≤ 104 → g "nbl" (c.l "r") = 0
  e0     : c.pc = 78 ∨ c.pc = 79 ∨ c.pc = 80 ∨ c.pc = 83 ∨ c.pc = 84 ∨ c.pc = 85 ∨ c.pc = 95 ∨ c.pc = 96 ∨
             c.pc = 97 ∨ c.pc = 100 ∨ c.pc = 101 ∨ c.pc = 102 → c.l "e" = 0
  e82    : c.pc = 82 ∨ c.pc = 99 → c.l "e" ≠ 0
  dj     : c.pc = 80 ∨ c.pc = 97 → c.l "j" < 32
  dlt    : c.pc = 79 ∨ c.pc = 80 ∨ c.pc = 85 ∨ c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 102 → clearTo g (c.l "r") (c.l "j")
  dle    : c.pc = 81 ∨ c.pc = 83 ∨ c.pc = 84 ∨ c.pc = 98 ∨ c.pc = 100 ∨ c.pc = 101 →
             clearTo g (c.l "r") (c.l "j" + 1)
  dz     : c.pc = 86 ∨ c.pc = 103 → c.l "e" = 0 → emptyR g (c.l "r")
  d104   : c.pc = 104 → emptyR g (c.l "r")
  hp0    : (109 ≤ c.pc ∧ c.pc ≤ 113) ∨ (122 ≤ c.pc ∧ c.pc ≤ 128) ∨ (208 ≤ c.pc ∧ c.pc ≤ 242) → c.l "hp" = 0
  ev2    : c.pc = 126 → c.l "ev" ≠ 0
  ehp    : 148 ≤ c.pc ∧ c.pc ≤ 203 → c.l "e" = c.l "hp"
  cf     : 160 ≤ c.pc ∧ c.pc ≤ 191 → c.l "r" ≠ 0 → g "nkey" (c.l "r") = c.l "key" ∧ c.l "r" ≤ 64
  ck     : c.pc = 163 → c.l "k2" = g "nkey" (c.l "j")
  cjb    : 162 ≤ c.pc ∧ c.pc ≤ 164 → c.l "j" < 65
  c164   : c.pc = 164 → g "nkey" (c.l "j") = c.l "key"
  xnz    : 169 ≤ c.pc ∧ c.pc ≤ 192 → c.l "x" ≠ 0
  x194   : c.pc = 194 → c.l "x" = 0
  rnz    : 170 ≤ c.pc ∧ c.pc ≤ 192 → c.l "r" ≠ 0
  cjb2   : 177 ≤ c.pc ∧ c.pc ≤ 184 → c.l "j" < 32
  cfj    : 174 ≤ c.pc ∧ c.pc ≤ 188 → c.l "hf" ≠ 0 → c.l "fj" < 32
  cfj2   : c.pc = 183 ∨ (189 ≤ c.pc ∧ c.pc ≤ 191) → c.l "fj" < 32
  ar     : 209 ≤ c.pc ∧ c.pc ≤ 236 → c.l "r" ≤ 64
  ajb    : 223 ≤ c.pc ∧ c.pc ≤ 231 → c.l "j" < 32
  ab     : 219 ≤ c.pc ∧ c.pc ≤ 235 → c.l "hb" ≠ 0 → c.l "bj" < 32
  a228   : c.pc = 228 ∨ c.pc = 229 ∨ c.pc = 236 → c.l "bj" < 32
  initB : 219 ≤ c.pc ∧ c.pc ≤ 221 → c.l "hb" = 0
  best : (222 ≤ c.pc ∧ c.pc ≤ 226) ∨ c.pc = 233 → Best g (c.l "r") (c.l "j") (c.l "hb") (c.l "bs")
  nextB : 231 ≤ c.pc ∧ c.pc ≤ 232 ∨ c.pc = 230 → Best g (c.l "r") (c.l "j" + 1) (c.l "hb") (c.l "bs")
  takeB : 227 ≤ c.pc ∧ c.pc ≤ 229 → Best g (c.l "r") (c.l "j" + 1) 1 (c.l "s")
  endB : 234 ≤ c.pc ∧ c.pc ≤ 236 → Best g (c.l "r") 32 (c.l "hb") (c.l "bs")
  readQ : c.pc = 224 → c.l "c" = 0 → g "q" (c.l "r" * 32 + c.l "j") = 0
  readS : 226 ≤ c.pc ∧ c.pc ≤ 228 → c.l "s" = g "qs" (c.l "r" * 32 + c.l "j")
  newJ : c.pc = 228 → c.l "bj" = c.l "j"
  newS : c.pc = 229 → c.l "bs" = c.l "s" ∧ c.l "s" = g "qs" (c.l "r" * 32 + c.l "bj")
  chosen : ((222 ≤ c.pc ∧ c.pc ≤ 227) ∨ (230 ≤ c.pc ∧ c.pc ≤ 236)) → c.l "hb" ≠ 0 →
    c.l "bs" = g "qs" (c.l "r" * 32 + c.l "bj")
  picked : c.pc = 236 → c.l "hb" ≠ 0
  e235   : c.pc = 235 → c.l "e" = 0

structure Inv (s : Sys n) : Prop where
  ids  : ∀ c, (s.cpu c).id = c.val
  cpu  : ∀ c, CpuOK s.g (s.cpu c)
  uq   : ∀ i j, 1 ≤ i → i ≤ 64 → 1 ≤ j → j ≤ 64 → s.g "nkey" i = s.g "nkey" j → s.g "nkey" i ≠ 0 → i = j
  dead : ∀ r, s.g "nst" r = 0 → s.g "nkey" r = 0 ∧ s.g "nbl" r = 0 ∧ emptyR s.g r
  eq   : ∀ x, x ≠ 0 →
    s.g "refs" x = s.g "ext" x + countBelow s.g "q" x 2080 + cpuSum s.cpu (holds x)

theorem holding.owner {g : Store} {c : Cpu} (h : CpuOK g c) (hc : holding c) : g "owner" 0 = c.id + 1 := by
  have l1 : c.l "l" = 0 := by
    rcases hc with hc | ⟨hc, _⟩
    · exact h.lp (Or.inr hc)
    · exact h.lp (Or.inl (by unfold testP at hc; unfold lpP; omega))
  rw [← l1]
  rcases hc with hc | ⟨hc, ho⟩
  · exact h.holdsH hc
  · exact h.holdsT hc ho

/-- Two holders of the lock are one CPU. -/
theorem mutex {s : Sys n} (h : Inv s) (c c' : Fin n) (hc : holding (s.cpu c)) (hc' : holding (s.cpu c')) :
    c = c' := by
  have o1 := holding.owner (h.cpu c) hc
  have o2 := holding.owner (h.cpu c') hc'
  rw [o1, h.ids, h.ids] at o2
  exact Fin.ext (by omega)

/-- A CPU's clauses stand when the words they read do: after a step
of another CPU, whose id is `kid`, that wrote a state word only to
claim a free record or of a record it owns, a name only inside a
section and of a record it owns, a backlog only of a record it owns,
and a cell only to empty it or in a published record. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c) (kid : Nat) (hkid : kid ≠ c.id)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holding c → g' "owner" (c.l "l") = g "owner" (c.l "l"))
    (hnst : ∀ i, g' "nst" i = g "nst" i ∨ g "nst" i = 0 ∨ g "nst" i = kid + 1)
    (hnk : ∀ i, g' "nkey" i = g "nkey" i ∨ (¬ heldP c.pc ∧ g "nst" i = kid + 1))
    (hnb : ∀ i, g' "nbl" i = g "nbl" i ∨ g "nst" i = kid + 1)
    (hq : ∀ i, g' "q" i = g "q" i ∨ g' "q" i = 0 ∨ g "nkey" (i / 32) ≠ 0)
    (hs : scanP c.pc → ∀ i, g' "qs" i = g "qs" i ∧ (g' "q" i = g "q" i ∨ g' "q" i = 0)) :
    CpuOK g' c := by
  have nstE : ∀ i, g "nst" i = c.id + 1 → g' "nst" i = g "nst" i := fun i e => by
    rcases hnst i with e1 | e1 | e1
    · exact e1
    · omega
    · omega
  have nkH : heldP c.pc → ∀ i, g' "nkey" i = g "nkey" i := fun hp i => by
    rcases hnk i with e1 | ⟨e1, _⟩
    · exact e1
    · exact absurd hp e1
  have nkO : ∀ i, g "nst" i = c.id + 1 → g' "nkey" i = g "nkey" i := fun i e => by
    rcases hnk i with e1 | ⟨_, e1⟩
    · exact e1
    · omega
  have nbO : ∀ i, g "nst" i = c.id + 1 → g' "nbl" i = g "nbl" i := fun i e => by
    rcases hnb i with e1 | e1
    · exact e1
    · omega
  have qE : ∀ r, g "nkey" r = 0 → emptyR g r → emptyR g' r := fun r hk he i hi => by
    rcases hq i with e1 | e1 | e1
    · rw [e1]; exact he i hi
    · exact e1
    · rw [hi] at e1; exact absurd hk e1
  have qC : ∀ r j, g "nkey" r = 0 → clearTo g r j → clearTo g' r j := fun r j hk he i hi hj => by
    rcases hq i with e1 | e1 | e1
    · rw [e1]; exact he i hi hj
    · exact e1
    · rw [hi] at e1; exact absurd hk e1
  have nK : heldP c.pc → ∀ key j, noKey g key j → noKey g' key j := fun hp key j hn j' h1 h2 => by
    rw [nkH hp]; exact hn j' h1 h2
  have bf : scanP c.pc → ∀ r j b t, Best g r j b t → Best g' r j b t := by
    intro hp r j b t hb i hi hn
    rw [(hs hp _).1]
    exact hb i hi (by rw [← ((hs hp _).2.resolve_right hn)]; exact hn)
  have ownC : 64 ≤ c.pc ∧ c.pc ≤ 104 → g "nst" (c.l "r") = c.id + 1 := fun hp =>
    (h.own (by unfold ownP; omega) (h.crn hp)).1
  exact
    { cur := fun hp => by rw [hcur]; exact h.cur hp
      me := h.me
      self := h.self
      lp := h.lp
      holdsH := fun hp => by rw [hown (Or.inl hp)]; exact h.holdsH hp
      holdsT := fun hp ho => by rw [hown (Or.inr ⟨hp, ho⟩)]; exact h.holdsT hp ho
      tokv := h.tokv
      h0 := h.h0
      rge := h.rge
      rlt := h.rlt
      own := fun hp hr => by
        obtain ⟨e1, e2⟩ := h.own hp hr
        exact ⟨by rw [nstE _ e1]; exact e1, e2⟩
      ownh := fun hr => by
        obtain ⟨e1, e2⟩ := h.ownh hr
        exact ⟨by rw [nstE _ e1]; exact e1, e2⟩
      hnz := h.hnz
      rh := h.rh
      fresh := fun hp hr => by
        obtain ⟨e1, e2, e3⟩ := h.fresh hp hr
        have o := (h.own hp.own hr).1
        exact ⟨by rw [nkO _ o]; exact e1, by rw [nbO _ o]; exact e2, qE _ e1 e3⟩
      x39 := h.x39
      knz := h.knz
      rnz0 := h.rnz0
      bk := fun hp => by rw [nkH (by unfold heldP; omega)]; exact h.bk hp
      d34 := h.d34
      jl := h.jl
      bsl := fun hp hd => nK (by unfold heldP; omega) _ _ (h.bsl hp hd)
      bse := fun hp hd => nK (by unfold heldP; omega) _ _ (h.bse hp hd)
      b37 := fun hp hd => nK (by unfold heldP; omega) _ _ (h.b37 hp hd)
      b40 := fun hp => nK (by unfold heldP; omega) _ _ (h.b40 hp)
      crn := h.crn
      ck0 := fun hp => by rw [nkO _ (ownC (by omega))]; exact h.ck0 hp
      cb0 := fun hp => by rw [nbO _ (ownC (by omega))]; exact h.cb0 hp
      e0 := h.e0
      e82 := h.e82
      dj := h.dj
      dlt := fun hp => qC _ _ (h.ck0 (by omega)) (h.dlt hp)
      dle := fun hp => qC _ _ (h.ck0 (by omega)) (h.dle hp)
      dz := fun hp he => qE _ (h.ck0 (by omega)) (h.dz hp he)
      d104 := fun hp => qE _ (h.ck0 (by omega)) (h.d104 hp)
      hp0 := h.hp0
      ev2 := h.ev2
      ehp := h.ehp
      cf := fun hp hr => by rw [nkH (by unfold heldP; omega)]; exact h.cf hp hr
      ck := fun hp => by rw [nkH (by unfold heldP; omega)]; exact h.ck hp
      cjb := h.cjb
      c164 := fun hp => by rw [nkH (by unfold heldP; omega)]; exact h.c164 hp
      xnz := h.xnz
      x194 := h.x194
      rnz := h.rnz
      cjb2 := h.cjb2
      cfj := h.cfj
      cfj2 := h.cfj2
      ar := h.ar
      ajb := h.ajb
      ab := h.ab
      a228 := h.a228
      initB := h.initB
      best := fun hp => bf (by unfold scanP; omega) _ _ _ _ (h.best hp)
      nextB := fun hp => bf (by unfold scanP; omega) _ _ _ _ (h.nextB hp)
      takeB := fun hp => bf (by unfold scanP; omega) _ _ _ _ (h.takeB hp)
      endB := fun hp => bf (by unfold scanP; omega) _ _ _ _ (h.endB hp)
      readQ := fun hp he => by
        rcases (hs (by unfold scanP; omega) (c.l "r" * 32 + c.l "j")).2 with e|e
        · exact e.trans (h.readQ hp he)
        · exact e
      readS := fun hp => (h.readS hp).trans (hs (by unfold scanP; omega) _).1.symm
      newJ := h.newJ
      newS := fun hp => ⟨(h.newS hp).1, (h.newS hp).2.trans (hs (by unfold scanP; omega) _).1.symm⟩
      chosen := fun hp he => (h.chosen hp he).trans (hs (by unfold scanP; omega) _).1.symm
      picked := h.picked
      e235 := h.e235 }

theorem ids_upd' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) :
    (s.cpu k).id ≠ (s.cpu c).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e.symm)

/-- A holder is the only one: no other CPU is inside a section. -/
theorem Inv.not_held {s : Sys n} (h : Inv s) {k c : Fin n} (hk : holding (s.cpu k)) (hck : c ≠ k) :
    ¬ heldP (s.cpu c).pc := fun hc => hck (mutex h c k (Or.inl hc) hk)

/-- A step of CPU `k` to the record `c'` and the store `g'` keeps the
invariant when `k`'s own clauses hold after it, the words the lock
reads stand, `k` wrote as the frame allows, the two statements of the
table hold of the new store and the counts balance. -/
theorem Inv.gen {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hk : CpuOK g' c')
    (hcur : ∀ i, i ≠ (s.cpu k).id → g' "current" i = s.g "current" i)
    (hown : ∀ c, c ≠ k → holding (s.cpu c) → g' "owner" 0 = s.g "owner" 0)
    (hnst : ∀ i, g' "nst" i = s.g "nst" i ∨ s.g "nst" i = 0 ∨ s.g "nst" i = (s.cpu k).id + 1)
    (hnk : ∀ i, g' "nkey" i = s.g "nkey" i ∨ (holding (s.cpu k) ∧ s.g "nst" i = (s.cpu k).id + 1))
    (hnb : ∀ i, g' "nbl" i = s.g "nbl" i ∨ s.g "nst" i = (s.cpu k).id + 1)
    (hq : ∀ i, g' "q" i = s.g "q" i ∨ g' "q" i = 0 ∨ s.g "nkey" (i / 32) ≠ 0)
    (hs : holding (s.cpu k) ∨ ∀ i, g' "qs" i = s.g "qs" i ∧ (g' "q" i = s.g "q" i ∨ g' "q" i = 0))
    (huq : ∀ i j, 1 ≤ i → i ≤ 64 → 1 ≤ j → j ≤ 64 → g' "nkey" i = g' "nkey" j → g' "nkey" i ≠ 0 → i = j)
    (hdead : ∀ r, g' "nst" r = 0 → g' "nkey" r = 0 ∧ g' "nbl" r = 0 ∧ emptyR g' r)
    (heq : ∀ x, x ≠ 0 →
      g' "refs" x + s.g "ext" x + countBelow s.g "q" x 2080 + holds x (s.cpu k) =
      s.g "refs" x + g' "ext" x + countBelow g' "q" x 2080 + holds x c') :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  ids := ids_upd' h k c' hid
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hk
    · simp only [upd_ne _ _ _ _ hck]
      refine (h.cpu c).frame (s.cpu k).id (id_ne h hck) (hcur _ (Ne.symm (id_ne h hck))) (fun hc => ?_) hnst
        (fun i => ?_) hnb hq (fun hp => hs.resolve_left (fun hh => h.not_held hh hck (by unfold heldP; unfold scanP at hp; omega)))
      · have l1 : (s.cpu c).l "l" = 0 := by
          rcases hc with hc | ⟨hc, _⟩
          · exact (h.cpu c).lp (Or.inr hc)
          · exact (h.cpu c).lp (Or.inl (by unfold testP at hc; unfold lpP; omega))
        rw [l1]; exact hown c hck hc
      · rcases hnk i with e1 | ⟨e1, e2⟩
        · exact Or.inl e1
        · exact Or.inr ⟨h.not_held e1 hck, e2⟩
  uq := huq
  dead := hdead
  eq := fun x hx => by
    have h1 := h.eq x hx
    have h2 := heq x hx
    have h3 := cpuSum_upd s.cpu k c' (holds x)
    simp only at *
    omega

/-- A step that writes none of the words the clauses read: a local
step, a count's, a wait word's or a stamp's. -/
theorem Inv.quiet {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, w ≠ "refs" → w ≠ "ext" → w ≠ "state" → w ≠ "nseq" → w ≠ "nstamp" → w ≠ "qs" → g' w i = s.g w i)
    (stamp : (∀ i, g' "qs" i = s.g "qs" i) ∨ (holding (s.cpu k) ∧ ¬ scanP c'.pc))
    (hk : CpuOK s.g c')
    (heq : ∀ x, x ≠ 0 → g' "refs" x + s.g "ext" x + holds x (s.cpu k) = s.g "refs" x + g' "ext" x + holds x c') :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have w1 : ∀ i, g' "current" i = s.g "current" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have w2 : ∀ i, g' "owner" i = s.g "owner" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have w3 : ∀ i, g' "nst" i = s.g "nst" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have w4 : ∀ i, g' "nkey" i = s.g "nkey" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have w5 : ∀ i, g' "nbl" i = s.g "nbl" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have w6 : ∀ i, g' "q" i = s.g "q" i := fun i => hg _ i (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have he : ∀ r, emptyR s.g r → emptyR g' r := fun r hr i hi => by rw [w6]; exact hr i hi
  have eqs : scanP c'.pc → ∀ i, g' "qs" i = s.g "qs" i :=
    fun hp => stamp.resolve_right (fun h => h.2 hp)
  have fr : CpuOK g' c' :=
    hk.frame (c'.id + 1) (by omega) (w1 _) (fun _ => w2 _) (fun i => Or.inl (w3 i)) (fun i => Or.inl (w4 i))
      (fun i => Or.inl (w5 i)) (fun i => Or.inl (w6 i)) (fun hp i => ⟨eqs hp i, Or.inl (w6 i)⟩)
  refine h.gen k c' g' hid fr (fun i _ => w1 i) (fun _ _ _ => w2 0) (fun i => Or.inl (w3 i))
    (fun i => Or.inl (w4 i)) (fun i => Or.inl (w5 i)) (fun i => Or.inl (w6 i))
    (stamp.elim (fun e => Or.inr (fun i => ⟨e i, Or.inl (w6 i)⟩)) (fun e => Or.inl e.1)) ?_ ?_ (fun x hx => ?_)
  · intro i j; rw [w4, w4]; exact h.uq i j
  · intro r; rw [w3, w4, w5]; exact fun hr => ⟨(h.dead r hr).1, (h.dead r hr).2.1, he r (h.dead r hr).2.2⟩
  · have e := heq x hx
    have c1 : countBelow g' "q" x 2080 = countBelow s.g "q" x 2080 := countBelow_congr 2080 (fun i _ => w6 i)
    omega

/-- A write of the lock's owner word or of a CPU's own `current`
word: the table and the counts stand. -/
theorem Inv.lockw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (i u : Nat)
    (hw : w = "owner" ∨ w = "current")
    (hid : c'.id = (s.cpu k).id)
    (hk : CpuOK (s.g.set w i u) c')
    (hcur : w = "current" → i = (s.cpu k).id)
    (hown : w = "owner" → ∀ c, c ≠ k → ¬ holding (s.cpu c))
    (hV : ∀ x, x ≠ 0 → holds x c' = holds x (s.cpu k)) :
    Inv { g := s.g.set w i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ w → ∀ j, (s.g.set w i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  have n1 : "nst" ≠ w := by rcases hw with rfl | rfl <;> decide
  have n2 : "nkey" ≠ w := by rcases hw with rfl | rfl <;> decide
  have n3 : "nbl" ≠ w := by rcases hw with rfl | rfl <;> decide
  have n4 : "q" ≠ w := by rcases hw with rfl | rfl <;> decide
  have n5 : "refs" ≠ w := by rcases hw with rfl | rfl <;> decide
  have n6 : "ext" ≠ w := by rcases hw with rfl | rfl <;> decide
  have n7 : "qs" ≠ w := by rcases hw with rfl | rfl <;> decide
  refine h.gen k c' _ hid hk (fun j hj => ?_) (fun c hck hc => ?_) (fun j => Or.inl (hs _ n1 j))
    (fun j => Or.inl (hs _ n2 j)) (fun j => Or.inl (hs _ n3 j)) (fun j => Or.inl (hs _ n4 j))
    (Or.inr (fun j => ⟨hs _ n7 j, Or.inl (hs _ n4 j)⟩)) ?_ ?_ (fun x hx => ?_)
  · by_cases e : w = "current"
    · have := hcur e; subst e; simp [Store.set_def]; omega
    · exact hs _ (fun e' => e e'.symm) j
  · by_cases e : w = "owner"
    · exact absurd hc (hown e c hck)
    · exact hs _ (fun e' => e e'.symm) 0
  · intro a b; rw [hs _ n2, hs _ n2]; exact h.uq a b
  · intro r; rw [hs _ n1, hs _ n2, hs _ n3]
    exact fun hr => ⟨(h.dead r hr).1, (h.dead r hr).2.1, fun a ha => by rw [hs _ n4]; exact (h.dead r hr).2.2 a ha⟩
  · rw [hV x hx, hs _ n5, hs _ n6, countBelow_congr 2080 (fun a _ => hs "q" n4 a)]

theorem Inv_init : Inv (init n) := by
  refine ⟨fun _ => rfl, fun c => ?_, ?_, ?_, fun x hx => ?_⟩
  · constructor <;> simp [init, heldP, testP, meP, selfP, lpP, ownP, freshP]
  · intro i j _ _ _ _ _ hne; exact absurd rfl hne
  · intro r _; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · have hx0 : ¬ (0 = x) := fun e => hx e.symm
    have e : cpuSum (init n).cpu (holds x) = 0 :=
      cpuSum_eq_zero (fun c => by simp [init, holds, hx0])
    have z : ∀ m, countBelow (init n).g "q" x m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have h0 : (init n).g "q" m = 0 := rfl
        simp [countBelow, ih, h0, hx0]
    rw [e, z]; simp [init]

/-- A pair a CPU holds is counted. -/
theorem Inv.held_le {s : Sys n} (h : Inv s) (k : Fin n) (x : Nat) (hx : x ≠ 0) :
    holds x (s.cpu k) ≤ s.g "refs" x := by
  have := h.eq x hx
  have := cpuSum_ge s.cpu (holds x) k
  omega

theorem emptyR.other {g : Store} {r : Nat} (h : emptyR g r) {w : String} (hw : w ≠ "q") (i u : Nat) :
    emptyR (g.set w i u) r := fun a ha => by
  have : (g.set w i u) "q" a = g "q" a := by simp [Store.set_def, Ne.symm hw]
  rw [this]; exact h a ha

/-- A write of a record's state word: the claim of a free record, or
the free of the CPU's own, unpublished and drained. -/
theorem Inv.nstw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (i u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hi : (s.g "nst" i = 0 ∧ u ≠ 0) ∨
      (s.g "nst" i = (s.cpu k).id + 1 ∧ s.g "nkey" i = 0 ∧ s.g "nbl" i = 0 ∧ emptyR s.g i))
    (hk : CpuOK (s.g.set "nst" i u) c')
    (hV : ∀ x, x ≠ 0 → holds x c' = holds x (s.cpu k)) :
    Inv { g := s.g.set "nst" i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ "nst" → ∀ j, (s.g.set "nst" i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  refine h.gen k c' _ hid hk (fun j _ => hs _ (by decide) j) (fun _ _ _ => hs _ (by decide) 0) (fun j => ?_)
    (fun j => Or.inl (hs _ (by decide) j)) (fun j => Or.inl (hs _ (by decide) j))
    (fun j => Or.inl (hs _ (by decide) j))
    (Or.inr (fun j => ⟨hs _ (by decide) j, Or.inl (hs _ (by decide) j)⟩)) ?_ ?_ (fun x hx => ?_)
  · by_cases e : j = i
    · subst e
      rcases hi with ⟨h0, _⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
    · exact Or.inl (by simp [Store.set_def, e])
  · intro a b; rw [hs _ (by decide), hs _ (by decide)]; exact h.uq a b
  · intro r hr
    rw [hs _ (by decide), hs _ (by decide)]
    by_cases e : r = i
    · subst e
      rcases hi with ⟨_, hu⟩ | ⟨_, h2, h3, h4⟩
      · simp [Store.set_def, hu] at hr
      · exact ⟨h2, h3, h4.other (by decide) _ _⟩
    · have hr' : s.g "nst" r = 0 := by simpa [Store.set_def, e] using hr
      exact ⟨(h.dead r hr').1, (h.dead r hr').2.1, (h.dead r hr').2.2.other (by decide) _ _⟩
  · rw [hV x hx, hs _ (by decide), hs _ (by decide), countBelow_set_other s.g "q" "nst" (by decide)]

/-- A holder's write of the name of a record it owns: its
unpublication, or its publication under a key no record has. -/
theorem Inv.nkw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (i u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hh : holding (s.cpu k))
    (ho : s.g "nst" i = (s.cpu k).id + 1)
    (hu : u = 0 ∨ noKey s.g u 65)
    (hk : CpuOK (s.g.set "nkey" i u) c')
    (hV : ∀ x, x ≠ 0 → holds x c' = holds x (s.cpu k)) :
    Inv { g := s.g.set "nkey" i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ "nkey" → ∀ j, (s.g.set "nkey" i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  have hr : ∀ j, (s.g.set "nkey" i u) "nkey" j = if j = i then u else s.g "nkey" j := fun j => by
    simp [Store.set_def]
  refine h.gen k c' _ hid hk (fun j _ => hs _ (by decide) j) (fun _ _ _ => hs _ (by decide) 0)
    (fun j => Or.inl (hs _ (by decide) j)) (fun j => ?_) (fun j => Or.inl (hs _ (by decide) j))
    (fun j => Or.inl (hs _ (by decide) j))
    (Or.inr (fun j => ⟨hs _ (by decide) j, Or.inl (hs _ (by decide) j)⟩)) ?_ ?_ (fun x hx => ?_)
  · by_cases e : j = i
    · subst e; exact Or.inr ⟨hh, ho⟩
    · exact Or.inl (by rw [hr]; simp [e])
  · intro a b ha1 ha2 hb1 hb2
    rw [hr, hr]
    by_cases ea : a = i <;> by_cases eb : b = i <;> simp only [ea, eb, ite_true, ite_false]
    · intro _ _; trivial
    · intro e1 e2
      rcases hu with hu | hu
      · exact absurd hu e2
      · exact absurd e1.symm (hu b hb1 (by omega))
    · intro e1 e2
      rcases hu with hu | hu
      · rw [e1] at e2; exact absurd hu e2
      · exact absurd e1 (hu a ha1 (by omega))
    · exact h.uq a b ha1 ha2 hb1 hb2
  · intro r hr0
    rw [hs _ (by decide)] at hr0
    have e : r ≠ i := fun e => by rw [e, ho] at hr0; omega
    rw [hr, hs _ (by decide)]
    simp only [e, ite_false]
    exact ⟨(h.dead r hr0).1, (h.dead r hr0).2.1, (h.dead r hr0).2.2.other (by decide) _ _⟩
  · rw [hV x hx, hs _ (by decide), hs _ (by decide), countBelow_set_other s.g "q" "nkey" (by decide)]

/-- An owner's write of its record's backlog. -/
theorem Inv.nbw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (i u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (ho : s.g "nst" i = (s.cpu k).id + 1)
    (hk : CpuOK (s.g.set "nbl" i u) c')
    (hV : ∀ x, x ≠ 0 → holds x c' = holds x (s.cpu k)) :
    Inv { g := s.g.set "nbl" i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ "nbl" → ∀ j, (s.g.set "nbl" i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  refine h.gen k c' _ hid hk (fun j _ => hs _ (by decide) j) (fun _ _ _ => hs _ (by decide) 0)
    (fun j => Or.inl (hs _ (by decide) j)) (fun j => Or.inl (hs _ (by decide) j)) (fun j => ?_)
    (fun j => Or.inl (hs _ (by decide) j))
    (Or.inr (fun j => ⟨hs _ (by decide) j, Or.inl (hs _ (by decide) j)⟩)) ?_ ?_ (fun x hx => ?_)
  · by_cases e : j = i
    · subst e; exact Or.inr ho
    · exact Or.inl (by simp [Store.set_def, e])
  · intro a b; rw [hs _ (by decide), hs _ (by decide)]; exact h.uq a b
  · intro r hr0
    rw [hs _ (by decide)] at hr0
    have e : r ≠ i := fun e => by rw [e, ho] at hr0; omega
    rw [hs _ (by decide)]
    refine ⟨(h.dead r hr0).1, ?_, (h.dead r hr0).2.2.other (by decide) _ _⟩
    simp [Store.set_def, e]; exact (h.dead r hr0).2.1
  · rw [hV x hx, hs _ (by decide), hs _ (by decide), countBelow_set_other s.g "q" "nbl" (by decide)]

/-- A write of a cell: emptied, or filled when it was empty and its
record is published. The counts balance against what the CPU holds. -/
theorem Inv.qw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (i u : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hi : i < 2080)
    (fill : u = 0 ∨ holding (s.cpu k))
    (hu : u = 0 ∨ s.g "nkey" (i / 32) ≠ 0)
    (hk : CpuOK (s.g.set "q" i u) c')
    (hV : ∀ x, x ≠ 0 →
      holds x (s.cpu k) + (if s.g "q" i = x then 1 else 0) = holds x c' + (if u = x then 1 else 0)) :
    Inv { g := s.g.set "q" i u, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ w', w' ≠ "q" → ∀ j, (s.g.set "q" i u) w' j = s.g w' j :=
    fun w' hw' j => by simp [Store.set_def, hw']
  refine h.gen k c' _ hid hk (fun j _ => hs _ (by decide) j) (fun _ _ _ => hs _ (by decide) 0)
    (fun j => Or.inl (hs _ (by decide) j)) (fun j => Or.inl (hs _ (by decide) j))
    (fun j => Or.inl (hs _ (by decide) j)) (fun j => ?_) ?_ ?_ ?_ (fun x hx => ?_)
  · by_cases e : j = i
    · subst e
      rcases hu with hu | hu
      · exact Or.inr (Or.inl (by simp [Store.set_def, hu]))
      · exact Or.inr (Or.inr hu)
    · exact Or.inl (by simp [Store.set_def, e])
  · rcases fill with e|e
    · right; intro j
      exact ⟨hs _ (by decide) j, by by_cases a : j = i <;> simp [Store.set_def, a, e]⟩
    · exact Or.inl e
  · intro a b; rw [hs _ (by decide), hs _ (by decide)]; exact h.uq a b
  · intro r hr0
    rw [hs _ (by decide)] at hr0
    rw [hs _ (by decide), hs _ (by decide)]
    refine ⟨(h.dead r hr0).1, (h.dead r hr0).2.1, fun a ha => ?_⟩
    by_cases e : a = i
    · subst e
      rcases hu with hu | hu
      · simp [Store.set_def, hu]
      · rw [ha] at hu; exact absurd (h.dead r hr0).1 hu
    · simp only [Store.set_def, e, and_false, ite_false]; exact (h.dead r hr0).2.2 a ha
  · rw [hs _ (by decide), hs _ (by decide)]
    have e1 := countBelow_set s.g "q" x i u 2080 hi
    have e2 := hV x hx
    omega

@[simp] theorem emptyR_set_ne (g : Store) (w : String) (i u r : Nat) (hw : w ≠ "q") :
    emptyR (g.set w i u) r = emptyR g r := by
  have e : ∀ a, (g.set w i u) "q" a = g "q" a := fun a => by simp [Store.set_def, Ne.symm hw]
  simp only [emptyR, e]

@[simp] theorem clearTo_set_ne (g : Store) (w : String) (i u r j : Nat) (hw : w ≠ "q") :
    clearTo (g.set w i u) r j = clearTo g r j := by
  have e : ∀ a, (g.set w i u) "q" a = g "q" a := fun a => by simp [Store.set_def, Ne.symm hw]
  simp only [clearTo, e]

@[simp] theorem noKey_set_ne (g : Store) (w : String) (i u key j : Nat) (hw : w ≠ "nkey") :
    noKey (g.set w i u) key j = noKey g key j := by
  have e : ∀ a, (g.set w i u) "nkey" a = g "nkey" a := fun a => by simp [Store.set_def, Ne.symm hw]
  simp only [noKey, e]

/-- The drain's exchange: one more cell of the record is empty. -/
theorem clearTo.step {g : Store} {r j : Nat} (h : clearTo g r j) :
    clearTo (g.set "q" (r * 32 + j) 0) r (j + 1) := fun a ha hlt => by
  by_cases e : a = r * 32 + j
  · simp [Store.set_def, e]
  · have : a % 32 < j := by omega
    simp only [Store.set_def, e, and_false, ite_false]; exact h a ha this

/-! ## The closers of a step's cases -/

set_option hygiene false in
/-- The stepping CPU's clauses at the old pc, as facts. -/
macro "kfacts" : tactic =>
  `(tactic| (have hk := h.cpu k
             have hidk := h.ids k
             obtain ⟨c_cur, c_me, c_self, c_lp, c_holdsH, c_holdsT, c_tokv, c_h0, c_rge, c_rlt, c_own, c_ownh, c_hnz, c_rh,
               c_fresh, c_x39, c_knz, c_rnz0, c_bk, c_d34, c_jl, c_bsl, c_bse, c_b37, c_b40, c_crn, c_ck0, c_cb0,
               c_e0, c_e82, c_dj, c_dlt, c_dle, c_dz, c_d104, c_hp0, c_ev2, c_ehp, c_cf, c_ck, c_cjb, c_c164, c_xnz,
               c_x194, c_rnz, c_cjb2, c_cfj, c_cfj2, c_ar, c_ajb, c_ab, c_a228, c_initB, c_best, c_nextB, c_takeB, c_endB, c_readQ,
               c_readS, c_newJ, c_newS, c_chosen, c_picked, c_e235⟩ := hk))

set_option hygiene false in
/-- The stepping CPU's clauses at the new pc, from those at the old. -/
macro "ecl " hp:ident : tactic =>
  `(tactic| (kfacts
             cut_clauses [$hp:ident, upd_apply, emptyR_set_ne, clearTo_set_ne, noKey_set_ne, Store.set_def, heldP,
               testP, meP, selfP, lpP, ownP, freshP, Nat.reduceAdd, Nat.reduceMul, String.reduceEq, ne_eq] <;>
               (first | assumption | omega | (simp_all; done) | (simp_all <;> omega) | skip)))

set_option hygiene false in
/-- What the CPU holds, at the pc, opened; then arithmetic. -/
macro "hcore " hp:ident : tactic =>
  `(tactic| (
    have hx' : ¬ 0 = x := fun e => hx e.symm
    have c_hp0 := (h.cpu k).hp0
    have c_ehp := (h.cpu k).ehp
    have c_e0 := (h.cpu k).e0
    have c_xnz := (h.cpu k).xnz
    have c_x194 := (h.cpu k).x194
    have c_ev2 := (h.cpu k).ev2
    have c_e235 := (h.cpu k).e235
    have hle := h.held_le k x hx
    simp only [holds, gone, newP, eP, gP, $hp:ident, upd_apply, Store.set_def, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.reduceAdd, false_or, or_false, and_false, false_and, or_self, true_and, and_true, not_false_eq_true,
      true_or, or_true, true_implies, false_implies, implies_true, not_true_eq_false, ite_true, ite_false, ↓reduceIte,
      String.reduceEq, reduceCtorEq] at c_hp0 c_ehp c_e0 c_xnz c_x194 c_ev2 c_e235 hle ⊢ <;>
      (try simp_all) <;> (try omega)))

set_option hygiene false in
/-- The CPU holds what it held. -/
macro "hsame " hp:ident : tactic => `(tactic| (intro x hx; hcore $hp))

set_option hygiene false in
macro "efr" : tactic =>
  `(tactic| first | (intro w i _ _ _ _ _ _; rfl)
                  | (intro w i h1 h2 h3 h4 h5 h6; simp [Store.set_def, h1, h2, h3, h4, h5, h6]; done))

set_option hygiene false in
/-- What is left of a quiet step once the state is explicit. -/
macro "mq " hp:ident : tactic =>
  `(tactic| (refine Inv.quiet h k _ _ rfl ?_ (Or.inl (fun i => by simp [Store.set_def])) ?_ ?_
             · efr
             · ecl $hp
             · hsame $hp))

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
             have hl0 : (s.cpu k).l "l" = 0 := (h.cpu k).lp (by simp [lpP, heldP, $hp:ident])
             by_cases hc : s.g "owner" ((s.cpu k).l "l") = 0
             · simp only [hc, ite_true]
               refine Inv.lockw h k _ "owner" _ _ (Or.inl rfl) rfl ?_ (fun e => absurd e (by decide))
                 (fun _ c _ hcc => ?_) ?_
               · ecl $hp
               · have o1 := holding.owner (h.cpu c) hcc
                 rw [hl0] at hc; omega
               · hsame $hp
             · simp only [hc, ite_false]
               mq $hp))

set_option hygiene false in
/-- A release. -/
macro "mrel " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.lockw h k _ "owner" _ _ (Or.inl rfl) rfl ?_ (fun e => absurd e (by decide))
               (fun _ c hck hcc => hck (mutex h c k hcc (Or.inl (by simp [heldP, $hp:ident])))) ?_
             · ecl $hp
             · hsame $hp))

set_option hygiene false in
/-- A compare-and-swap of a count or of the references kept
elsewhere: the first term is that it succeeds, the second the pair. -/
macro "mcas " hp:ident c:term:max t:term:max : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : $c
             · simp only [hc, ite_true]
               refine Inv.quiet h k _ _ rfl ?_ (Or.inl (fun i => by simp [Store.set_def])) ?_ ?_
               · efr
               · ecl $hp
               · intro x hx
                 by_cases he : $t = x <;> hcore $hp
             · simp only [hc, ite_false]
               refine Inv.quiet h k _ _ rfl ?_ (Or.inl (fun i => by simp [Store.set_def])) ?_ ?_
               · efr
               · ecl $hp
               · intro x hx
                 by_cases he : $t = x <;> hcore $hp))

set_option hygiene false in
/-- An atomic add to a count or to the references kept elsewhere. -/
macro "madd " hp:ident t:term:max : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.quiet h k _ _ rfl ?_ (Or.inl (fun i => by simp [Store.set_def])) ?_ ?_
             · efr
             · ecl $hp
             · intro x hx
               by_cases he : $t = x <;> hcore $hp))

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

end Files.Unixname
