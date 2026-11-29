-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_order

/-!
# concurrency/lendlock2_rank.lean

A CPU's own rank (`own`) and hop-chain rank (`hopOwn`) in `concurrency/lendlock2.lean`'s
listing, and what each of the 412 instructions does to them and to the chain locks
(`step_facts`). The first half of Checkpoint 4; `concurrency/lendlock2_bound.lean`
has the recursive rank with waits and the liveness bounds.

Key difference from v1 (`concurrency/lendlock_rank.lean`):
* Because P3 clamps `sc` against the walker's own chain `oc = cls[l] + 1`
  (`oc < sc ≤ NCLASS`), a stale hop from `curCh = b` can wait on a chain `sc`
  with `oc < sc ≤ b`. By `hop_ascends_at_180` and `staleHop`
  (`concurrency/lendlock2_order.lean`), such a stale hop is guaranteed to fail
  its re-check at pc `195 -> 196` and exit the walk, so each walk takes at most
  one stale hop, paid for by a one-shot `failB n oc` budget.
* `LEND_SECTION_MAX n b = LEND_OWN * (2 * n + 1) ^ (NCLASS - b)` accommodates
  both ascending hops (`fut n lo`) and the one-shot stale-hop budget (`failB n oc`).
* A CPU holding or being served at a hop chain `ch` (`hopBusyP`) releases `ch`
  without acquiring any further chain, in at most `hopOwn s.g c ≤ LEND_HOP ≤ LEND_OWN`
  steps of its own.

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock2
open Model

variable {n : Nat} {s : Sys n}

/-! ## Busy and hop-busy pcs, and the DAG tables -/

/-- In a tenure of a chain or on the way to one: block path (`26..42`, `46..236`)
and release (`257..369`). -/
abbrev busyP (p : Nat) : Prop :=
  (26 ≤ p ∧ p ≤ 42) ∨ (46 ≤ p ∧ p ≤ 236) ∨ (257 ≤ p ∧ p ≤ 369)
def busyB (p : Nat) : Bool := rg 26 42 p || rg 46 236 p || rg 257 369 p

/-- Waiting for or holding a hop chain (`ch`) until its release (`99, 170, 196, 203`). -/
abbrev hopBusyP (p : Nat) : Prop :=
  (188 ≤ p ∧ p ≤ 196) ∨ (200 ≤ p ∧ p ≤ 203) ∨ (206 ≤ p ∧ p ≤ 231) ∨
  (92 ≤ p ∧ p ≤ 99) ∨ (104 ≤ p ∧ p ≤ 170)
def hopBusyB (p : Nat) : Bool :=
  rg 188 196 p || rg 200 203 p || rg 206 231 p || rg 92 99 p || rg 104 170 p

/-- Holding a hop chain `b` (`hopNewP` or `hopOldP` with `ch ≠ 0`). -/
def holdsHop (c : Cpu) (b : Nat) : Prop :=
  (hopNewP c.pc ∧ b = c.l "ch") ∨ (hopOldP c.pc ∧ c.l "ch" ≠ 0 ∧ b = c.l "ch")

instance (c : Cpu) (b : Nat) : Decidable (holdsHop c b) := by unfold holdsHop; infer_instance

/-- The DAG longest path to exit `busyP`, with loops cut at credited edges. -/
def stat : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 243, 242, 241, 240, 239, 238,
  237, 236, 229, 229, 229, 229, 229, 229, 228, 227, 1, 0, 0, 0, 226, 225,
  224, 223, 222, 221, 220, 216, 220, 219, 218, 217, 216, 215, 214, 149, 154, 153,
  152, 149, 148, 152, 151, 150, 148, 147, 146, 145, 144, 143, 142, 141, 140, 139,
  138, 137, 136, 135, 135, 134, 133, 132, 131, 130, 129, 128, 63, 62, 61, 60,
  59, 58, 10, 9, 8, 7, 6, 1, 57, 56, 54, 56, 55, 54, 58, 57,
  55, 54, 57, 56, 55, 53, 52, 51, 50, 42, 41, 50, 49, 46, 45, 44,
  43, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 33, 38, 37, 36,
  35, 34, 33, 32, 31, 30, 22, 21, 30, 29, 26, 25, 24, 23, 28, 27,
  26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 6, 13,
  12, 11, 10, 9, 1, 170, 8, 7, 6, 1, 162, 161, 154, 154, 154, 154,
  154, 154, 153, 152, 8, 7, 6, 1, 151, 150, 149, 8, 7, 6, 148, 147,
  146, 130, 146, 145, 144, 143, 142, 141, 141, 140, 139, 138, 138, 137, 136, 135,
  134, 133, 132, 132, 131, 130, 129, 128, 5, 4, 3, 2, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 208, 207, 1, 207, 206, 205, 204, 203, 202, 201, 200, 199, 192, 192, 192,
  192, 192, 192, 191, 190, 189, 188, 184, 188, 187, 186, 185, 184, 183, 182, 10,
  9, 181, 116, 115, 102, 117, 116, 114, 113, 112, 111, 110, 110, 109, 108, 107,
  107, 106, 105, 104, 103, 13, 12, 11, 10, 102, 101, 100, 99, 98, 85, 100,
  99, 97, 96, 95, 94, 93, 92, 91, 26, 25, 23, 25, 24, 23, 27, 26,
  24, 23, 26, 25, 24, 22, 21, 20, 12, 11, 20, 19, 16, 15, 14, 13,
  18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3,
  2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

def st (p : Nat) : Nat := stat.getD p 0

/-- The DAG longest path to release a hop chain (`99, 170, 196, 203`). -/
def hopStat : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 47, 46, 45,
  44, 43, 2, 1, 0, 0, 0, 0, 42, 41, 39, 41, 40, 39, 43, 42,
  40, 39, 42, 41, 40, 38, 37, 36, 35, 27, 26, 35, 34, 31, 30, 29,
  28, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 18, 23, 22, 21,
  20, 19, 18, 17, 16, 15, 7, 6, 15, 14, 11, 10, 9, 8, 13, 12,
  11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 139, 139, 139, 139,
  139, 139, 138, 137, 1, 0, 0, 0, 136, 135, 134, 1, 0, 0, 133, 132,
  131, 115, 131, 130, 129, 128, 127, 126, 126, 125, 124, 123, 123, 122, 121, 120,
  119, 118, 117, 117, 116, 115, 114, 113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

def hopSt (p : Nat) : Nat := hopStat.getD p 0

/-! ## The symbolic constants -/

/-- A scan's weight per level. -/
def LVL : Nat := 16
/-- One scan of the priority levels, at most. -/
def LEND_SCAN : Nat := LVL * NPRIO
/-- One hop of the walk, at most: its own steps, scan, and spin exit. -/
def LEND_HOP : Nat := 256
/-- A CPU's own steps in one tenure of its lock's chain, at most. -/
def LEND_OWN : Nat := 1529
/-- A tenure of chain `b` on `n` CPUs, with ascending and one-shot stale waits. -/
def LEND_SECTION_MAX (n b : Nat) : Nat := LEND_OWN * (2 * n + 1) ^ (NCLASS - b)
/-- A wait for chain `b`: a tenure for each CPU ahead. -/
def LEND_WAIT (n b : Nat) : Nat := n * LEND_SECTION_MAX n b
/-- Wait part of the one-shot stale-hop budget from own chain `oc`. -/
def failW (n oc : Nat) : Nat := if oc < NCLASS then LEND_WAIT n (oc + 1) else 0
/-- Full one-shot stale-hop budget from own chain `oc`. -/
def failB (n oc : Nat) : Nat := if oc < NCLASS then LEND_WAIT n (oc + 1) + LEND_HOP else 0
/-- Future ascending waits above `lo`, excluding `LEND_OWN` and `failW n lo`. -/
def fut (n lo : Nat) : Nat := LEND_SECTION_MAX n lo - LEND_OWN - failW n lo
/-- What ascending hops from `lo` up to `NCLASS` have left. -/
def hopG (n lo : Nat) : Nat := LEND_HOP * (NCLASS - lo) + fut n lo

/-! ### Dynamic terms by pc code -/

def kA (p : Nat) : Nat := if p = 61 ∨ p = 69 then 1 else if 62 ≤ p ∧ p ≤ 68 then 2 else 0
def kB (p : Nat) : Nat :=
  if 92 ≤ p ∧ p ≤ 108 then 3 else if p = 109 ∨ p = 116 then 1
  else if 110 ≤ p ∧ p ≤ 115 then 2 else 0
def kC (p : Nat) : Nat := if 290 ≤ p ∧ p ≤ 320 then 1 else 0
def kD (p : Nat) : Nat :=
  if 328 ≤ p ∧ p ≤ 332 then 3 else if p = 333 ∨ p = 340 then 1
  else if (334 ≤ p ∧ p ≤ 336) ∨ p = 338 ∨ p = 339 then 2 else 0
def kH (p : Nat) : Nat :=
  if (26 ≤ p ∧ p ≤ 42) ∨ (46 ≤ p ∧ p ≤ 91) then 1
  else if 92 ≤ p ∧ p ≤ 180 then 2
  else if p = 181 ∨ p = 183 ∨ p = 186 ∨ p = 187 then 3
  else if 188 ≤ p ∧ p ≤ 195 then 4
  else if (200 ≤ p ∧ p ≤ 203) ∨ (206 ≤ p ∧ p ≤ 231) then 5
  else 0
def kS (p : Nat) : Nat :=
  if 34 ≤ p ∧ p ≤ 38 then p - 33 else if 269 ≤ p ∧ p ≤ 273 then p - 268
  else if 188 ≤ p ∧ p ≤ 192 then p - 182 else 0
def kP (p : Nat) : Nat := if (26 ≤ p ∧ p ≤ 33) ∨ (257 ≤ p ∧ p ≤ 268) then 1 else 0

def tScan (k hi lo : Nat) : Nat :=
  if k = 1 then LVL * (hi - lo) else if k = 2 then LVL * (hi - (lo + 1))
  else if k = 3 then LVL * hi else 0
def tBest (k q : Nat) : Nat := if k = 1 then LVL * (NPRIO - q) else 0
noncomputable def tHop (n k : Nat) (s : Sys n) (c : Cpu) : Nat :=
  if k = 1 then hopG n (s.g "cls" (c.l "l") + 1) + failB n (s.g "cls" (c.l "l") + 1)
  else if k = 2 then hopG n (curCh c) + failB n (c.l "oc")
  else if k = 3 then
    if c.l "ch" = 0 then 0
    else (@ite _ (staleHop s c) (Classical.propDecidable _) 0
            (hopG n (c.l "ch") + failB n (c.l "oc"))) + LEND_WAIT n (c.l "ch")
  else if k = 4 then
    @ite _ (staleHop s c) (Classical.propDecidable _) 0 (hopG n (c.l "ch") + failB n (c.l "oc"))
  else if k = 5 then hopG n (c.l "ch") + failB n (c.l "oc")
  else 0

def t183 (c : Cpu) : Nat := if c.pc = 183 ∧ c.l "ch" ≠ 0 then st 186 else 0
def spinCh (k : Nat) (c : Cpu) : Nat := if 6 ≤ k then c.l "ch" else c.l "b"
def notice (k : Nat) (c : Cpu) : Nat :=
  if k = 1 ∨ k = 6 then 2
  else if k = 2 ∨ k = 7 then (if c.l "sv" = c.l "tk" then 1 else 5)
  else if k = 3 ∨ k = 8 then 4
  else if k = 4 ∨ k = 9 then 3
  else (if c.l "sv" = c.l "tk" then 2 else 6)
def tSpin (k : Nat) (g : Store) (c : Cpu) : Nat :=
  if k = 0 then 0 else if g "lk_owner" (spinCh k c) = c.l "tk" then notice k c else 6
def tPre (n k : Nat) (g : Store) (c : Cpu) : Nat :=
  if k = 1 then LEND_WAIT n (g "cls" (c.l "l") + 1) else 0

/-- Dynamic rank terms for `own`. -/
noncomputable def dyn (n : Nat) (s : Sys n) (c : Cpu) : Nat :=
  tScan (kA c.pc) (c.l "b") (c.l "q") + tScan (kB c.pc) (c.l "p") (c.l "q") +
  tBest (kC c.pc) (c.l "q") + tScan (kD c.pc) (c.l "p") (c.l "q") +
  tHop n (kH c.pc) s c + t183 c + tSpin (kS c.pc) s.g c + tPre n (kP c.pc) s.g c

/-- **A CPU's own rank.** -/
noncomputable def own (n : Nat) (s : Sys n) (c : Cpu) : Nat :=
  if busyP c.pc then st c.pc + dyn n s c else 0

/-- **A CPU's hop-chain rank** (steps to drop `ch`, with zero waits). -/
def hopOwn (g : Store) (c : Cpu) : Nat :=
  if hopBusyP c.pc then
    hopSt c.pc + tScan (kB c.pc) (c.l "p") (c.l "q") + tSpin (kS c.pc) g c
  else 0

/-! ## Decidable frame table (`nOK`, `tblR`) -/

def notInD (d : Option String) (xs : List String) : Bool := xs.all fun y => d != some y

theorem notInD_frame {c c' : Cpu} {d : Option String} {xs : List String}
    (h : notInD d xs = true) (hl : ∀ y, d ≠ some y → c'.l y = c.l y) :
    ∀ y ∈ xs, c'.l y = c.l y := by
  intro y hy
  have h1 := List.all_eq_true.1 h y hy
  simp only [bne_iff_ne, ne_eq] at h1
  exact hl y h1

def compOK (k : Nat → Nat) (vars : List String) (p q : Nat) (d : Option String) : Bool :=
  k q == 0 || (k q == k p && notInD d vars)

def compHOK (p q : Nat) (d : Option String) : Bool :=
  kH q == 0 || (kH q == kH p && (if kH q == 1 then notInD d ["l"] else notInD d ["l", "oc", "ch"]))

def holdsSameB (p q : Nat) (d : Option String) : Bool :=
  (decide (outerP p ∨ relP p) == decide (outerP q ∨ relP q)) &&
  (!decide (outerP p ∨ relP p) || notInD d ["oc"]) &&
  (decide (hopNewP p) == decide (hopNewP q)) &&
  (!decide (hopNewP p) || notInD d ["ch"]) &&
  (decide (hopOldP p) == decide (hopOldP q)) &&
  (!decide (hopOldP p) || notInD d ["ch"])

def rkOK (p q : Nat) (d : Option String) : Bool :=
  (!busyB p || !busyB q || (decide (st q < st p) && (q != 183) &&
    compOK kA ["b", "q"] p q d && compOK kB ["p", "q"] p q d && compOK kC ["q"] p q d &&
    compOK kD ["p", "q"] p q d && compHOK p q d &&
    compOK kS ["ch", "b", "sv", "tk"] p q d && compOK kP ["l"] p q d)) &&
  (!hopBusyB p || !hopBusyB q || (decide (hopSt q < hopSt p) &&
    compOK kB ["p", "q"] p q d && compOK kS ["ch", "b", "sv", "tk"] p q d))

def nOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "lk_owner" && ins.keepsW "lk_next" &&
  (!busyB p || ins.keepsW "cls") && !decide (waitP p) &&
  !(p == 181 || p == 183 || p == 186 || p == 187 || p == 193 || p == 194 || p == 195) &&
  (ins.nextPcs p).all fun q =>
    holdsSameB p q ins.def? && (decide (waitP p) == decide (waitP q)) && rkOK p q ins.def?

def rkPcs : List Nat := [33, 34, 35, 36, 37, 38, 42, 60, 61, 68, 91, 92, 98, 99, 103, 108, 109, 112, 115, 169, 170, 180, 181, 182, 183, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 199, 203, 230, 231, 236, 268, 269, 270, 271, 272, 273, 289, 292, 318, 327, 332, 333, 339, 369]

set_option maxRecDepth 100000 in
theorem tblR : allPcs progL.1 412 (fun p => rkPcs.contains p) nOK = true := by
  decide +kernel

theorem st_pos : ∀ p, p < 412 → busyB p = true → 1 ≤ st p := by decide +kernel
theorem st_le : ∀ p, p < 412 → st p ≤ 243 := by decide +kernel
theorem st_rel : ∀ p, p < 412 → 274 ≤ p → st p ≤ 192 := by decide +kernel
theorem hopSt_pos : ∀ p, p < 412 → hopBusyB p = true → 1 ≤ hopSt p := by decide +kernel
theorem hopSt_le : ∀ p, p < 412 → hopSt p ≤ 139 := by decide +kernel

theorem busyB_iff {p : Nat} : busyB p = true ↔ busyP p := by
  simp [busyB, rg, busyP, or_assoc]

theorem hopBusyB_iff {p : Nat} : hopBusyB p = true ↔ hopBusyP p := by
  simp [hopBusyB, rg, hopBusyP, or_assoc]

theorem own_busy {s : Sys n} {c : Cpu} (h : busyP c.pc) : own n s c = st c.pc + dyn n s c := by
  unfold own; exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem own_idle {s : Sys n} {c : Cpu} (h : ¬ busyP c.pc) : own n s c = 0 := by
  unfold own; exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem hopOwn_busy {g : Store} {c : Cpu} (h : hopBusyP c.pc) :
    hopOwn g c = hopSt c.pc + tScan (kB c.pc) (c.l "p") (c.l "q") + tSpin (kS c.pc) g c := by
  unfold hopOwn; exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem hopOwn_idle {g : Store} {c : Cpu} (h : ¬ hopBusyP c.pc) : hopOwn g c = 0 := by
  unfold hopOwn; exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem tScan_zero (hi lo : Nat) : tScan 0 hi lo = 0 := by simp [tScan]

/-! ## Step characterization (`StepF`) -/

/-- Waiting for a chain with a ticket that is not being served. -/
def unserved (g : Store) (c : Cpu) : Prop := waitP c.pc ∧ g "lk_owner" (wch c) ≠ c.l "tk"

structure KeptF (n : Nat) (s : Sys n) (c : Cpu) (s' : Sys n) (c' : Cpu) : Prop where
  lo : s'.g "lk_owner" = s.g "lk_owner"
  ln : s'.g "lk_next" = s.g "lk_next"
  holds : ∀ b, Holds c' b ↔ Holds c b
  hopH : ∀ b, holdsHop c' b ↔ holdsHop c b
  wt : waitP c'.pc ↔ waitP c.pc
  hp : waitP c.pc → (hopP c'.pc ↔ hopP c.pc)
  tk : waitP c.pc → wch c' = wch c ∧ c'.l "tk" = c.l "tk"
  rk : busyP c.pc → ¬ unserved s.g c → own n s' c' < own n s c
  rkU : unserved s.g c → own n s' c' ≤ own n s c
  hopRk : hopBusyP c.pc → ¬ unserved s.g c → hopOwn s'.g c' < hopOwn s.g c

structure DrawF (n : Nat) (s : Sys n) (c : Cpu) (s' : Sys n) (c' : Cpu) (b : Nat) : Prop where
  lo : s'.g "lk_owner" = s.g "lk_owner"
  ln : ∀ x, s'.g "lk_next" x = if x = b then s.g "lk_next" b + 1 else s.g "lk_next" x
  holds : ∀ x, Holds c' x ↔ Holds c x
  hopH : ∀ x, holdsHop c' x ↔ holdsHop c x
  w0 : ¬ waitP c.pc
  w1 : waitP c'.pc
  ch : wch c' = b
  tk : c'.l "tk" = s.g "lk_next" b
  busy : busyP c.pc
  rk : own n s' c' + LEND_WAIT n b < own n s c

structure EnterF (n : Nat) (s : Sys n) (c : Cpu) (s' : Sys n) (c' : Cpu) : Prop where
  lo : s'.g "lk_owner" = s.g "lk_owner"
  ln : s'.g "lk_next" = s.g "lk_next"
  w0 : waitP c.pc
  w1 : ¬ waitP c'.pc
  sv : s.g "lk_owner" (wch c) = c.l "tk"
  holds : ∀ x, Holds c' x ↔ (Holds c x ∨ x = wch c)
  hopH : ∀ x, holdsHop c' x ↔ (holdsHop c x ∨ (hopP c.pc ∧ x = wch c))
  rk : own n s' c' < own n s c
  hopRk : hopP c.pc → hopOwn s'.g c' < hopOwn s.g c

structure ServeF (n : Nat) (s : Sys n) (c : Cpu) (s' : Sys n) (c' : Cpu) (b : Nat) : Prop where
  lo : ∀ x, s'.g "lk_owner" x = if x = b then s.g "lk_owner" b + 1 else s.g "lk_owner" x
  ln : s'.g "lk_next" = s.g "lk_next"
  w0 : ¬ waitP c.pc
  w1 : ¬ waitP c'.pc
  h0 : Holds c b
  holds : ∀ x, Holds c' x ↔ (Holds c x ∧ x ≠ b)
  hopH : ∀ x, holdsHop c' x ↔ (holdsHop c x ∧ x ≠ b)
  noOtherHop : ∀ x, x ≠ b → ¬ holdsHop c x
  rk : own n s' c' < own n s c

def StepF (n : Nat) (s : Sys n) (c : Cpu) (s' : Sys n) (c' : Cpu) : Prop :=
  KeptF n s c s' c' ∨ (∃ b, DrawF n s c s' c' b) ∨ EnterF n s c s' c' ∨
    ∃ b, ServeF n s c s' c' b

/-! ## Soundness of `holdsSameB` and `nOK` -/

theorem holdsSame_sound {c c' : Cpu} {d : Option String}
    (h : holdsSameB c.pc c'.pc d = true) (hl : ∀ y, d ≠ some y → c'.l y = c.l y) :
    (∀ b, Holds c' b ↔ Holds c b) ∧ (∀ b, holdsHop c' b ↔ holdsHop c b) := by
  simp only [holdsSameB, Bool.and_eq_true, beq_iff_eq, decide_eq_decide, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨fun b => ?_, fun b => ?_⟩
  · unfold Holds
    constructor
    · rintro (⟨hp, rfl⟩ | ⟨⟨hp, rfl⟩ | ⟨hp, hch, rfl⟩⟩)
      · have hp0 := h1.2 hp
        have hoc := notInD_frame (h2.resolve_left (fun a => a hp0)) hl "oc" (by simp)
        exact Or.inl ⟨hp0, hoc⟩
      · have hp0 := h3.2 hp
        have hch := notInD_frame (h4.resolve_left (fun a => a hp0)) hl "ch" (by simp)
        exact Or.inr (Or.inl ⟨hp0, hch⟩)
      · have hp0 := h5.2 hp
        have hch' := notInD_frame (h6.resolve_left (fun a => a hp0)) hl "ch" (by simp)
        exact Or.inr (Or.inr ⟨hp0, by rw [← hch']; exact hch, hch'⟩)
    · rintro (⟨hp, rfl⟩ | ⟨⟨hp, rfl⟩ | ⟨hp, hch, rfl⟩⟩)
      · have hoc := notInD_frame (h2.resolve_left (fun a => a hp)) hl "oc" (by simp)
        exact Or.inl ⟨h1.1 hp, hoc.symm⟩
      · have hch := notInD_frame (h4.resolve_left (fun a => a hp)) hl "ch" (by simp)
        exact Or.inr (Or.inl ⟨h3.1 hp, hch.symm⟩)
      · have hch' := notInD_frame (h6.resolve_left (fun a => a hp)) hl "ch" (by simp)
        exact Or.inr (Or.inr ⟨h5.1 hp, by rw [hch']; exact hch, hch'.symm⟩)
  · unfold holdsHop
    constructor
    · rintro (⟨hp, rfl⟩ | ⟨hp, hch, rfl⟩)
      · have hp0 := h3.2 hp
        have hch := notInD_frame (h4.resolve_left (fun a => a hp0)) hl "ch" (by simp)
        exact Or.inl ⟨hp0, hch⟩
      · have hp0 := h5.2 hp
        have hch' := notInD_frame (h6.resolve_left (fun a => a hp0)) hl "ch" (by simp)
        exact Or.inr ⟨hp0, by rw [← hch']; exact hch, hch'⟩
    · rintro (⟨hp, rfl⟩ | ⟨hp, hch, rfl⟩)
      · have hch := notInD_frame (h4.resolve_left (fun a => a hp)) hl "ch" (by simp)
        exact Or.inl ⟨h3.1 hp, hch.symm⟩
      · have hch' := notInD_frame (h6.resolve_left (fun a => a hp)) hl "ch" (by simp)
        exact Or.inr ⟨h5.1 hp, by rw [hch']; exact hch, hch'.symm⟩

theorem neutral_facts {m : Fin n} {v : Nat} {ins : Instr}
    (hi : prog[(s.cpu m).pc]? = some ins) (hN : (s.cpu m).pc < 412)
    (hx : nOK (s.cpu m).pc ins = true) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  simp only [nOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨hek, k1⟩, k2⟩, kcls⟩, hnw⟩, hns⟩, hq⟩ := hx
  rw [step_execOK hi hek]
  simp only [upd_same]
  obtain ⟨⟨c1, c2⟩, c3⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu m) v ins)
  have hl := exec_frame s.g (s.cpu m) v ins
  obtain ⟨rH, rHH⟩ := holdsSame_sound c1 hl
  simp only [beq_iff_eq, decide_eq_decide] at c2
  have glo := exec_keepsW k1 s.g (s.cpu m) v
  have gln := exec_keepsW k2 s.g (s.cpu m) v
  have key : ∀ (k : Nat → Nat) (vars : List String),
      compOK k vars (s.cpu m).pc (execInstr s.g (s.cpu m) v ins).2.pc ins.def? = true →
      k (execInstr s.g (s.cpu m) v ins).2.pc = 0 ∨
      (k (execInstr s.g (s.cpu m) v ins).2.pc = k (s.cpu m).pc ∧
        ∀ y ∈ vars, (execInstr s.g (s.cpu m) v ins).2.l y = (s.cpu m).l y) := by
    intro k vars hk
    simp only [compOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hk
    rcases hk with hk | ⟨hk, hv⟩
    · exact Or.inl hk
    · exact Or.inr ⟨hk, notInD_frame hv hl⟩
  refine Or.inl ⟨glo, gln, rH, rHH, c2.symm, fun hw => absurd hw hnw, fun hw => absurd hw hnw,
    fun hb _ => ?_, fun hu => absurd hu.1 hnw, fun hhb _ => ?_⟩
  · -- own rank drops
    by_cases hb' : busyP (execInstr s.g (s.cpu m) v ins).2.pc
    · have e1 : busyB (s.cpu m).pc = true := busyB_iff.2 hb
      have e2 : busyB (execInstr s.g (s.cpu m) v ins).2.pc = true := busyB_iff.2 hb'
      simp only [rkOK, Bool.and_eq_true, e1, e2, Bool.not_true, Bool.false_or,
        decide_eq_true_eq, bne_iff_ne, ne_eq] at c3
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hne183⟩, hA⟩, hB⟩, hC⟩, hD⟩, hH⟩, hS⟩, hP⟩, _⟩ := c3
      have gcls : (execInstr s.g (s.cpu m) v ins).1 "cls" = s.g "cls" :=
        exec_keepsW (kcls.resolve_left (by simp [e1])) s.g (s.cpu m) v
      let r := execInstr s.g (s.cpu m) v ins
      have dA : tScan (kA r.2.pc) (r.2.l "b") (r.2.l "q") ≤
          tScan (kA (s.cpu m).pc) ((s.cpu m).l "b") ((s.cpu m).l "q") := by
        rcases key _ _ hA with e | ⟨e, f⟩
        · rw [e, tScan_zero]; exact Nat.zero_le _
        · rw [e, f "b" (by simp), f "q" (by simp)]; exact Nat.le_refl _
      have dB : tScan (kB r.2.pc) (r.2.l "p") (r.2.l "q") ≤
          tScan (kB (s.cpu m).pc) ((s.cpu m).l "p") ((s.cpu m).l "q") := by
        rcases key _ _ hB with e | ⟨e, f⟩
        · rw [e, tScan_zero]; exact Nat.zero_le _
        · rw [e, f "p" (by simp), f "q" (by simp)]; exact Nat.le_refl _
      have dC : tBest (kC r.2.pc) (r.2.l "q") ≤ tBest (kC (s.cpu m).pc) ((s.cpu m).l "q") := by
        rcases key _ _ hC with e | ⟨e, f⟩
        · rw [e]; simp [tBest]
        · rw [e, f "q" (by simp)]; exact Nat.le_refl _
      have dD : tScan (kD r.2.pc) (r.2.l "p") (r.2.l "q") ≤
          tScan (kD (s.cpu m).pc) ((s.cpu m).l "p") ((s.cpu m).l "q") := by
        rcases key _ _ hD with e | ⟨e, f⟩
        · rw [e, tScan_zero]; exact Nat.zero_le _
        · rw [e, f "p" (by simp), f "q" (by simp)]; exact Nat.le_refl _
      have d183 : t183 r.2 ≤ t183 (s.cpu m) := by
        unfold t183; simp [r, hne183]
      have dS : tSpin (kS r.2.pc) r.1 r.2 ≤ tSpin (kS (s.cpu m).pc) s.g (s.cpu m) := by
        rcases key _ _ hS with e | ⟨e, f⟩
        · rw [e]; simp [tSpin]
        · rw [e]; unfold tSpin spinCh notice
          rw [glo, f "ch" (by simp), f "b" (by simp), f "sv" (by simp), f "tk" (by simp)]
          exact Nat.le_refl _
      have dP : tPre n (kP r.2.pc) r.1 r.2 ≤ tPre n (kP (s.cpu m).pc) s.g (s.cpu m) := by
        rcases key _ _ hP with e | ⟨e, f⟩
        · rw [e]; simp [tPre]
        · rw [e]; unfold tPre; rw [gcls, f "l" (by simp)]; exact Nat.le_refl _
      have dH : tHop n (kH r.2.pc) ({ g := r.1, cpu := upd s.cpu m r.2, ctx := s.ctx } : Sys n) r.2 ≤
          tHop n (kH (s.cpu m).pc) s (s.cpu m) := by
        simp only [compHOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hH
        rcases hH with e | ⟨e, fv⟩
        · rw [e]; simp [tHop]
        · rw [e]
          have hnot34 : kH (s.cpu m).pc ≠ 3 ∧ kH (s.cpu m).pc ≠ 4 := by
            unfold waitP at hnw
            unfold kH
            (repeat' split) <;> simp_all <;> omega
          rw [e] at fv
          by_cases hk1 : kH (s.cpu m).pc = 1
          · simp only [hk1, beq_self_eq_true, ↓reduceIte] at fv ⊢
            have fl := notInD_frame fv hl "l" (by simp)
            dsimp only [r]
            simp only [tHop, ↓reduceIte, gcls, fl]
            exact Nat.le_refl _
          · simp [hk1] at fv
            have f := notInD_frame fv hl
            unfold tHop
            simp only [hk1, hnot34.1, hnot34.2, ↓reduceIte]
            by_cases hk2 : kH (s.cpu m).pc = 2
            · dsimp only [r]
              simp only [hk2, ↓reduceIte, curCh, f "ch" (by simp), f "oc" (by simp)]
              exact Nat.le_refl _
            · simp only [hk2, ↓reduceIte]
              by_cases hk5 : kH (s.cpu m).pc = 5
              · dsimp only [r]
                simp only [hk5, ↓reduceIte, f "ch" (by simp), f "oc" (by simp)]
                exact Nat.le_refl _
              · simp only [hk5, ↓reduceIte]; exact Nat.le_refl _
      rw [own_busy hb, own_busy hb']
      unfold dyn
      dsimp only [r] at dA dB dC dD d183 dS dP dH ⊢
      omega
    · rw [own_idle hb', own_busy hb]
      have := st_pos _ hN (busyB_iff.2 hb)
      omega
  · -- hopOwn drops
    by_cases hhb' : hopBusyP (execInstr s.g (s.cpu m) v ins).2.pc
    · have e1 : hopBusyB (s.cpu m).pc = true := hopBusyB_iff.2 hhb
      have e2 : hopBusyB (execInstr s.g (s.cpu m) v ins).2.pc = true := hopBusyB_iff.2 hhb'
      simp only [rkOK, Bool.and_eq_true, e1, e2, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at c3
      obtain ⟨_, ⟨hs, hB⟩, hS⟩ := c3
      let r := execInstr s.g (s.cpu m) v ins
      have dB : tScan (kB r.2.pc) (r.2.l "p") (r.2.l "q") ≤
          tScan (kB (s.cpu m).pc) ((s.cpu m).l "p") ((s.cpu m).l "q") := by
        rcases key _ _ hB with e | ⟨e, f⟩
        · rw [e, tScan_zero]; exact Nat.zero_le _
        · rw [e, f "p" (by simp), f "q" (by simp)]; exact Nat.le_refl _
      have dS : tSpin (kS r.2.pc) r.1 r.2 ≤ tSpin (kS (s.cpu m).pc) s.g (s.cpu m) := by
        rcases key _ _ hS with e | ⟨e, f⟩
        · rw [e]; simp [tSpin]
        · rw [e]; unfold tSpin spinCh notice
          rw [glo, f "ch" (by simp), f "b" (by simp), f "sv" (by simp), f "tk" (by simp)]
          exact Nat.le_refl _
      rw [hopOwn_busy hhb, hopOwn_busy hhb']
      dsimp only [r] at dB dS ⊢
      omega
    · rw [hopOwn_idle hhb', hopOwn_busy hhb]
      have := hopSt_pos _ hN (hopBusyB_iff.2 hhb)
      omega

/-! ## Constant arithmetic -/

theorem ten_ge (n b : Nat) : LEND_OWN ≤ LEND_SECTION_MAX n b :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem ten_anti (n : Nat) {a b : Nat} (h : a ≤ b) :
    LEND_SECTION_MAX n b ≤ LEND_SECTION_MAX n a :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem wait_anti (n : Nat) {a b : Nat} (h : a ≤ b) :
    LEND_WAIT n b ≤ LEND_WAIT n a :=
  Nat.mul_le_mul_left _ (ten_anti n h)

theorem ten_step (n : Nat) {x : Nat} (hx : x < NCLASS) :
    LEND_SECTION_MAX n x = (2 * n + 1) * LEND_SECTION_MAX n (x + 1) := by
  unfold LEND_SECTION_MAX
  have he : NCLASS - x = (NCLASS - (x + 1)) + 1 := by omega
  rw [he, Nat.pow_succ]
  ac_rfl

theorem own_failW_le (n lo : Nat) : LEND_OWN + failW n lo ≤ LEND_SECTION_MAX n lo := by
  unfold failW
  by_cases h : lo < NCLASS
  · simp only [h, ↓reduceIte]
    rw [ten_step n h]
    have h1 := ten_ge n (lo + 1)
    unfold LEND_WAIT
    have : (2 * n + 1) * LEND_SECTION_MAX n (lo + 1) =
        LEND_SECTION_MAX n (lo + 1) + n * LEND_SECTION_MAX n (lo + 1) +
        n * LEND_SECTION_MAX n (lo + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul]; omega
    omega
  · simp only [h, ↓reduceIte]; have := ten_ge n lo; omega

theorem hopG_step (n : Nat) {x b : Nat} (h : x < b) (hb : b ≤ NCLASS) :
    hopG n b + LEND_HOP + LEND_WAIT n b ≤ hopG n x := by
  have hx : x < NCLASS := by omega
  have hts := ten_step n hx
  have ha := ten_anti n (a := x + 1) (b := b) (by omega)
  have h1 := own_failW_le n b
  have h2 := own_failW_le n x
  have h3 : LEND_HOP * (NCLASS - b) + LEND_HOP ≤ LEND_HOP * (NCLASS - x) := by
    have : NCLASS - x = (NCLASS - b) + 1 + (NCLASS - x - (NCLASS - b) - 1) := by omega
    rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  have hfwx : failW n x = n * LEND_SECTION_MAX n (x + 1) := by
    unfold failW LEND_WAIT; simp [hx]
  have hmul : (2 * n + 1) * LEND_SECTION_MAX n (x + 1) =
      LEND_SECTION_MAX n (x + 1) + n * LEND_SECTION_MAX n (x + 1) +
      n * LEND_SECTION_MAX n (x + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul]; omega
  have hwa : LEND_WAIT n b ≤ n * LEND_SECTION_MAX n (x + 1) :=
    Nat.mul_le_mul_left _ ha
  unfold hopG fut
  rw [hts, hfwx, hmul]
  omega

theorem notice_le (k : Nat) (c : Cpu) : notice k c ≤ 6 := by
  unfold notice; (repeat' split) <;> omega

theorem tSpin_le (k : Nat) (g : Store) (c : Cpu) : tSpin k g c ≤ 6 := by
  unfold tSpin
  have := notice_le k c
  (repeat' split) <;> omega

/-! ## The release's scan asks a level at most `NPRIO` (`PLe`) -/

abbrev pleP (p : Nat) : Prop := (328 ≤ p ∧ p ≤ 336) ∨ (338 ≤ p ∧ p ≤ 340)
def pleB (p : Nat) : Bool := rg 328 336 p || rg 338 340 p

theorem pleB_iff {p : Nat} : pleB p = true ↔ pleP p := by
  simp [pleB, rg, pleP]

def PLe (s : Sys n) : Prop := ∀ k, pleP (s.cpu k).pc → (s.cpu k).l "p" ≤ NPRIO

def plOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => stayOK pleB ["p"] p q ins.def?

set_option maxRecDepth 100000 in
theorem tblPl : allPcs progL.1 412 (fun p => p == 327) plOK = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ple_step (hP : PLe s) (m : Fin n) (v : Nat) : PLe (step prog s m v) := by
  by_cases hN' : 412 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hP
  have hN : (s.cpu m).pc < 412 := by omega
  by_cases hp : (s.cpu m).pc = 327
  · rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
    simp only [execInstr, Expr.eval]
    intro k hk
    by_cases e : k = m
    · subst e; simp [upd_same, upd_apply, NPRIO, Concurrency.Lend.NPRIO]
    · simp only [upd_ne _ _ _ _ e] at hk ⊢; exact hP k hk
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblPl hN (by simpa using hp)
    rw [← progL.2] at hi
    simp only [plOK, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨hek, hq⟩ := ho
    rw [step_execOK hi hek]
    intro k hk
    by_cases e : k = m
    · subst e
      simp only [upd_same] at hk ⊢
      obtain ⟨a1, a2⟩ := stay_sound (R := pleB)
        (hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)) (pleB_iff.2 hk)
      rw [exec_frame _ _ _ _ _ (a2 "p" (by simp))]
      exact hP k (pleB_iff.1 a1)
    · simp only [upd_ne _ _ _ _ e] at hk ⊢; exact hP k hk

theorem ple_reach (hr : Reach prog (init n) s) : PLe s := by
  induction hr with
  | refl => intro k hk; simp [init, pleP] at hk
  | next i v _ ih => exact ple_step ih i v

/-! ## Table values at named pcs -/

theorem st_33 : st 33 = 236 := by decide
theorem st_34 : st 34 = 229 := by decide
theorem st_35 : st 35 = 229 := by decide
theorem st_36 : st 36 = 229 := by decide
theorem st_37 : st 37 = 229 := by decide
theorem st_38 : st 38 = 229 := by decide
theorem st_39 : st 39 = 229 := by decide
theorem st_42 : st 42 = 1 := by decide
theorem st_43 : st 43 = 0 := by decide
theorem st_60 : st 60 = 214 := by decide
theorem st_61 : st 61 = 149 := by decide
theorem st_62 : st 62 = 154 := by decide
theorem st_68 : st 68 = 151 := by decide
theorem st_69 : st 69 = 150 := by decide
theorem st_70 : st 70 = 148 := by decide
theorem st_91 : st 91 = 128 := by decide
theorem st_92 : st 92 = 63 := by decide
theorem st_93 : st 93 = 62 := by decide
theorem st_98 : st 98 = 10 := by decide
theorem st_99 : st 99 = 9 := by decide
theorem st_100 : st 100 = 8 := by decide
theorem st_102 : st 102 = 6 := by decide
theorem st_103 : st 103 = 1 := by decide
theorem st_108 : st 108 = 55 := by decide
theorem st_109 : st 109 = 54 := by decide
theorem st_110 : st 110 = 58 := by decide
theorem st_112 : st 112 = 55 := by decide
theorem st_113 : st 113 = 54 := by decide
theorem st_115 : st 115 = 56 := by decide
theorem st_116 : st 116 = 55 := by decide
theorem st_117 : st 117 = 53 := by decide
theorem st_169 : st 169 = 17 := by decide
theorem st_170 : st 170 = 16 := by decide
theorem st_171 : st 171 = 15 := by decide
theorem st_173 : st 173 = 13 := by decide
theorem st_180 : st 180 = 1 := by decide
theorem st_181 : st 181 = 170 := by decide
theorem st_182 : st 182 = 8 := by decide
theorem st_183 : st 183 = 7 := by decide
theorem st_184 : st 184 = 6 := by decide
theorem st_185 : st 185 = 1 := by decide
theorem st_186 : st 186 = 162 := by decide
theorem st_187 : st 187 = 161 := by decide
theorem st_188 : st 188 = 154 := by decide
theorem st_189 : st 189 = 154 := by decide
theorem st_190 : st 190 = 154 := by decide
theorem st_191 : st 191 = 154 := by decide
theorem st_192 : st 192 = 154 := by decide
theorem st_193 : st 193 = 154 := by decide
theorem st_194 : st 194 = 153 := by decide
theorem st_195 : st 195 = 152 := by decide
theorem st_196 : st 196 = 8 := by decide
theorem st_197 : st 197 = 7 := by decide
theorem st_199 : st 199 = 1 := by decide
theorem st_200 : st 200 = 151 := by decide
theorem st_203 : st 203 = 8 := by decide
theorem st_204 : st 204 = 7 := by decide
theorem st_230 : st 230 = 129 := by decide
theorem st_231 : st 231 = 128 := by decide
theorem st_236 : st 236 = 1 := by decide
theorem st_237 : st 237 = 0 := by decide
theorem st_268 : st 268 = 199 := by decide
theorem st_269 : st 269 = 192 := by decide
theorem st_270 : st 270 = 192 := by decide
theorem st_271 : st 271 = 192 := by decide
theorem st_272 : st 272 = 192 := by decide
theorem st_273 : st 273 = 192 := by decide
theorem st_274 : st 274 = 192 := by decide
theorem st_289 : st 289 = 181 := by decide
theorem st_290 : st 290 = 116 := by decide
theorem st_292 : st 292 = 102 := by decide
theorem st_293 : st 293 = 117 := by decide
theorem st_318 : st 318 = 85 := by decide
theorem st_319 : st 319 = 100 := by decide
theorem st_327 : st 327 = 91 := by decide
theorem st_328 : st 328 = 26 := by decide
theorem st_332 : st 332 = 24 := by decide
theorem st_333 : st 333 = 23 := by decide
theorem st_334 : st 334 = 27 := by decide
theorem st_339 : st 339 = 25 := by decide
theorem st_340 : st 340 = 24 := by decide
theorem st_341 : st 341 = 22 := by decide
theorem st_369 : st 369 = 1 := by decide
theorem st_370 : st 370 = 0 := by decide
theorem hst_92 : hopSt 92 = 48 := by decide
theorem hst_93 : hopSt 93 = 47 := by decide
theorem hst_98 : hopSt 98 = 2 := by decide
theorem hst_99 : hopSt 99 = 1 := by decide
theorem hst_100 : hopSt 100 = 0 := by decide
theorem hst_102 : hopSt 102 = 0 := by decide
theorem hst_108 : hopSt 108 = 40 := by decide
theorem hst_109 : hopSt 109 = 39 := by decide
theorem hst_110 : hopSt 110 = 43 := by decide
theorem hst_112 : hopSt 112 = 40 := by decide
theorem hst_113 : hopSt 113 = 39 := by decide
theorem hst_115 : hopSt 115 = 41 := by decide
theorem hst_116 : hopSt 116 = 40 := by decide
theorem hst_117 : hopSt 117 = 38 := by decide
theorem hst_169 : hopSt 169 = 2 := by decide
theorem hst_170 : hopSt 170 = 1 := by decide
theorem hst_171 : hopSt 171 = 0 := by decide
theorem hst_173 : hopSt 173 = 0 := by decide
theorem hst_188 : hopSt 188 = 139 := by decide
theorem hst_189 : hopSt 189 = 139 := by decide
theorem hst_190 : hopSt 190 = 139 := by decide
theorem hst_191 : hopSt 191 = 139 := by decide
theorem hst_192 : hopSt 192 = 139 := by decide
theorem hst_193 : hopSt 193 = 139 := by decide
theorem hst_194 : hopSt 194 = 138 := by decide
theorem hst_195 : hopSt 195 = 137 := by decide
theorem hst_196 : hopSt 196 = 1 := by decide
theorem hst_197 : hopSt 197 = 0 := by decide
theorem hst_200 : hopSt 200 = 136 := by decide
theorem hst_203 : hopSt 203 = 1 := by decide
theorem hst_204 : hopSt 204 = 0 := by decide
theorem hst_230 : hopSt 230 = 114 := by decide
theorem hst_231 : hopSt 231 = 113 := by decide

/-! ## Named cases -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Helper: monotonic drop of `ite (staleHop s' c') 0 X ≤ ite (staleHop s c) 0 X`. -/
private theorem stale_ite_le {P Q : Prop} (h : P → Q) (X : Nat) :
    @ite _ Q (Classical.propDecidable _) 0 X ≤ @ite _ P (Classical.propDecidable _) 0 X := by
  by_cases hp : P
  · have hq := h hp
    simp only [hp, hq, ↓reduceIte]; exact Nat.le_refl _
  · by_cases hq : Q <;> simp [hp, hq]

theorem rkf_60 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 60) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hb := (hI.cpu m).bB (by omega)
  have hNP : NPRIO = 4 := rfl
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_60, st_61] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_68 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 68) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_68, st_69] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_91 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 91) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hpB := (hI.cpu m).pB (by omega)
  have hNP : NPRIO = 4 := rfl
  have hoc := (hI.cpu m).ocK (Or.inl (by omega))
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_91, st_92, hoc] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_92 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 92) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_92, st_93] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_92, hst_93] <;>
      (repeat' split) <;> omega

theorem rkf_108 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 108) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_108, st_109] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_108, hst_109] <;>
      (repeat' split) <;> omega

theorem rkf_112 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 112) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_112, st_113] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_112, hst_113] <;>
      (repeat' split) <;> omega

theorem rkf_115 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 115) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_115, st_116] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_115, hst_116] <;>
      (repeat' split) <;> omega

theorem rkf_182 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 182) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_182, st_183] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_230 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 230) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chPos (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hchP]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hchP]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_230, st_231, hchP] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_230, hst_231] <;>
      (repeat' split) <;> omega

theorem rkf_231 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 231) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hpB := (hI.cpu m).pB (by omega)
  have hNP : NPRIO = 4 := rfl
  have hchP := (hI.cpu m).chPos (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hchP]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hchP]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_231, st_92, hchP] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_231, hst_92] <;>
      (repeat' split) <;> omega

theorem rkf_289 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 289) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hNP : NPRIO = 4 := rfl
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_289, st_290] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_292 (hI : Inv s) (m : Fin n) (v : Nat) (hq : (s.cpu m).l "q" < NPRIO) (hp : (s.cpu m).pc = 292) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hNP : NPRIO = 4 := rfl
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_292, st_293] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_318 (hI : Inv s) (m : Fin n) (v : Nat) (hq : (s.cpu m).l "q" < NPRIO) (hp : (s.cpu m).pc = 318) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hNP : NPRIO = 4 := rfl
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_318, st_319] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_327 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 327) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hNP : NPRIO = 4 := rfl
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_327, st_328] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_332 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 332) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_332, st_333] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_339 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 339) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_339, st_340] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_61 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 61) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  by_cases hc : (s.cpu m).l "q" < (s.cpu m).l "b"
  · simp only [hc, decide_true, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_61, st_62] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;> (repeat' split) <;> omega
  · simp only [hc, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_61, st_70] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;> (repeat' split) <;> omega

theorem rkf_98 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 98) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  by_cases hc : (s.cpu m).l "ch" ≠ 0
  · simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, decide_true, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hc]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_98, st_99, hc] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_98, hst_99] <;> (repeat' split) <;> omega
  · have hc0 : (s.cpu m).l "ch" = 0 := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hc0, not_true_eq_false, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_98, st_102, hc0] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_98] <;> (repeat' split) <;> omega

theorem rkf_109 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 109) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  by_cases hc : (s.cpu m).l "q" < (s.cpu m).l "p"
  · simp only [hc, decide_true, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_109, st_110] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_109, hst_110] <;> (repeat' split) <;> omega
  · simp only [hc, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_109, st_117] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_109, hst_117] <;> (repeat' split) <;> omega

theorem rkf_169 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 169) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  by_cases hc : (s.cpu m).l "ch" ≠ 0
  · simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, decide_true, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hc]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_169, st_170, hc] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_169, hst_170] <;> (repeat' split) <;> omega
  · have hc0 : (s.cpu m).l "ch" = 0 := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hc0, not_true_eq_false, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_169, st_173, hc0] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_169] <;> (repeat' split) <;> omega

theorem rkf_333 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 333) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  by_cases hc : (s.cpu m).l "q" < (s.cpu m).l "p"
  · simp only [hc, decide_true, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_333, st_334] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;> (repeat' split) <;> omega
  · simp only [hc, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_333, st_341] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;> (repeat' split) <;> omega

theorem rkf_103 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 103) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) :=
  ((hI.cpu m).dead (by omega)).elim

theorem rkf_185 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 185) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) :=
  ((hI.cpu m).dead (by omega)).elim

theorem rkf_199 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 199) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) :=
  ((hI.cpu m).dead (by omega)).elim

theorem rkf_180 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 180) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hI := inv_reach hr
  have hsc := (hI.cpu m).scAbove hp
  have hasc := hop_ascends_at_180 hn hr m v hp
  have hstep : step prog s m v =
      { g := s.g,
        cpu := upd s.cpu m { s.cpu m with pc := 181, l := upd (s.cpu m).l "ch" ((s.cpu m).l "sc") },
        ctx := s.ctx } := by
    rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
    simp [execInstr, Expr.eval, hp]
  rw [hstep] at hasc ⊢
  simp only [upd_same] at hasc ⊢
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · have hsc0 : (s.cpu m).l "sc" ≠ 0 := by omega
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      hp, upd_apply, st_180, st_181, hsc0, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    rcases hasc with ⟨hlt, hle⟩ | hst
    · have hG := hopG_step n hlt hle
      have hite : @ite Nat (staleHop
          { g := s.g,
            cpu := upd s.cpu m { pc := 181, id := (s.cpu m).id, l := upd (s.cpu m).l "ch" ((s.cpu m).l "sc") },
            ctx := s.ctx }
          { pc := 181, id := (s.cpu m).id, l := upd (s.cpu m).l "ch" ((s.cpu m).l "sc") })
          (Classical.propDecidable _) 0 (hopG n ((s.cpu m).l "sc") + failB n ((s.cpu m).l "oc")) ≤
          hopG n ((s.cpu m).l "sc") + failB n ((s.cpu m).l "oc") := by split <;> omega
      unfold LEND_HOP at hG
      omega
    · simp only [hst, ↓reduceIte]
      have hoclt : (s.cpu m).l "oc" < NCLASS := by omega
      have hwa := wait_anti n (a := (s.cpu m).l "oc" + 1) (b := (s.cpu m).l "sc") (by omega)
      have hfb : failB n ((s.cpu m).l "oc") = LEND_WAIT n ((s.cpu m).l "oc" + 1) + LEND_HOP := by
        unfold failB; simp [hoclt]
      unfold LEND_HOP at hfb
      omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopBusyP, hp] at hhb

theorem rkf_181 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 181) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_181, st_183, st_186]
    by_cases hch0 : (s.cpu m).l "ch" = 0
    · simp only [hch0, ne_eq, not_true_eq_false, ↓reduceIte]; omega
    · simp only [hch0, ne_eq, not_false_eq_true, ↓reduceIte]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopBusyP, hp] at hhb

theorem rkf_186 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 186) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chPos (by omega)
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_186, st_187, hchP]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopBusyP, hp] at hhb

theorem rkf_193 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 193) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_193, st_194]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_193, hst_194]

theorem rkf_194 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 194) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_194, st_195]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_194, hst_195]

theorem rkf_183 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 183) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Cond.eval, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  by_cases hc : (s.cpu m).l "ch" = 0
  · simp only [beq_iff_eq, hc, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]
    · simp [holdsHop, hopNewP, hopOldP, hp]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, hc, st_183, st_184]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopBusyP, hp] at hhb
  · simp only [beq_iff_eq, hc, ↓reduceIte] at hstM ⊢
    have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]
    · simp [holdsHop, hopNewP, hopOldP, hp]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, hc, ne_eq, not_false_eq_true, st_183, st_186]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopBusyP, hp] at hhb

theorem rkf_195 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 195) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have h195 := fun hs => staleHop_at_195 m v hp hs
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at h195 ⊢
  simp only [execInstr, Cond.eval, Expr.eval] at h195 ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at h195 ⊢
  by_cases hc : (s.cpu m).l "e1" ≠ (s.cpu m).l "e0" ∨ (s.cpu m).l "ml" ≠ (s.cpu m).l "l2"
  · have hcT : (((s.cpu m).l "e1" != (s.cpu m).l "e0") || ((s.cpu m).l "ml" != (s.cpu m).l "l2")) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; exact hc
    simp only [hcT, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]
    · simp [holdsHop, hopNewP, hopOldP, hp]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_195, st_196]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, hp, hst_195, hst_196]
  · have hcF : (((s.cpu m).l "e1" != (s.cpu m).l "e0") || ((s.cpu m).l "ml" != (s.cpu m).l "l2")) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
      exact ⟨Classical.not_not.1 fun e => hc (Or.inl e), Classical.not_not.1 fun e => hc (Or.inr e)⟩
    simp only [hcF, Bool.false_eq_true, ↓reduceIte] at h195 ⊢
    have hns : ¬ staleHop s (s.cpu m) := fun hs => by have := h195 hs; omega
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]
    · simp [holdsHop, hopNewP, hopOldP, hp]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, hns, st_195, st_200]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, hp, hst_195, hst_200]

theorem rkf_34 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 34) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_34, st_35, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_34, st_35, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_36 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 36) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_36, st_37, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_36, st_37, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_37 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 37) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_37, st_38, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_37, st_38, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_38 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 38) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_38, st_35, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_38, st_35, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_188 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 188) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun _ hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_188, st_189, hu]
    omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_188, st_189, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_188, hst_189, hu] <;>
      (repeat' split) <;> omega

theorem rkf_190 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 190) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun _ hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_190, st_191, hu]
    omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_190, st_191, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_190, hst_191, hu] <;>
      (repeat' split) <;> omega

theorem rkf_191 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 191) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun _ hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_191, st_192, hu]
    omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_191, st_192, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_191, hst_192, hu] <;>
      (repeat' split) <;> omega

theorem rkf_192 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 192) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun _ hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_192, st_189, hu]
    by_cases hsv : (s.cpu m).l "sv" = (s.cpu m).l "tk" <;> simp only [hsv, ↓reduceIte] <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_192, st_189, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_192, hst_189, hu] <;>
      (repeat' split) <;> omega

theorem rkf_269 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 269) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_269, st_270, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_269, st_270, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_271 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 271) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_271, st_272, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_271, st_272, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_272 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 272) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_272, st_273, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_272, st_273, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_273 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 273) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [hopP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_273, st_270, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_273, st_270, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_35 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 35) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have h1 := hI.chains.sv m (by simp [freshP, hp])
  have h2 := (hI.chains.tk m (by simp [waitP, hp])).1
  have hch := (hI.cpu m).chB (Or.inl (by omega))
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  by_cases hc : (s.cpu m).l "sv" ≠ (s.cpu m).l "tk"
  · simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, decide_true, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
      fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]
    · simp [holdsHop, hopNewP, hopOldP, hp]
    · simp [waitP, hp]
    · simp [hopP, hp]
    · simp [wch, hopP, hp]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, hp, st_35, st_36, hu, hc]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, hp, st_35, st_36, hu]
    · simp [hopBusyP, hp] at hhb
  · have hcE : (s.cpu m).l "sv" = (s.cpu m).l "tk" := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hcE, not_true_eq_false, decide_false, ↓reduceIte]
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP]; omega, by simp [waitP], hsv,
      fun x => ?_, fun x => ?_, ?_, fun hhh => ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP, hch]
    · simp [holdsHop, hopNewP, hopOldP, hp, hopP]
    · simp [wch, hopP, hp] at hsv
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, hp, st_35, st_39, hsv, hcE]
    · simp [hopP, hp] at hhh

theorem rkf_189 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 189) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have h1 := hI.chains.sv m (by simp [freshP, hp])
  have h2 := (hI.chains.tk m (by simp [waitP, hp])).1
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Cond.eval, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  by_cases hc : (s.cpu m).l "sv" ≠ (s.cpu m).l "tk"
  · simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, decide_true, ↓reduceIte] at hstM ⊢
    have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
      fun _ hu => ?_, fun hu => ?_, fun _ hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]
    · simp [holdsHop, hopNewP, hopOldP, hp]
    · simp [waitP, hp]
    · simp [hopP, hp]
    · simp [wch, hopP, hp]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_189, st_190, hu, hc]; omega
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_189, st_190, hu]; omega
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, hst_189, hst_190, hu, hc]
  · have hcE : (s.cpu m).l "sv" = (s.cpu m).l "tk" := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hcE, not_true_eq_false, decide_false, ↓reduceIte] at hstM ⊢
    have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP, hp], by simp [waitP], hsv,
      fun x => ?_, fun x => ?_, ?_, fun _ => ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP]
    · simp [holdsHop, hopNewP, hopOldP, hp, wch, hopP]
    · simp [wch, hopP, hp] at hsv
      simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_189, st_193, hsv, hcE]; omega
    · simp [wch, hopP, hp] at hsv
      simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, hst_189, hst_193, hsv, hcE]

theorem rkf_270 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 270) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have h1 := hI.chains.sv m (by simp [freshP, hp])
  have h2 := (hI.chains.tk m (by simp [waitP, hp])).1
  have hch := (hI.cpu m).chB (Or.inr (by omega))
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  by_cases hc : (s.cpu m).l "sv" ≠ (s.cpu m).l "tk"
  · simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, decide_true, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun _ => ?_, fun _ => ?_,
      fun _ hu => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]
    · simp [holdsHop, hopNewP, hopOldP, hp]
    · simp [waitP, hp]
    · simp [hopP, hp]
    · simp [wch, hopP, hp]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, hp, st_270, st_271, hu, hc]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, hp, st_270, st_271, hu]
    · simp [hopBusyP, hp] at hhb
  · have hcE : (s.cpu m).l "sv" = (s.cpu m).l "tk" := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hcE, not_true_eq_false, decide_false, ↓reduceIte]
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP]; omega, by simp [waitP], hsv,
      fun x => ?_, fun x => ?_, ?_, fun hhh => ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP, hch]
    · simp [holdsHop, hopNewP, hopOldP, hp, hopP]
    · simp [wch, hopP, hp] at hsv
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
        spinCh, notice, hp, st_270, st_274, hsv, hcE]
    · simp [hopP, hp] at hhh

theorem rkf_33 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 33) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hch := (hI.cpu m).chB (Or.inl (by omega))
  have hoc := (hI.cpu m).ocK (Or.inl (by omega))
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inl ⟨(s.cpu m).l "b", by funext x; simp [Store.set_def], fun x => ?_,
    fun x => ?_, fun x => ?_, by simp [waitP]; omega, by simp [waitP]; omega,
    by simp [wch, hopP, upd_apply, hp], by simp [upd_apply], by simp [busyP, hp], ?_⟩)
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · have hs := tSpin_le (kS 34)
      (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l "b") + 1))
      { pc := 34, id := (s.cpu m).id, l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "b")) }
    have hgcls : (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l "b") + 1)) "cls" = s.g "cls" := by
      funext x; simp [Store.set_def]
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, t183, tPre,
      hp, upd_apply, st_33, st_34, hch, hoc, hgcls] at hs ⊢
    omega

theorem rkf_268 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 268) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hch := (hI.cpu m).chB (Or.inr (by omega))
  have hoc := (hI.cpu m).ocK (Or.inr (by omega))
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inl ⟨(s.cpu m).l "b", by funext x; simp [Store.set_def], fun x => ?_,
    fun x => ?_, fun x => ?_, by simp [waitP]; omega, by simp [waitP]; omega,
    by simp [wch, hopP, upd_apply, hp], by simp [upd_apply], by simp [busyP, hp], ?_⟩)
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · have hs := tSpin_le (kS 269)
      (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l "b") + 1))
      { pc := 269, id := (s.cpu m).id, l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "b")) }
    have hgcls : (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l "b") + 1)) "cls" = s.g "cls" := by
      funext x; simp [Store.set_def]
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, t183, tPre,
      hp, upd_apply, st_268, st_269, hch, hoc, hgcls] at hs ⊢
    omega

theorem rkf_187 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 187) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chPos (by omega)
  have hstM : staleHop s (s.cpu m) → staleHop (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop_step_self hI m v hs (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at hstM ⊢
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval] at hstM ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at hstM ⊢
  have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
  refine Or.inr (Or.inl ⟨(s.cpu m).l "ch", by funext x; simp [Store.set_def], fun x => ?_,
    fun x => ?_, fun x => ?_, by simp [waitP]; omega, by simp [waitP],
    by simp [wch, hopP, upd_apply, hp], by simp [upd_apply], by simp [busyP, hp], ?_⟩)
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · have hs := tSpin_le (kS 188)
      (s.g.set "lk_next" ((s.cpu m).l "ch") (s.g "lk_next" ((s.cpu m).l "ch") + 1))
      { pc := 188, id := (s.cpu m).id, l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "ch")) }
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, t183, tPre,
      hp, upd_apply, st_187, st_188, hchP, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hs ⊢
    omega

theorem rkf_42 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 42) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hch := (hI.cpu m).chB (Or.inl (by omega))
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "b", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP]; omega, by simp [waitP]; omega, ?_, fun x => ?_, fun x => ?_, fun x _ => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, hch]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · cut_simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      hp, st_42, st_43]; omega

theorem rkf_236 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 236) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hch := (hI.cpu m).chOwn (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP]; omega, by simp [waitP]; omega, ?_, fun x => ?_, fun x => ?_, fun x _ => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, hch]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      hp, st_236, st_237]

theorem rkf_369 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 369) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hch := (hI.cpu m).chB (Or.inr (by omega))
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "b", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP]; omega, by simp [waitP]; omega, ?_, fun x => ?_, fun x => ?_, fun x _ => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, hch]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      hp, st_369, st_370]

theorem rkf_99 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 99) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chNz (Or.inl hp)
  have ha := (hI.cpu m).chAbove (by omega) hchP
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP]; omega, by simp [waitP]; omega, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, hchP]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hchP]; constructor <;> intro hh <;> omega
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hchP]
  · simp [holdsHop, hopNewP, hopOldP, hp]; omega
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      curCh, hp, upd_apply, st_99, st_100] <;> (repeat' split) <;> omega

theorem rkf_170 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 170) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chNz (Or.inr hp)
  have ha := (hI.cpu m).chAbove (by omega) hchP
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP]; omega, by simp [waitP]; omega, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, hchP]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hchP]; constructor <;> intro hh <;> omega
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hchP]
  · simp [holdsHop, hopNewP, hopOldP, hp]; omega
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      curCh, hp, upd_apply, st_170, st_171] <;> (repeat' split) <;> omega

theorem rkf_196 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 196) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chPos (by omega)
  have ha := (hI.cpu m).chAbove (by omega) hchP
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP]; omega, by simp [waitP]; omega, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, hchP]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hchP]; constructor <;> intro hh <;> omega
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hchP]
  · simp [holdsHop, hopNewP, hopOldP, hp]; omega
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      curCh, hp, upd_apply, st_196, st_197] <;> (repeat' split) <;> omega

theorem rkf_203 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 203) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chPos (by omega)
  have ha := (hI.cpu m).chAbove (by omega) hchP
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP]; omega, by simp [waitP]; omega, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, hchP]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hchP]; constructor <;> intro hh <;> omega
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hchP]
  · simp [holdsHop, hopNewP, hopOldP, hp]; omega
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t183, tSpin, tPre,
      curCh, hp, upd_apply, st_203, st_204] <;> (repeat' split) <;> omega

/-! ## Every step (`pop_q_lt`, `step_facts`) -/

/-- The pop's scans read a level below `NPRIO`: `turnstile2.lean`'s `tNone`, through the view. -/
theorem pop_q_lt (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m : Fin n) (hp : (s.cpu m).pc = 292 ∨ (s.cpu m).pc = 318) : (s.cpu m).l "q" < NPRIO := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu m
  have hp2 : (s2.cpu (aI m)).pc = 57 ∨ (s2.cpu (aI m)).pc = 83 := by
    rw [hC.apc]; rcases hp with hp | hp <;> rw [hp] <;> decide
  have hq := ((hC2 (aI m)).tNone hp2).2.2
  have e : (s2.cpu (aI m)).l "q" = (s.cpu m).l "q" := by
    simpa [ρa] using hC.la "q" (by rcases hp with hp | hp <;> rw [hp] <;> decide)
  rw [e] at hq
  exact hq

/-- **What a step does**, of every reachable state. -/
theorem step_facts (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m : Fin n) (v : Nat) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hI := inv_reach hr
  by_cases hN' : 412 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
    exact Or.inl ⟨rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, Iff.rfl, fun _ => Iff.rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun hb _ => by unfold busyP at hb; omega,
      fun hu => by have := hu.1; unfold waitP at this; omega,
      fun hhb _ => by unfold hopBusyP at hhb; omega⟩
  have hN : (s.cpu m).pc < 412 := by omega
  cases hx : rkPcs.contains (s.cpu m).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblR hN hx
    rw [← progL.2] at hi
    exact neutral_facts hi hN ho
  | true =>
    simp only [rkPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact rkf_33 hI m v hp
    · exact rkf_34 hI m v hp
    · exact rkf_35 hI m v hp
    · exact rkf_36 hI m v hp
    · exact rkf_37 hI m v hp
    · exact rkf_38 hI m v hp
    · exact rkf_42 hI m v hp
    · exact rkf_60 hI m v hp
    · exact rkf_61 hI m v hp
    · exact rkf_68 hI m v hp
    · exact rkf_91 hI m v hp
    · exact rkf_92 hI m v hp
    · exact rkf_98 hI m v hp
    · exact rkf_99 hI m v hp
    · exact rkf_103 hI m v hp
    · exact rkf_108 hI m v hp
    · exact rkf_109 hI m v hp
    · exact rkf_112 hI m v hp
    · exact rkf_115 hI m v hp
    · exact rkf_169 hI m v hp
    · exact rkf_170 hI m v hp
    · exact rkf_180 hn hr m v hp
    · exact rkf_181 hI m v hp
    · exact rkf_182 hI m v hp
    · exact rkf_183 hI m v hp
    · exact rkf_185 hI m v hp
    · exact rkf_186 hI m v hp
    · exact rkf_187 hI m v hp
    · exact rkf_188 hI m v hp
    · exact rkf_189 hI m v hp
    · exact rkf_190 hI m v hp
    · exact rkf_191 hI m v hp
    · exact rkf_192 hI m v hp
    · exact rkf_193 hI m v hp
    · exact rkf_194 hI m v hp
    · exact rkf_195 hI m v hp
    · exact rkf_196 hI m v hp
    · exact rkf_199 hI m v hp
    · exact rkf_203 hI m v hp
    · exact rkf_230 hI m v hp
    · exact rkf_231 hI m v hp
    · exact rkf_236 hI m v hp
    · exact rkf_268 hI m v hp
    · exact rkf_269 hI m v hp
    · exact rkf_270 hI m v hp
    · exact rkf_271 hI m v hp
    · exact rkf_272 hI m v hp
    · exact rkf_273 hI m v hp
    · exact rkf_289 hI m v hp
    · exact rkf_292 hI m v (pop_q_lt hn hr m (by omega)) hp
    · exact rkf_318 hI m v (pop_q_lt hn hr m (by omega)) hp
    · exact rkf_327 hI m v hp
    · exact rkf_332 hI m v hp
    · exact rkf_333 hI m v hp
    · exact rkf_339 hI m v hp
    · exact rkf_369 hI m v hp

/-- info: 'Concurrency.LendLock2.step_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_facts

/-- info: 'Concurrency.LendLock2.ple_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ple_reach

end Concurrency.LendLock2
