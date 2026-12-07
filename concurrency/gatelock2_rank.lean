-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_order

/-!
# concurrency/gatelock2_rank.lean

A CPU's own rank (`own`) and hop-chain rank (`hopOwn`) in `concurrency/gatelock2.lean`'s
listing, and what each of the 598 instructions does to them and to the chain locks
(`step_facts`). The first half of Checkpoint 4; `concurrency/gatelock2_bound.lean`
has the recursive rank with waits and the liveness bounds.

Key difference from v1 (`concurrency/lendlock_rank.lean`):
* Because P3 clamps `sc` against the walker's own chain `oc = cls[l] + 1`
  (`oc < sc ≤ NCLASS`), a stale hop from `curCh = b` can wait on a chain `sc`
  with `oc < sc ≤ b`. By `hop_ascends_at_189` and `staleHop`
  (`concurrency/gatelock2_order.lean`), such a stale hop is guaranteed to fail
  its re-check at pc `204 -> 205` and exit the walk, so each walk takes at most
  one stale hop, paid for by a one-shot `failB n oc` budget.
* `LEND_SECTION_MAX n b = LEND_OWN * (2 * n + 1) ^ (NCLASS - b)` accommodates
  both ascending hops (`fut n lo`) and the one-shot stale-hop budget (`failB n oc`).
* A CPU holding or being served at a hop chain `ch` (`hopBusyP`) releases `ch`
  without acquiring any further chain, in at most `hopOwn s.g c ≤ LEND_HOP ≤ LEND_OWN`
  steps of its own.

concurrency/gatelock_rank.lean at the twin listing's pcs (Linear
PEB-1144), and NOT A COPY: here a release that loses its retake of
the gate walks the chain from the gate's thread (318 to 459), so a
release's rank has what a blocker's has.

* The two static tables (`stat`, `hopStat`) are computed afresh for
  the 598 instructions: every step between busy pcs that is not one
  of `rkPcs` lowers the table (`tblR`), and each of `rkPcs` keeps
  the difference it has in gatelock_rank.lean. The second walk's
  values are the first walk's plus 4 (its exit, 460, is 4
  instructions further from the chain's release than 241 is); its
  hop values are the first walk's. The release's stretch before the
  walk is 7 longer for the retake (306 to 312): 205 at its ticket
  served (there 198), 227 at its clear of the owner word.
* The largest own rank is still `244`, at the block path's start,
  and the largest hop rank `139`: `LEND_OWN` (`1530`) and
  `LEND_HOP` (`256`) keep their numbers.
* The dynamic terms of a release, from its clear of the owner word
  to the start of its walk (272 to 319), are the hop terms a
  blocker has before its walk (`kH = 1`): it may yet lose the
  retake and walk. In the walk they are the walk's, with
  `staleHop2` for `staleHop` (`kH = 13, 14` for `3, 4`). On the
  pop's side (461 on) and at the walk's exit they are gone.
* `t192` is the same term at 411; `PLe` (the level asked is at most
  `NPRIO`) is said of the second walk too, entered at 317 and kept
  at 340 by `qP`.
* The cases of 318 to 459 are those of 99 to 240 with 219 added to
  each pc; 319 and 459 read the level's bound from the scan
  layer's clauses (`pInit`, `pW`), the first walk's from `pB`.

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n}

/-! ## Busy and hop-busy pcs, and the DAG tables -/

/-- In a tenure of a chain or on the way to one: block path (`34..50`, `54..245`)
and release (`272..555`). -/
abbrev busyP (p : Nat) : Prop :=
  (34 ≤ p ∧ p ≤ 50) ∨ (54 ≤ p ∧ p ≤ 245) ∨ (272 ≤ p ∧ p ≤ 555)
def busyB (p : Nat) : Bool := rg 34 50 p || rg 54 245 p || rg 272 555 p

/-- Waiting for or holding a hop chain (`ch`) until its release (`108, 179, 205, 212`). -/
abbrev hopBusyP (p : Nat) : Prop :=
  (197 ≤ p ∧ p ≤ 205) ∨ (209 ≤ p ∧ p ≤ 212) ∨ (215 ≤ p ∧ p ≤ 240) ∨
  (101 ≤ p ∧ p ≤ 108) ∨ (113 ≤ p ∧ p ≤ 179) ∨
  (416 ≤ p ∧ p ≤ 424) ∨ (428 ≤ p ∧ p ≤ 431) ∨ (434 ≤ p ∧ p ≤ 459) ∨
  (320 ≤ p ∧ p ≤ 327) ∨ (332 ≤ p ∧ p ≤ 398)
def hopBusyB (p : Nat) : Bool :=
  rg 197 205 p || rg 209 212 p || rg 215 240 p || rg 101 108 p || rg 113 179 p ||
  rg 416 424 p || rg 428 431 p || rg 434 459 p || rg 320 327 p || rg 332 398 p

/-- Holding a hop chain `b` (`hopNewP` or `hopOldP` with `ch ≠ 0`). -/
def holdsHop (c : Cpu) (b : Nat) : Prop :=
  (hopNewP c.pc ∧ b = c.l "ch") ∨ (hopOldP c.pc ∧ c.l "ch" ≠ 0 ∧ b = c.l "ch")

instance (c : Cpu) (b : Nat) : Decidable (holdsHop c b) := by unfold holdsHop; infer_instance

/-- The DAG longest path to exit `busyP`, with loops cut at credited edges. -/
def stat : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 244, 243, 242, 241, 240, 239, 238, 237, 230, 230, 230, 230, 230, 230,
  229, 228, 1, 0, 0, 0, 227, 226, 225, 224, 223, 222, 221, 220, 216, 220,
  219, 218, 217, 216, 215, 214, 149, 154, 153, 152, 149, 148, 152, 151, 150, 148,
  147, 146, 145, 144, 143, 142, 141, 140, 139, 138, 137, 136, 135, 135, 134, 133,
  132, 131, 130, 129, 128, 63, 62, 61, 60, 59, 58, 10, 9, 8, 7, 6,
  1, 57, 56, 54, 56, 55, 54, 58, 57, 55, 54, 57, 56, 55, 53, 52,
  51, 50, 42, 41, 50, 49, 46, 45, 44, 43, 48, 47, 46, 45, 44, 43,
  42, 41, 40, 39, 38, 33, 38, 37, 36, 35, 34, 33, 32, 31, 30, 22,
  21, 30, 29, 26, 25, 24, 23, 28, 27, 26, 25, 24, 23, 22, 21, 20,
  19, 18, 17, 16, 15, 14, 13, 6, 13, 12, 11, 10, 9, 1, 170, 8,
  7, 6, 1, 162, 161, 154, 154, 154, 154, 154, 154, 153, 152, 8, 7, 6,
  1, 151, 150, 149, 8, 7, 6, 148, 147, 146, 130, 146, 145, 144, 143, 142,
  141, 141, 140, 139, 138, 138, 137, 136, 135, 134, 133, 132, 132, 131, 130, 129,
  128, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  227, 226, 225, 224, 223, 222, 221, 1, 221, 220, 219, 218, 217, 216, 215, 214,
  213, 212, 205, 205, 205, 205, 205, 205, 204, 203, 202, 201, 197, 201, 200, 199,
  198, 197, 196, 195, 194, 193, 192, 191, 190, 137, 136, 135, 10, 134, 133, 132,
  67, 66, 65, 64, 63, 62, 14, 13, 12, 11, 10, 5, 61, 60, 58, 60,
  59, 58, 62, 61, 59, 58, 61, 60, 59, 57, 56, 55, 54, 46, 45, 54,
  53, 50, 49, 48, 47, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42,
  37, 42, 41, 40, 39, 38, 37, 36, 35, 34, 26, 25, 34, 33, 30, 29,
  28, 27, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19,
  18, 17, 10, 17, 16, 15, 14, 13, 5, 174, 12, 11, 10, 5, 166, 165,
  158, 158, 158, 158, 158, 158, 157, 156, 12, 11, 10, 5, 155, 154, 153, 12,
  11, 10, 152, 151, 150, 134, 150, 149, 148, 147, 146, 145, 145, 144, 143, 142,
  142, 141, 140, 139, 138, 137, 136, 136, 135, 134, 133, 132, 9, 189, 188, 13,
  12, 11, 10, 9, 187, 122, 121, 108, 123, 122, 120, 119, 118, 117, 116, 116,
  115, 114, 113, 113, 112, 111, 110, 109, 19, 18, 17, 16, 108, 107, 106, 105,
  104, 91, 106, 105, 103, 102, 101, 100, 99, 98, 97, 32, 31, 29, 31, 30,
  29, 33, 32, 30, 29, 32, 31, 30, 28, 27, 26, 18, 17, 26, 25, 22,
  21, 20, 19, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12,
  11, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0
]

def st (p : Nat) : Nat := stat.getD p 0

/-- The DAG longest path to release a hop chain (`108, 179, 205, 212`). -/
def hopStat : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 48, 47, 46, 45, 44, 43, 2, 1, 0, 0, 0,
  0, 42, 41, 39, 41, 40, 39, 43, 42, 40, 39, 42, 41, 40, 38, 37,
  36, 35, 27, 26, 35, 34, 31, 30, 29, 28, 33, 32, 31, 30, 29, 28,
  27, 26, 25, 24, 23, 18, 23, 22, 21, 20, 19, 18, 17, 16, 15, 7,
  6, 15, 14, 11, 10, 9, 8, 13, 12, 11, 10, 9, 8, 7, 6, 5,
  4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 139, 139, 139, 139, 139, 139, 138, 137, 1, 0, 0,
  0, 136, 135, 134, 1, 0, 0, 133, 132, 131, 115, 131, 130, 129, 128, 127,
  126, 126, 125, 124, 123, 123, 122, 121, 120, 119, 118, 117, 117, 116, 115, 114,
  113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  48, 47, 46, 45, 44, 43, 2, 1, 0, 0, 0, 0, 42, 41, 39, 41,
  40, 39, 43, 42, 40, 39, 42, 41, 40, 38, 37, 36, 35, 27, 26, 35,
  34, 31, 30, 29, 28, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23,
  18, 23, 22, 21, 20, 19, 18, 17, 16, 15, 7, 6, 15, 14, 11, 10,
  9, 8, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  139, 139, 139, 139, 139, 139, 138, 137, 1, 0, 0, 0, 136, 135, 134, 1,
  0, 0, 133, 132, 131, 115, 131, 130, 129, 128, 127, 126, 126, 125, 124, 123,
  123, 122, 121, 120, 119, 118, 117, 117, 116, 115, 114, 113, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0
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
def LEND_OWN : Nat := 1530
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

def kA (p : Nat) : Nat := if p = 70 ∨ p = 78 then 1 else if 71 ≤ p ∧ p ≤ 77 then 2 else 0
def kB (p : Nat) : Nat :=
  if (101 ≤ p ∧ p ≤ 117) ∨ (320 ≤ p ∧ p ≤ 336) then 3
  else if p = 118 ∨ p = 125 ∨ p = 337 ∨ p = 344 then 1
  else if (119 ≤ p ∧ p ≤ 124) ∨ (338 ≤ p ∧ p ≤ 343) then 2 else 0
def kC (p : Nat) : Nat := if 469 ≤ p ∧ p ≤ 499 then 1 else 0
def kD (p : Nat) : Nat :=
  if 507 ≤ p ∧ p ≤ 511 then 3 else if p = 512 ∨ p = 519 then 1
  else if (513 ≤ p ∧ p ≤ 515) ∨ p = 517 ∨ p = 518 then 2 else 0
def kH (p : Nat) : Nat :=
  if (34 ≤ p ∧ p ≤ 50) ∨ (54 ≤ p ∧ p ≤ 100) ∨ (272 ≤ p ∧ p ≤ 319) then 1
  else if (101 ≤ p ∧ p ≤ 189) ∨ (320 ≤ p ∧ p ≤ 408) then 2
  else if p = 190 ∨ p = 192 ∨ p = 195 ∨ p = 196 then 3
  else if 197 ≤ p ∧ p ≤ 204 then 4
  else if (209 ≤ p ∧ p ≤ 212) ∨ (215 ≤ p ∧ p ≤ 240) ∨ (428 ≤ p ∧ p ≤ 431) ∨ (434 ≤ p ∧ p ≤ 459) then 5
  else if p = 409 ∨ p = 411 ∨ p = 414 ∨ p = 415 then 13
  else if 416 ≤ p ∧ p ≤ 423 then 14
  else 0
def kS (p : Nat) : Nat :=
  if 42 ≤ p ∧ p ≤ 46 then p - 41 else if 290 ≤ p ∧ p ≤ 294 then p - 289
  else if 197 ≤ p ∧ p ≤ 201 then p - 191 else if 416 ≤ p ∧ p ≤ 420 then p - 410 else 0
def kP (p : Nat) : Nat := if (34 ≤ p ∧ p ≤ 41) ∨ (272 ≤ p ∧ p ≤ 289) then 1 else 0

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
  else if k = 13 then
    if c.l "ch" = 0 then 0
    else (@ite _ (staleHop2 s c) (Classical.propDecidable _) 0
            (hopG n (c.l "ch") + failB n (c.l "oc"))) + LEND_WAIT n (c.l "ch")
  else if k = 14 then
    @ite _ (staleHop2 s c) (Classical.propDecidable _) 0 (hopG n (c.l "ch") + failB n (c.l "oc"))
  else 0

def t192 (c : Cpu) : Nat :=
  if (c.pc = 192 ∨ c.pc = 411) ∧ c.l "ch" ≠ 0 then st 195 else 0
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
  tHop n (kH c.pc) s c + t192 c + tSpin (kS c.pc) s.g c + tPre n (kP c.pc) s.g c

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
  (!busyB p || !busyB q || (decide (st q < st p) && (q != 192 && q != 411) &&
    compOK kA ["b", "q"] p q d && compOK kB ["p", "q"] p q d && compOK kC ["q"] p q d &&
    compOK kD ["p", "q"] p q d && compHOK p q d &&
    compOK kS ["ch", "b", "sv", "tk"] p q d && compOK kP ["l"] p q d)) &&
  (!hopBusyB p || !hopBusyB q || (decide (hopSt q < hopSt p) &&
    compOK kB ["p", "q"] p q d && compOK kS ["ch", "b", "sv", "tk"] p q d))

def nOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "lk_owner" && ins.keepsW "lk_next" &&
  (!busyB p || ins.keepsW "cls") && !decide (waitP p) &&
  !(p == 190 || p == 192 || p == 195 || p == 196 || p == 202 || p == 203 || p == 204) &&
  !(p == 409 || p == 411 || p == 414 || p == 415 || p == 421 || p == 422 || p == 423) &&
  (ins.nextPcs p).all fun q =>
    holdsSameB p q ins.def? && (decide (waitP p) == decide (waitP q)) && rkOK p q ins.def?

def rkPcs : List Nat :=
  [41, 42, 43, 44, 45, 46, 50, 69, 70, 77, 100, 101, 107, 108, 112, 117, 118, 121, 124, 178, 179, 189, 190, 191, 192, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 208, 212, 239, 240, 245, 289, 290, 291, 292, 293, 294, 319, 320, 326, 327, 331, 336, 337, 340, 343, 397, 398, 408, 409, 410, 411, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 427, 431, 458, 459, 468, 471, 497, 506, 511, 512, 518, 555]

set_option maxRecDepth 100000 in
theorem tblR : allPcs progL.1 598 (fun p => rkPcs.contains p) nOK = true := by
  decide +kernel

theorem st_pos : ∀ p, p < 598 → busyB p = true → 1 ≤ st p := by decide +kernel
theorem st_le : ∀ p, p < 598 → st p ≤ 244 := by decide +kernel
theorem st_rel : ∀ p, p < 598 → 295 ≤ p → st p ≤ 205 := by decide +kernel
theorem hopSt_pos : ∀ p, p < 598 → hopBusyB p = true → 1 ≤ hopSt p := by decide +kernel
theorem hopSt_le : ∀ p, p < 598 → hopSt p ≤ 139 := by decide +kernel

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
    (hi : prog[(s.cpu m).pc]? = some ins) (hN : (s.cpu m).pc < 598)
    (hx : nOK (s.cpu m).pc ins = true) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  simp only [nOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨hek, k1⟩, k2⟩, kcls⟩, hnw⟩, hns⟩, hns2⟩, hq⟩ := hx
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
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hne192⟩, hA⟩, hB⟩, hC⟩, hD⟩, hH⟩, hS⟩, hP⟩, _⟩ := c3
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
      have d192 : t192 r.2 ≤ t192 (s.cpu m) := by
        unfold t192; simp [r, hne192]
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
          have hnot34 : kH (s.cpu m).pc ≠ 3 ∧ kH (s.cpu m).pc ≠ 4 ∧ kH (s.cpu m).pc ≠ 13 ∧
              kH (s.cpu m).pc ≠ 14 := by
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
            simp only [hk1, hnot34.1, hnot34.2.1, hnot34.2.2.1, hnot34.2.2.2, ↓reduceIte]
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
      dsimp only [r] at dA dB dC dD d192 dS dP dH ⊢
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

abbrev pleP (p : Nat) : Prop := (507 ≤ p ∧ p ≤ 515) ∨ (517 ≤ p ∧ p ≤ 519) ∨ (318 ≤ p ∧ p ≤ 459)
def pleB (p : Nat) : Bool := rg 507 515 p || rg 517 519 p || rg 318 459 p

theorem pleB_iff {p : Nat} : pleB p = true ↔ pleP p := by
  simp [pleB, rg, pleP, or_assoc]

def PLe (s : Sys n) : Prop := ∀ k, pleP (s.cpu k).pc → (s.cpu k).l "p" ≤ NPRIO

def plOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => stayOK pleB ["p"] p q ins.def?

set_option maxRecDepth 100000 in
theorem tblPl : allPcs progL.1 598 (fun p => p == 506 || p == 317 || p == 340) plOK = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ple_step (hI : Inv s) (hP : PLe s) (m : Fin n) (v : Nat) : PLe (step prog s m v) := by
  by_cases hN' : 598 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hP
  have hN : (s.cpu m).pc < 598 := by omega
  by_cases hp : (s.cpu m).pc = 506
  · rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
    simp only [execInstr, Expr.eval]
    intro k hk
    by_cases e : k = m
    · subst e; simp [upd_same, upd_apply, NPRIO, Concurrency.Lend.NPRIO]
    · simp only [upd_ne _ _ _ _ e] at hk ⊢; exact hP k hk
  by_cases hp2 : (s.cpu m).pc = 317
  · rw [step_plain (by rw [hp2, prog_eq]; rfl) rfl]
    simp only [execInstr, Expr.eval]
    intro k hk
    by_cases e : k = m
    · subst e; simp [upd_same, upd_apply, NPRIO, Concurrency.Lend.NPRIO]
    · simp only [upd_ne _ _ _ _ e] at hk ⊢; exact hP k hk
  by_cases hp3 : (s.cpu m).pc = 340
  · have hq := (hI.cpu m).qP (Or.inr (by omega))
    have hpm := hP m (by unfold pleP; omega)
    rw [step_plain (by rw [hp3, prog_eq]; rfl) rfl]
    simp only [execInstr, Expr.eval]
    intro k hk
    by_cases e : k = m
    · subst e; simp only [upd_same, upd_apply, ↓reduceIte]; omega
    · simp only [upd_ne _ _ _ _ e] at hk ⊢; exact hP k hk
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblPl hN (by simp [hp, hp2, hp3])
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
  | next i v hr ih => exact ple_step (inv_reach hr) ih i v

/-! ## Table values at named pcs -/

theorem st_41 : st 41 = 237 := by decide +kernel
theorem st_42 : st 42 = 230 := by decide +kernel
theorem st_43 : st 43 = 230 := by decide +kernel
theorem st_44 : st 44 = 230 := by decide +kernel
theorem st_45 : st 45 = 230 := by decide +kernel
theorem st_46 : st 46 = 230 := by decide +kernel
theorem st_47 : st 47 = 230 := by decide +kernel
theorem st_50 : st 50 = 1 := by decide +kernel
theorem st_51 : st 51 = 0 := by decide +kernel
theorem st_69 : st 69 = 214 := by decide +kernel
theorem st_70 : st 70 = 149 := by decide +kernel
theorem st_71 : st 71 = 154 := by decide +kernel
theorem st_77 : st 77 = 151 := by decide +kernel
theorem st_78 : st 78 = 150 := by decide +kernel
theorem st_79 : st 79 = 148 := by decide +kernel
theorem st_100 : st 100 = 128 := by decide +kernel
theorem st_101 : st 101 = 63 := by decide +kernel
theorem st_102 : st 102 = 62 := by decide +kernel
theorem st_107 : st 107 = 10 := by decide +kernel
theorem st_108 : st 108 = 9 := by decide +kernel
theorem st_109 : st 109 = 8 := by decide +kernel
theorem st_111 : st 111 = 6 := by decide +kernel
theorem st_112 : st 112 = 1 := by decide +kernel
theorem st_117 : st 117 = 55 := by decide +kernel
theorem st_118 : st 118 = 54 := by decide +kernel
theorem st_119 : st 119 = 58 := by decide +kernel
theorem st_121 : st 121 = 55 := by decide +kernel
theorem st_122 : st 122 = 54 := by decide +kernel
theorem st_124 : st 124 = 56 := by decide +kernel
theorem st_125 : st 125 = 55 := by decide +kernel
theorem st_126 : st 126 = 53 := by decide +kernel
theorem st_178 : st 178 = 17 := by decide +kernel
theorem st_179 : st 179 = 16 := by decide +kernel
theorem st_180 : st 180 = 15 := by decide +kernel
theorem st_182 : st 182 = 13 := by decide +kernel
theorem st_189 : st 189 = 1 := by decide +kernel
theorem st_190 : st 190 = 170 := by decide +kernel
theorem st_191 : st 191 = 8 := by decide +kernel
theorem st_192 : st 192 = 7 := by decide +kernel
theorem st_193 : st 193 = 6 := by decide +kernel
theorem st_194 : st 194 = 1 := by decide +kernel
theorem st_195 : st 195 = 162 := by decide +kernel
theorem st_196 : st 196 = 161 := by decide +kernel
theorem st_197 : st 197 = 154 := by decide +kernel
theorem st_198 : st 198 = 154 := by decide +kernel
theorem st_199 : st 199 = 154 := by decide +kernel
theorem st_200 : st 200 = 154 := by decide +kernel
theorem st_201 : st 201 = 154 := by decide +kernel
theorem st_202 : st 202 = 154 := by decide +kernel
theorem st_203 : st 203 = 153 := by decide +kernel
theorem st_204 : st 204 = 152 := by decide +kernel
theorem st_205 : st 205 = 8 := by decide +kernel
theorem st_206 : st 206 = 7 := by decide +kernel
theorem st_208 : st 208 = 1 := by decide +kernel
theorem st_209 : st 209 = 151 := by decide +kernel
theorem st_212 : st 212 = 8 := by decide +kernel
theorem st_213 : st 213 = 7 := by decide +kernel
theorem st_239 : st 239 = 129 := by decide +kernel
theorem st_240 : st 240 = 128 := by decide +kernel
theorem st_245 : st 245 = 1 := by decide +kernel
theorem st_246 : st 246 = 0 := by decide +kernel
theorem st_289 : st 289 = 212 := by decide +kernel
theorem st_290 : st 290 = 205 := by decide +kernel
theorem st_291 : st 291 = 205 := by decide +kernel
theorem st_292 : st 292 = 205 := by decide +kernel
theorem st_293 : st 293 = 205 := by decide +kernel
theorem st_294 : st 294 = 205 := by decide +kernel
theorem st_295 : st 295 = 205 := by decide +kernel
theorem st_468 : st 468 = 187 := by decide +kernel
theorem st_469 : st 469 = 122 := by decide +kernel
theorem st_471 : st 471 = 108 := by decide +kernel
theorem st_472 : st 472 = 123 := by decide +kernel
theorem st_497 : st 497 = 91 := by decide +kernel
theorem st_498 : st 498 = 106 := by decide +kernel
theorem st_506 : st 506 = 97 := by decide +kernel
theorem st_507 : st 507 = 32 := by decide +kernel
theorem st_511 : st 511 = 30 := by decide +kernel
theorem st_512 : st 512 = 29 := by decide +kernel
theorem st_513 : st 513 = 33 := by decide +kernel
theorem st_518 : st 518 = 31 := by decide +kernel
theorem st_519 : st 519 = 30 := by decide +kernel
theorem st_520 : st 520 = 28 := by decide +kernel
theorem st_555 : st 555 = 1 := by decide +kernel
theorem st_556 : st 556 = 0 := by decide +kernel
theorem hst_101 : hopSt 101 = 48 := by decide +kernel
theorem hst_102 : hopSt 102 = 47 := by decide +kernel
theorem hst_107 : hopSt 107 = 2 := by decide +kernel
theorem hst_108 : hopSt 108 = 1 := by decide +kernel
theorem hst_109 : hopSt 109 = 0 := by decide +kernel
theorem hst_111 : hopSt 111 = 0 := by decide +kernel
theorem hst_117 : hopSt 117 = 40 := by decide +kernel
theorem hst_118 : hopSt 118 = 39 := by decide +kernel
theorem hst_119 : hopSt 119 = 43 := by decide +kernel
theorem hst_121 : hopSt 121 = 40 := by decide +kernel
theorem hst_122 : hopSt 122 = 39 := by decide +kernel
theorem hst_124 : hopSt 124 = 41 := by decide +kernel
theorem hst_125 : hopSt 125 = 40 := by decide +kernel
theorem hst_126 : hopSt 126 = 38 := by decide +kernel
theorem hst_178 : hopSt 178 = 2 := by decide +kernel
theorem hst_179 : hopSt 179 = 1 := by decide +kernel
theorem hst_180 : hopSt 180 = 0 := by decide +kernel
theorem hst_182 : hopSt 182 = 0 := by decide +kernel
theorem hst_197 : hopSt 197 = 139 := by decide +kernel
theorem hst_198 : hopSt 198 = 139 := by decide +kernel
theorem hst_199 : hopSt 199 = 139 := by decide +kernel
theorem hst_200 : hopSt 200 = 139 := by decide +kernel
theorem hst_201 : hopSt 201 = 139 := by decide +kernel
theorem hst_202 : hopSt 202 = 139 := by decide +kernel
theorem hst_203 : hopSt 203 = 138 := by decide +kernel
theorem hst_204 : hopSt 204 = 137 := by decide +kernel
theorem hst_205 : hopSt 205 = 1 := by decide +kernel
theorem hst_206 : hopSt 206 = 0 := by decide +kernel
theorem hst_209 : hopSt 209 = 136 := by decide +kernel
theorem hst_212 : hopSt 212 = 1 := by decide +kernel
theorem hst_213 : hopSt 213 = 0 := by decide +kernel
theorem hst_239 : hopSt 239 = 114 := by decide +kernel
theorem hst_240 : hopSt 240 = 113 := by decide +kernel
theorem st_319 : st 319 = 132 := by decide +kernel
theorem st_320 : st 320 = 67 := by decide +kernel
theorem st_321 : st 321 = 66 := by decide +kernel
theorem st_326 : st 326 = 14 := by decide +kernel
theorem st_327 : st 327 = 13 := by decide +kernel
theorem st_328 : st 328 = 12 := by decide +kernel
theorem st_330 : st 330 = 10 := by decide +kernel
theorem st_331 : st 331 = 5 := by decide +kernel
theorem st_336 : st 336 = 59 := by decide +kernel
theorem st_337 : st 337 = 58 := by decide +kernel
theorem st_338 : st 338 = 62 := by decide +kernel
theorem st_340 : st 340 = 59 := by decide +kernel
theorem st_341 : st 341 = 58 := by decide +kernel
theorem st_343 : st 343 = 60 := by decide +kernel
theorem st_344 : st 344 = 59 := by decide +kernel
theorem st_345 : st 345 = 57 := by decide +kernel
theorem st_397 : st 397 = 21 := by decide +kernel
theorem st_398 : st 398 = 20 := by decide +kernel
theorem st_399 : st 399 = 19 := by decide +kernel
theorem st_401 : st 401 = 17 := by decide +kernel
theorem st_408 : st 408 = 5 := by decide +kernel
theorem st_409 : st 409 = 174 := by decide +kernel
theorem st_410 : st 410 = 12 := by decide +kernel
theorem st_411 : st 411 = 11 := by decide +kernel
theorem st_412 : st 412 = 10 := by decide +kernel
theorem st_413 : st 413 = 5 := by decide +kernel
theorem st_414 : st 414 = 166 := by decide +kernel
theorem st_415 : st 415 = 165 := by decide +kernel
theorem st_416 : st 416 = 158 := by decide +kernel
theorem st_417 : st 417 = 158 := by decide +kernel
theorem st_418 : st 418 = 158 := by decide +kernel
theorem st_419 : st 419 = 158 := by decide +kernel
theorem st_420 : st 420 = 158 := by decide +kernel
theorem st_421 : st 421 = 158 := by decide +kernel
theorem st_422 : st 422 = 157 := by decide +kernel
theorem st_423 : st 423 = 156 := by decide +kernel
theorem st_424 : st 424 = 12 := by decide +kernel
theorem st_425 : st 425 = 11 := by decide +kernel
theorem st_427 : st 427 = 5 := by decide +kernel
theorem st_428 : st 428 = 155 := by decide +kernel
theorem st_431 : st 431 = 12 := by decide +kernel
theorem st_432 : st 432 = 11 := by decide +kernel
theorem st_458 : st 458 = 133 := by decide +kernel
theorem st_459 : st 459 = 132 := by decide +kernel
theorem hst_320 : hopSt 320 = 48 := by decide +kernel
theorem hst_321 : hopSt 321 = 47 := by decide +kernel
theorem hst_326 : hopSt 326 = 2 := by decide +kernel
theorem hst_327 : hopSt 327 = 1 := by decide +kernel
theorem hst_328 : hopSt 328 = 0 := by decide +kernel
theorem hst_330 : hopSt 330 = 0 := by decide +kernel
theorem hst_336 : hopSt 336 = 40 := by decide +kernel
theorem hst_337 : hopSt 337 = 39 := by decide +kernel
theorem hst_338 : hopSt 338 = 43 := by decide +kernel
theorem hst_340 : hopSt 340 = 40 := by decide +kernel
theorem hst_341 : hopSt 341 = 39 := by decide +kernel
theorem hst_343 : hopSt 343 = 41 := by decide +kernel
theorem hst_344 : hopSt 344 = 40 := by decide +kernel
theorem hst_345 : hopSt 345 = 38 := by decide +kernel
theorem hst_397 : hopSt 397 = 2 := by decide +kernel
theorem hst_398 : hopSt 398 = 1 := by decide +kernel
theorem hst_399 : hopSt 399 = 0 := by decide +kernel
theorem hst_401 : hopSt 401 = 0 := by decide +kernel
theorem hst_416 : hopSt 416 = 139 := by decide +kernel
theorem hst_417 : hopSt 417 = 139 := by decide +kernel
theorem hst_418 : hopSt 418 = 139 := by decide +kernel
theorem hst_419 : hopSt 419 = 139 := by decide +kernel
theorem hst_420 : hopSt 420 = 139 := by decide +kernel
theorem hst_421 : hopSt 421 = 139 := by decide +kernel
theorem hst_422 : hopSt 422 = 138 := by decide +kernel
theorem hst_423 : hopSt 423 = 137 := by decide +kernel
theorem hst_424 : hopSt 424 = 1 := by decide +kernel
theorem hst_425 : hopSt 425 = 0 := by decide +kernel
theorem hst_428 : hopSt 428 = 136 := by decide +kernel
theorem hst_431 : hopSt 431 = 1 := by decide +kernel
theorem hst_432 : hopSt 432 = 0 := by decide +kernel
theorem hst_458 : hopSt 458 = 114 := by decide +kernel
theorem hst_459 : hopSt 459 = 113 := by decide +kernel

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

theorem rkf_69 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 69) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_69, st_70] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_77 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 77) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_77, st_78] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_100 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 100) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hpB := (hI.cpu m).pB (by omega)
  have hNP : NPRIO = 4 := rfl
  have hoc := (hI.cpu m).ocK (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_100, st_101, hoc] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_319 (hI : Inv s) (hS : Scan s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 319) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hpB : (s.cpu m).l "p" ≤ NPRIO := by
    rw [(hS m).pInit (Or.inl (by omega))]; exact Nat.le_refl _
  have hNP : NPRIO = 4 := rfl
  have hoc := (hI.cpu m).ocK (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
    fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_319, st_320, hoc] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_101 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 101) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_101, st_102] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_101, hst_102] <;>
      (repeat' split) <;> omega

theorem rkf_320 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 320) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_320, st_321] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_320, hst_321] <;>
      (repeat' split) <;> omega

theorem rkf_117 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 117) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_117, st_118] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_117, hst_118] <;>
      (repeat' split) <;> omega

theorem rkf_336 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 336) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_336, st_337] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_336, hst_337] <;>
      (repeat' split) <;> omega

theorem rkf_121 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 121) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_121, st_122] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_121, hst_122] <;>
      (repeat' split) <;> omega

theorem rkf_340 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 340) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_340, st_341] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_340, hst_341] <;>
      (repeat' split) <;> omega

theorem rkf_124 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 124) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_124, st_125] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_124, hst_125] <;>
      (repeat' split) <;> omega

theorem rkf_343 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 343) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_343, st_344] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_343, hst_344] <;>
      (repeat' split) <;> omega

theorem rkf_191 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 191) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_191, st_192] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_410 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 410) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_410, st_411] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_239 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 239) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_239, st_240, hchP] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_239, hst_240] <;>
      (repeat' split) <;> omega

theorem rkf_458 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 458) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_458, st_459, hchP] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_458, hst_459] <;>
      (repeat' split) <;> omega

theorem rkf_240 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 240) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_240, st_101, hchP] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_240, hst_101] <;>
      (repeat' split) <;> omega

theorem rkf_459 (hI : Inv s) (hS : Scan s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 459) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hpB := (hS m).pW (by omega) (Or.inr (Or.inl (by omega)))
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_459, st_320, hchP] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_459, hst_320] <;>
      (repeat' split) <;> omega

theorem rkf_468 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 468) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_468, st_469] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_471 (hI : Inv s) (m : Fin n) (v : Nat) (hq : (s.cpu m).l "q" < NPRIO) (hp : (s.cpu m).pc = 471) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_471, st_472] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_497 (hI : Inv s) (m : Fin n) (v : Nat) (hq : (s.cpu m).l "q" < NPRIO) (hp : (s.cpu m).pc = 497) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_497, st_498] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_506 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 506) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_506, st_507] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_511 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 511) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_511, st_512] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_518 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 518) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, curCh, LVL, NPRIO, Concurrency.Lend.NPRIO, hp, upd_apply, st_518, st_519] <;>
      (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;>
      (repeat' split) <;> omega

theorem rkf_70 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 70) :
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_70, st_71] <;> (repeat' split) <;> omega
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_70, st_79] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;> (repeat' split) <;> omega

theorem rkf_107 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 107) :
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_107, st_108, hc] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_107, hst_108] <;> (repeat' split) <;> omega
  · have hc0 : (s.cpu m).l "ch" = 0 := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hc0, not_true_eq_false, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_107, st_111, hc0] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_107] <;> (repeat' split) <;> omega

theorem rkf_326 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 326) :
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_326, st_327, hc] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_326, hst_327] <;> (repeat' split) <;> omega
  · have hc0 : (s.cpu m).l "ch" = 0 := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hc0, not_true_eq_false, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_326, st_330, hc0] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_326] <;> (repeat' split) <;> omega

theorem rkf_118 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 118) :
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_118, st_119] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_118, hst_119] <;> (repeat' split) <;> omega
  · simp only [hc, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_118, st_126] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_118, hst_126] <;> (repeat' split) <;> omega

theorem rkf_337 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 337) :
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_337, st_338] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_337, hst_338] <;> (repeat' split) <;> omega
  · simp only [hc, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_337, st_345] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_337, hst_345] <;> (repeat' split) <;> omega

theorem rkf_178 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 178) :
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_178, st_179, hc] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_178, hst_179] <;> (repeat' split) <;> omega
  · have hc0 : (s.cpu m).l "ch" = 0 := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hc0, not_true_eq_false, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_178, st_182, hc0] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_178] <;> (repeat' split) <;> omega

theorem rkf_397 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 397) :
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_397, st_398, hc] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_397, hst_398] <;> (repeat' split) <;> omega
  · have hc0 : (s.cpu m).l "ch" = 0 := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hc0, not_true_eq_false, decide_false, ↓reduceIte]
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply, hc0]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_397, st_401, hc0] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_397] <;> (repeat' split) <;> omega

theorem rkf_512 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 512) :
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_512, st_513] <;> (repeat' split) <;> omega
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
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, curCh, LVL, hp, upd_apply, st_512, st_520] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply] <;> (repeat' split) <;> omega

theorem rkf_112 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 112) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) :=
  ((hI.cpu m).dead (by omega)).elim

theorem rkf_331 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 331) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) :=
  ((hI.cpu m).dead (by omega)).elim

theorem rkf_194 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 194) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) :=
  ((hI.cpu m).dead (by omega)).elim

theorem rkf_413 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 413) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) :=
  ((hI.cpu m).dead (by omega)).elim

theorem rkf_208 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 208) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) :=
  ((hI.cpu m).dead (by omega)).elim

theorem rkf_427 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 427) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) :=
  ((hI.cpu m).dead (by omega)).elim

theorem rkf_189 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 189) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hI := inv_reach hr
  have hsc := (hI.cpu m).scAbove (by omega)
  have hasc := hop_ascends_at_189 hn hr m v hp
  have hstep : step prog s m v =
      { g := s.g,
        cpu := upd s.cpu m { s.cpu m with pc := 190, l := upd (s.cpu m).l "ch" ((s.cpu m).l "sc") },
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      hp, upd_apply, st_189, st_190, hsc0, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    rcases hasc with ⟨hlt, hle⟩ | hst
    · have hG := hopG_step n hlt hle
      have hite : @ite Nat (staleHop
          { g := s.g,
            cpu := upd s.cpu m { pc := 190, id := (s.cpu m).id, l := upd (s.cpu m).l "ch" ((s.cpu m).l "sc") },
            ctx := s.ctx }
          { pc := 190, id := (s.cpu m).id, l := upd (s.cpu m).l "ch" ((s.cpu m).l "sc") })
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

theorem rkf_408 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 408) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hI := inv_reach hr
  have hsc := (hI.cpu m).scAbove (by omega)
  have hasc := hop_ascends_at_408 hn hr m v hp
  have hstep : step prog s m v =
      { g := s.g,
        cpu := upd s.cpu m { s.cpu m with pc := 409, l := upd (s.cpu m).l "ch" ((s.cpu m).l "sc") },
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      hp, upd_apply, st_408, st_409, hsc0, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    rcases hasc with ⟨hlt, hle⟩ | hst
    · have hG := hopG_step n hlt hle
      have hite : @ite Nat (staleHop2
          { g := s.g,
            cpu := upd s.cpu m { pc := 409, id := (s.cpu m).id, l := upd (s.cpu m).l "ch" ((s.cpu m).l "sc") },
            ctx := s.ctx }
          { pc := 409, id := (s.cpu m).id, l := upd (s.cpu m).l "ch" ((s.cpu m).l "sc") })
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

theorem rkf_190 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 190) :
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
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_190, st_192, st_195]
    by_cases hch0 : (s.cpu m).l "ch" = 0
    · simp only [hch0, ne_eq, not_true_eq_false, ↓reduceIte]; omega
    · simp only [hch0, ne_eq, not_false_eq_true, ↓reduceIte]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopBusyP, hp] at hhb

theorem rkf_409 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 409) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_409, st_411, st_414, st_195]
    by_cases hch0 : (s.cpu m).l "ch" = 0
    · simp only [hch0, ne_eq, not_true_eq_false, ↓reduceIte]; omega
    · simp only [hch0, ne_eq, not_false_eq_true, ↓reduceIte]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopBusyP, hp] at hhb

theorem rkf_195 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 195) :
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
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_195, st_196, hchP]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopBusyP, hp] at hhb

theorem rkf_414 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 414) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chPos (by omega)
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_414, st_195, st_415, hchP]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopBusyP, hp] at hhb

theorem rkf_202 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 202) :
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
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_202, st_203]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_202, hst_203]

theorem rkf_421 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 421) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_421, st_422]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_421, hst_422]

theorem rkf_203 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 203) :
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
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_203, st_204]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_203, hst_204]

theorem rkf_422 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 422) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
  · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_422, st_423]; omega
  · exact absurd hu.1 (by simp [waitP, hp])
  · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, LVL, hp, upd_apply, hst_422, hst_423]

theorem rkf_192 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 192) :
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
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, hc, st_192, st_193]; omega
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
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, hc, ne_eq, not_false_eq_true, st_192, st_195]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopBusyP, hp] at hhb

theorem rkf_411 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 411) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, hc, st_411, st_412]; omega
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
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, hc, ne_eq, not_false_eq_true, st_411, st_414, st_195]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopBusyP, hp] at hhb

theorem rkf_204 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 204) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have h204 := fun hs => staleHop_at_204 m v hp hs
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at h204 ⊢
  simp only [execInstr, Cond.eval, Expr.eval] at h204 ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at h204 ⊢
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
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_204, st_205]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, hp, hst_204, hst_205]
  · have hcF : (((s.cpu m).l "e1" != (s.cpu m).l "e0") || ((s.cpu m).l "ml" != (s.cpu m).l "l2")) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
      exact ⟨Classical.not_not.1 fun e => hc (Or.inl e), Classical.not_not.1 fun e => hc (Or.inr e)⟩
    simp only [hcF, Bool.false_eq_true, ↓reduceIte] at h204 ⊢
    have hns : ¬ staleHop s (s.cpu m) := fun hs => by have := h204 hs; omega
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]
    · simp [holdsHop, hopNewP, hopOldP, hp]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, hns, st_204, st_209]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, hp, hst_204, hst_209]

theorem rkf_423 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 423) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have h204 := fun hs => staleHop2_at_423 m v hp hs
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl] at h204 ⊢
  simp only [execInstr, Cond.eval, Expr.eval] at h204 ⊢
  simp only [upd_same, hp, Nat.reduceAdd] at h204 ⊢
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
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_423, st_424]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, hp, hst_423, hst_424]
  · have hcF : (((s.cpu m).l "e1" != (s.cpu m).l "e0") || ((s.cpu m).l "ml" != (s.cpu m).l "l2")) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
      exact ⟨Classical.not_not.1 fun e => hc (Or.inl e), Classical.not_not.1 fun e => hc (Or.inr e)⟩
    simp only [hcF, Bool.false_eq_true, ↓reduceIte] at h204 ⊢
    have hns : ¬ staleHop2 s (s.cpu m) := fun hs => by have := h204 hs; omega
    refine Or.inl ⟨rfl, rfl, fun b => ?_, fun b => ?_, ?_, fun hw => ?_, fun hw => ?_,
      fun _ _ => ?_, fun hu => ?_, fun hhb _ => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]
    · simp [holdsHop, hopNewP, hopOldP, hp]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [waitP, hp] at hw
    · simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, hns, st_423, st_428]; omega
    · exact absurd hu.1 (by simp [waitP, hp])
    · simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, hp, hst_423, hst_428]

theorem rkf_42 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 42) :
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
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_42, st_43, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_42, st_43, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_44 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 44) :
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
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_44, st_45, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_44, st_45, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_45 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 45) :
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
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_45, st_46, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_45, st_46, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_46 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 46) :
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
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_46, st_43, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_46, st_43, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_197 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 197) :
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_197, st_198, hu]
    omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_197, st_198, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_197, hst_198, hu] <;>
      (repeat' split) <;> omega

theorem rkf_416 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 416) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_416, st_417, hu]
    omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_416, st_417, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_416, hst_417, hu] <;>
      (repeat' split) <;> omega

theorem rkf_199 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 199) :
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_199, st_200, hu]
    omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_199, st_200, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_199, hst_200, hu] <;>
      (repeat' split) <;> omega

theorem rkf_418 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 418) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_418, st_419, hu]
    omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_418, st_419, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_418, hst_419, hu] <;>
      (repeat' split) <;> omega

theorem rkf_200 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 200) :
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_200, st_201, hu]
    omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_200, st_201, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_200, hst_201, hu] <;>
      (repeat' split) <;> omega

theorem rkf_419 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 419) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_419, st_420, hu]
    omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_419, st_420, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_419, hst_420, hu] <;>
      (repeat' split) <;> omega

theorem rkf_201 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 201) :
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_201, st_198, hu]
    by_cases hsv : (s.cpu m).l "sv" = (s.cpu m).l "tk" <;> simp only [hsv, ↓reduceIte] <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_201, st_198, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_201, hst_198, hu] <;>
      (repeat' split) <;> omega

theorem rkf_420 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 420) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_420, st_417, hu]
    by_cases hsv : (s.cpu m).l "sv" = (s.cpu m).l "tk" <;> simp only [hsv, ↓reduceIte] <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_420, st_417, hu]; omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, upd_apply, hst_420, hst_417, hu] <;>
      (repeat' split) <;> omega

theorem rkf_290 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 290) :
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
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_290, st_291, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_290, st_291, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_292 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 292) :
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
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_292, st_293, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_292, st_293, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_293 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 293) :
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
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_293, st_294, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_293, st_294, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_294 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 294) :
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
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_294, st_291, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, st_294, st_291, hu]
  · simp [hopBusyP, hp] at hhb

theorem rkf_43 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 43) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have h1 := hI.chains.sv m (by simp [freshP, hp])
  have h2 := (hI.chains.tk m (by simp [waitP, hp])).1
  have hch := (hI.cpu m).chB (by omega)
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
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, hp, st_43, st_44, hu, hc]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, hp, st_43, st_44, hu]
    · simp [hopBusyP, hp] at hhb
  · have hcE : (s.cpu m).l "sv" = (s.cpu m).l "tk" := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hcE, not_true_eq_false, decide_false, ↓reduceIte]
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP]; omega, by simp [waitP], hsv,
      fun x => ?_, fun x => ?_, ?_, fun hhh => ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP, hch]
    · simp [holdsHop, hopNewP, hopOldP, hp, hopP]
    · simp [wch, hopP, hp] at hsv
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, hp, st_43, st_47, hsv, hcE]
    · simp [hopP, hp] at hhh

theorem rkf_198 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 198) :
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
      simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_198, st_199, hu, hc]; omega
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_198, st_199, hu]; omega
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, hst_198, hst_199, hu, hc]
  · have hcE : (s.cpu m).l "sv" = (s.cpu m).l "tk" := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hcE, not_true_eq_false, decide_false, ↓reduceIte] at hstM ⊢
    have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP, hp], by simp [waitP], hsv,
      fun x => ?_, fun x => ?_, ?_, fun _ => ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP]
    · simp [holdsHop, hopNewP, hopOldP, hp, wch, hopP]
    · simp [wch, hopP, hp] at hsv
      simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_198, st_202, hsv, hcE]; omega
    · simp [wch, hopP, hp] at hsv
      simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, hst_198, hst_202, hsv, hcE]

theorem rkf_417 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 417) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have h1 := hI.chains.sv m (by simp [freshP, hp])
  have h2 := (hI.chains.tk m (by simp [waitP, hp])).1
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
      simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_417, st_418, hu, hc]; omega
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_417, st_418, hu]; omega
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, hst_417, hst_418, hu, hc]
  · have hcE : (s.cpu m).l "sv" = (s.cpu m).l "tk" := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hcE, not_true_eq_false, decide_false, ↓reduceIte] at hstM ⊢
    have hmon := stale_ite_le hstM (hopG n ((s.cpu m).l "ch") + failB n ((s.cpu m).l "oc"))
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP, hp], by simp [waitP], hsv,
      fun x => ?_, fun x => ?_, ?_, fun _ => ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP]
    · simp [holdsHop, hopNewP, hopOldP, hp, wch, hopP]
    · simp [wch, hopP, hp] at hsv
      simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      spinCh, notice, hp, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add, st_417, st_421, hsv, hcE]; omega
    · simp [wch, hopP, hp] at hsv
      simp [hopOwn, hopBusyP, kB, kS, tScan, tSpin, spinCh, notice, hp, hst_417, hst_421, hsv, hcE]

theorem rkf_291 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 291) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have h1 := hI.chains.sv m (by simp [freshP, hp])
  have h2 := (hI.chains.tk m (by simp [waitP, hp])).1
  have hch := (hI.cpu m).chB (by omega)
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
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, hp, st_291, st_292, hu, hc]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, hp, st_291, st_292, hu]
    · simp [hopBusyP, hp] at hhb
  · have hcE : (s.cpu m).l "sv" = (s.cpu m).l "tk" := Classical.not_not.1 hc
    simp only [bne_iff_ne, ne_eq, hcE, not_true_eq_false, decide_false, ↓reduceIte]
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP]; omega, by simp [waitP], hsv,
      fun x => ?_, fun x => ?_, ?_, fun hhh => ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP, hch]
    · simp [holdsHop, hopNewP, hopOldP, hp, hopP]
    · simp [wch, hopP, hp] at hsv
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
        spinCh, notice, hp, st_291, st_295, hsv, hcE]
    · simp [hopP, hp] at hhh

theorem rkf_41 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 41) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hch := (hI.cpu m).chB (by omega)
  have hoc := (hI.cpu m).ocK (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inl ⟨(s.cpu m).l "b", by funext x; simp [Store.set_def], fun x => ?_,
    fun x => ?_, fun x => ?_, by simp [waitP]; omega, by simp [waitP]; omega,
    by simp [wch, hopP, upd_apply, hp], by simp [upd_apply], by simp [busyP, hp], ?_⟩)
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · have hs := tSpin_le (kS 42)
      (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l "b") + 1))
      { pc := 42, id := (s.cpu m).id, l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "b")) }
    have hgcls : (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l "b") + 1)) "cls" = s.g "cls" := by
      funext x; simp [Store.set_def]
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, t192, tPre,
      hp, upd_apply, st_41, st_42, hch, hoc, hgcls] at hs ⊢
    omega

theorem rkf_289 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 289) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hch := (hI.cpu m).chB (by omega)
  have hoc := (hI.cpu m).ocK (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inl ⟨(s.cpu m).l "b", by funext x; simp [Store.set_def], fun x => ?_,
    fun x => ?_, fun x => ?_, by simp [waitP]; omega, by simp [waitP]; omega,
    by simp [wch, hopP, upd_apply, hp], by simp [upd_apply], by simp [busyP, hp], ?_⟩)
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [holdsHop, hopNewP, hopOldP, hp, upd_apply]
  · have hs := tSpin_le (kS 290)
      (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l "b") + 1))
      { pc := 290, id := (s.cpu m).id, l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "b")) }
    have hgcls : (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l "b") + 1)) "cls" = s.g "cls" := by
      funext x; simp [Store.set_def]
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, t192, tPre,
      hp, upd_apply, st_289, st_290, hch, hoc, hgcls] at hs ⊢
    omega

theorem rkf_196 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 196) :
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
  · have hs := tSpin_le (kS 197)
      (s.g.set "lk_next" ((s.cpu m).l "ch") (s.g "lk_next" ((s.cpu m).l "ch") + 1))
      { pc := 197, id := (s.cpu m).id, l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "ch")) }
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, t192, tPre,
      hp, upd_apply, st_196, st_197, hchP, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hs ⊢
    omega

theorem rkf_415 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 415) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chPos (by omega)
  have hstM : staleHop2 s (s.cpu m) → staleHop2 (step prog s m v) ((step prog s m v).cpu m) :=
    fun hs => staleHop2_step_self hI m v hs (by omega)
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
  · have hs := tSpin_le (kS 416)
      (s.g.set "lk_next" ((s.cpu m).l "ch") (s.g "lk_next" ((s.cpu m).l "ch") + 1))
      { pc := 416, id := (s.cpu m).id, l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "ch")) }
    simp only [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, t192, tPre,
      hp, upd_apply, st_415, st_416, hchP, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceSub, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hs ⊢
    omega

theorem rkf_50 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 50) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hch := (hI.cpu m).chB (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "b", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP]; omega, by simp [waitP]; omega, ?_, fun x => ?_, fun x => ?_, fun x _ => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, hch]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · cut_simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      hp, st_50, st_51]; omega

theorem rkf_245 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 245) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      hp, st_245, st_246]

theorem rkf_555 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 555) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hch := (hI.cpu m).chB (by omega)
  rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
  simp only [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "b", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP]; omega, by simp [waitP]; omega, ?_, fun x => ?_, fun x => ?_, fun x _ => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, hch]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · simp [holdsHop, hopNewP, hopOldP, hp]
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      hp, st_555, st_556]

theorem rkf_108 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 108) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chNz (by omega)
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      curCh, hp, upd_apply, st_108, st_109] <;> (repeat' split) <;> omega

theorem rkf_327 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 327) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chNz (by omega)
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      curCh, hp, upd_apply, st_327, st_328] <;> (repeat' split) <;> omega

theorem rkf_179 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 179) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chNz (by omega)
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      curCh, hp, upd_apply, st_179, st_180] <;> (repeat' split) <;> omega

theorem rkf_398 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 398) :
    StepF n s (s.cpu m) (step prog s m v) ((step prog s m v).cpu m) := by
  have hchP := (hI.cpu m).chNz (by omega)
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      curCh, hp, upd_apply, st_398, st_399] <;> (repeat' split) <;> omega

theorem rkf_205 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 205) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      curCh, hp, upd_apply, st_205, st_206] <;> (repeat' split) <;> omega

theorem rkf_424 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 424) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      curCh, hp, upd_apply, st_424, st_425] <;> (repeat' split) <;> omega

theorem rkf_212 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 212) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      curCh, hp, upd_apply, st_212, st_213] <;> (repeat' split) <;> omega

theorem rkf_431 (hI : Inv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 431) :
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
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, t192, tSpin, tPre,
      curCh, hp, upd_apply, st_431, st_432] <;> (repeat' split) <;> omega

/-! ## Every step (`pop_q_lt`, `step_facts`) -/

/-- The pop's scans read a level below `NPRIO`: `turnstile2.lean`'s `tNone`, through the view. -/
theorem pop_q_lt (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m : Fin n) (hp : (s.cpu m).pc = 471 ∨ (s.cpu m).pc = 497) : (s.cpu m).l "q" < NPRIO := by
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
  by_cases hN' : 598 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
    exact Or.inl ⟨rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, Iff.rfl, fun _ => Iff.rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun hb _ => by unfold busyP at hb; omega,
      fun hu => by have := hu.1; unfold waitP at this; omega,
      fun hhb _ => by unfold hopBusyP at hhb; omega⟩
  have hN : (s.cpu m).pc < 598 := by omega
  cases hx : rkPcs.contains (s.cpu m).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblR hN hx
    rw [← progL.2] at hi
    exact neutral_facts hi hN ho
  | true =>
    simp only [rkPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact rkf_41 hI m v hp
    · exact rkf_42 hI m v hp
    · exact rkf_43 hI m v hp
    · exact rkf_44 hI m v hp
    · exact rkf_45 hI m v hp
    · exact rkf_46 hI m v hp
    · exact rkf_50 hI m v hp
    · exact rkf_69 hI m v hp
    · exact rkf_70 hI m v hp
    · exact rkf_77 hI m v hp
    · exact rkf_100 hI m v hp
    · exact rkf_101 hI m v hp
    · exact rkf_107 hI m v hp
    · exact rkf_108 hI m v hp
    · exact rkf_112 hI m v hp
    · exact rkf_117 hI m v hp
    · exact rkf_118 hI m v hp
    · exact rkf_121 hI m v hp
    · exact rkf_124 hI m v hp
    · exact rkf_178 hI m v hp
    · exact rkf_179 hI m v hp
    · exact rkf_189 hn hr m v hp
    · exact rkf_190 hI m v hp
    · exact rkf_191 hI m v hp
    · exact rkf_192 hI m v hp
    · exact rkf_194 hI m v hp
    · exact rkf_195 hI m v hp
    · exact rkf_196 hI m v hp
    · exact rkf_197 hI m v hp
    · exact rkf_198 hI m v hp
    · exact rkf_199 hI m v hp
    · exact rkf_200 hI m v hp
    · exact rkf_201 hI m v hp
    · exact rkf_202 hI m v hp
    · exact rkf_203 hI m v hp
    · exact rkf_204 hI m v hp
    · exact rkf_205 hI m v hp
    · exact rkf_208 hI m v hp
    · exact rkf_212 hI m v hp
    · exact rkf_239 hI m v hp
    · exact rkf_240 hI m v hp
    · exact rkf_245 hI m v hp
    · exact rkf_289 hI m v hp
    · exact rkf_290 hI m v hp
    · exact rkf_291 hI m v hp
    · exact rkf_292 hI m v hp
    · exact rkf_293 hI m v hp
    · exact rkf_294 hI m v hp
    · exact rkf_319 hI (vinv_reach hn hr).scan m v hp
    · exact rkf_320 hI m v hp
    · exact rkf_326 hI m v hp
    · exact rkf_327 hI m v hp
    · exact rkf_331 hI m v hp
    · exact rkf_336 hI m v hp
    · exact rkf_337 hI m v hp
    · exact rkf_340 hI m v hp
    · exact rkf_343 hI m v hp
    · exact rkf_397 hI m v hp
    · exact rkf_398 hI m v hp
    · exact rkf_408 hn hr m v hp
    · exact rkf_409 hI m v hp
    · exact rkf_410 hI m v hp
    · exact rkf_411 hI m v hp
    · exact rkf_413 hI m v hp
    · exact rkf_414 hI m v hp
    · exact rkf_415 hI m v hp
    · exact rkf_416 hI m v hp
    · exact rkf_417 hI m v hp
    · exact rkf_418 hI m v hp
    · exact rkf_419 hI m v hp
    · exact rkf_420 hI m v hp
    · exact rkf_421 hI m v hp
    · exact rkf_422 hI m v hp
    · exact rkf_423 hI m v hp
    · exact rkf_424 hI m v hp
    · exact rkf_427 hI m v hp
    · exact rkf_431 hI m v hp
    · exact rkf_458 hI m v hp
    · exact rkf_459 hI (vinv_reach hn hr).scan m v hp
    · exact rkf_468 hI m v hp
    · exact rkf_471 hI m v (pop_q_lt hn hr m (by omega)) hp
    · exact rkf_497 hI m v (pop_q_lt hn hr m (by omega)) hp
    · exact rkf_506 hI m v hp
    · exact rkf_511 hI m v hp
    · exact rkf_512 hI m v hp
    · exact rkf_518 hI m v hp
    · exact rkf_555 hI m v hp

/-- info: 'Concurrency.GateLock2.step_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_facts

/-- info: 'Concurrency.GateLock2.ple_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ple_reach

end Concurrency.GateLock2
