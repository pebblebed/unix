-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_order

/-!
# concurrency/lendlock_rank.lean

A CPU's own rank in concurrency/lendlock.lean's listing, and what
each of the 351 instructions does to it and to the chain locks
(PLAN.md, "G8m"). The first half of the listing's liveness bound;
concurrency/lendlock_bound.lean has the rank with the waits and the
theorems. Proof-only: the listing is a model and nothing is printed.

A CPU is busy (`busyP`) from the block path's first instruction (22)
to its release of its lock's chain (33, or 218 in sched_block) and
from a release's clear of the owner word (236) to its release of the
chain (343). Its own rank (`own`) is what it has left to do itself,
every wait still ahead of it at its worst:

* `stat`, a table by pc: the longest way out of the tenure through
  the listing's control flow, each loop cut at one edge.
  concurrency/lendlock_sim.py computes it (`rank ranktable`) and
  refuses to run when this module states another table;
* what its loops have left, each a weight of `LVL` steps a level:
  the block's scan of its counts (52 to 60, `b - q`), the walk's and
  the release's scans of the heads below `p` (100 to 107 and 307 to
  314, `p - q`) and the pop's two scans for a head (264 to 294,
  `NPRIO - q`);
* where its walk stands (`hopG`): `LEND_HOP` for each lock above it
  and `fut`, the waits and tenures of every chain above, which is
  what a hop spends when it draws its ticket (170);
* in a spin (25 to 29, 171 to 175, 243 to 247), the steps to see its
  ticket served (`notice`) if it is, and 6 if not;
* before its ticket for its own lock's chain is drawn (22 to 24, 236
  to 242), the wait for that chain, `LEND_WAIT`.

The constants. `LEND_SCAN = LVL * NPRIO`: one scan of the levels.
`LEND_OWN`: a CPU's own steps in one tenure of its lock's chain, the
walk's hops included. `LEND_SECTION_MAX n b = LEND_OWN * (n + 1) ^
(NLOCKS - b)`: a tenure of chain `b` with its waits, on `n` CPUs: a
holder of `b` waits only for chains above `b` (the lock order), for
each behind at most `n` holders, each a tenure of that chain.
`LEND_WAIT n b = n * LEND_SECTION_MAX n b`: a wait for chain `b`.
The exponent is the walk's: a blocker holds its lock's chain across
every hop, and each hop waits for a chain whose holder may itself be
a blocker in its walk. They are counts of instructions and of waits,
of the listing's NPRIO = 4 and NLOCKS = 3; no time is in them.

What is proved here, of every state the listing reaches on at most
MAX_CPUS CPUs (`n ≤ MAX_CPUS`, the family's bound), under SC:

* `step_facts`: a step keeps the chains' two words and its CPU's
  roles (`KeptF`), or draws a ticket (`DrawF`), or enters the chain
  its ticket is served at (`EnterF`), or releases a chain
  (`ServeF`); and the CPU's own rank falls by every step it takes
  while it is busy and not waiting unserved, by the whole wait when
  it draws a ticket, and does not rise while it spins unserved.
* `ple_reach`: through the release's scan of the heads `p` is at
  most NPRIO.
* `pop_q_lt`: the pop's scans read a level below NPRIO (turnstile2.
  lean's `tNone`, through the view).

By concurrency/lendlock_step.lean's method. An instruction that
writes neither word of a chain lock, keeps its CPU's roles both ways
(`rolesFwd`, `rolesBack`) and whose every successor has a lower table
value with each term of the rank gone or as it was (`rkOK`) is taken
by the table (`nOK`, `tblR`: 302 of 351). The other 49 (`rkPcs`) have
a case each, from six templates (a script wrote them out; it is
not kept): the loops' credited edges and
their entries, the assignments the rank reads, the spins, the three
draws, the three serves and the seven releases.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-- In a tenure of a chain or on the way to one: the block path and
the release, from their first instruction to the chain's release. -/
abbrev busyP (p : Nat) : Prop :=
  (22 ≤ p ∧ p ≤ 33) ∨ (37 ≤ p ∧ p ≤ 218) ∨ (236 ≤ p ∧ p ≤ 343)
def busyB (p : Nat) : Bool := rg 22 33 p || rg 37 218 p || rg 236 343 p

/-- The table: at each busy pc, the longest way out of the tenure,
each loop cut at one edge (lendlock_sim.py, `rank_stat`). -/
def stat : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 231, 230, 229, 222, 222, 222, 222, 222, 222, 221,
  220, 1, 0, 0, 0, 219, 218, 217, 216, 215, 214, 213, 209, 213, 212, 211,
  210, 209, 208, 207, 142, 147, 146, 145, 142, 141, 145, 144, 143, 141, 140, 139,
  138, 137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 128, 127, 126, 125, 124,
  123, 122, 57, 56, 55, 54, 53, 52, 10, 9, 8, 7, 6, 5, 52, 51,
  50, 48, 50, 49, 48, 52, 51, 49, 48, 51, 50, 49, 47, 46, 45, 44,
  36, 35, 44, 43, 40, 39, 38, 37, 42, 41, 40, 39, 38, 37, 36, 35,
  34, 33, 32, 27, 32, 31, 30, 29, 28, 27, 26, 25, 24, 16, 15, 24,
  23, 20, 19, 18, 17, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12,
  11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 148, 148, 148, 148, 148,
  148, 147, 146, 7, 6, 5, 146, 145, 144, 143, 7, 6, 5, 142, 141, 140,
  124, 140, 139, 138, 137, 136, 135, 135, 134, 133, 132, 132, 131, 130, 129, 128,
  127, 126, 126, 125, 124, 123, 122, 4, 3, 2, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 203, 202, 1, 202,
  201, 200, 199, 192, 192, 192, 192, 192, 192, 191, 190, 189, 188, 184, 188, 187,
  186, 185, 184, 183, 182, 10, 9, 181, 116, 115, 102, 117, 116, 114, 113, 112,
  111, 110, 110, 109, 108, 107, 107, 106, 105, 104, 103, 13, 12, 11, 10, 102,
  101, 100, 99, 98, 85, 100, 99, 97, 96, 95, 94, 93, 92, 91, 26, 25,
  23, 25, 24, 23, 27, 26, 24, 23, 26, 25, 24, 22, 21, 20, 12, 11,
  20, 19, 16, 15, 14, 13, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9,
  8, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0
  ]

def st (p : Nat) : Nat := stat.getD p 0

/-- A scan's weight a level: more than any scan's loop is long. -/
def LVL : Nat := 16
/-- One scan of the levels, at most. -/
def LEND_SCAN : Nat := LVL * NPRIO
/-- One hop of the walk, at most: its own steps, its scan and its
spin's exit. -/
def LEND_HOP : Nat := 256
/-- A CPU's own steps in one tenure of its lock's chain, at most:
the table, four scans, a spin's exit and NLOCKS hops. -/
def LEND_OWN : Nat := 1261
/-- A tenure of chain `b` on `n` CPUs, with its waits for the chains
above `b`. -/
def LEND_SECTION_MAX (n b : Nat) : Nat := LEND_OWN * (n + 1) ^ (NLOCKS - b)
/-- A wait for chain `b`: a tenure for each CPU ahead. -/
def LEND_WAIT (n b : Nat) : Nat := n * LEND_SECTION_MAX n b
/-- The waits and tenures of the chains above `b`. -/
def fut (n b : Nat) : Nat := LEND_SECTION_MAX n b - LEND_OWN
/-- What a walk that stands at `lo` has left: its hops and their
waits. -/
def hopG (n lo : Nat) : Nat := LEND_HOP * (NLOCKS - lo) + fut n lo

/-! ### The terms, each by a code of the pc -/

def kA (p : Nat) : Nat := if p = 52 ∨ p = 60 then 1 else if 53 ≤ p ∧ p ≤ 59 then 2 else 0
def kB (p : Nat) : Nat :=
  if 82 ≤ p ∧ p ≤ 99 then 3 else if p = 100 ∨ p = 107 then 1
  else if 101 ≤ p ∧ p ≤ 106 then 2 else 0
def kC (p : Nat) : Nat := if 264 ≤ p ∧ p ≤ 294 then 1 else 0
def kD (p : Nat) : Nat :=
  if 302 ≤ p ∧ p ≤ 306 then 3 else if p = 307 ∨ p = 314 then 1
  else if (308 ≤ p ∧ p ≤ 310) ∨ p = 312 ∨ p = 313 then 2 else 0
def kH (p : Nat) : Nat :=
  if 22 ≤ p ∧ p ≤ 81 then 1 else if (82 ≤ p ∧ p ≤ 170) ∨ p = 214 then 2
  else if 171 ≤ p ∧ p ≤ 213 then 3 else 0
def kS (p : Nat) : Nat :=
  if 25 ≤ p ∧ p ≤ 29 then p - 24 else if 243 ≤ p ∧ p ≤ 247 then p - 242
  else if 171 ≤ p ∧ p ≤ 175 then p - 165 else 0
def kP (p : Nat) : Nat := if (22 ≤ p ∧ p ≤ 24) ∨ (236 ≤ p ∧ p ≤ 242) then 1 else 0

/-- A scan from `lo` up to `hi`: at its test (1), inside an
iteration (2), before it begins (3). -/
def tScan (k hi lo : Nat) : Nat :=
  if k = 1 then LVL * (hi - lo) else if k = 2 then LVL * (hi - (lo + 1))
  else if k = 3 then LVL * hi else 0
def tBest (k q : Nat) : Nat := if k = 1 then LVL * (NPRIO - q) else 0
def tHop (n k : Nat) (c : Cpu) : Nat :=
  if k = 1 then hopG n (c.l "l") else if k = 2 then hopG n (c.l "x")
  else if k = 3 then hopG n (c.l "l2") else 0
def spinCh (k : Nat) (c : Cpu) : Nat := if 6 ≤ k then c.l "ch" else c.l "b"
/-- Steps for a spinner whose ticket is being served to leave the
spin. -/
def notice (k : Nat) (c : Cpu) : Nat :=
  if k = 1 ∨ k = 6 then 2
  else if k = 2 ∨ k = 7 then (if c.l "sv" = c.l "tk" then 1 else 5)
  else if k = 3 ∨ k = 8 then 4
  else if k = 4 ∨ k = 9 then 3
  else (if c.l "sv" = c.l "tk" then 2 else 6)
def tSpin (k : Nat) (g : Store) (c : Cpu) : Nat :=
  if k = 0 then 0 else if g "lk_owner" (spinCh k c) = c.l "tk" then notice k c else 6
def tPre (n k : Nat) (c : Cpu) : Nat := if k = 1 then LEND_WAIT n (c.l "l") else 0

/-- What the loops, the walk and the waits have left. -/
def dyn (n : Nat) (g : Store) (c : Cpu) : Nat :=
  tScan (kA c.pc) (c.l "b") (c.l "q") + tScan (kB c.pc) (c.l "p") (c.l "q") +
  tBest (kC c.pc) (c.l "q") + tScan (kD c.pc) (c.l "p") (c.l "q") +
  tHop n (kH c.pc) c + tSpin (kS c.pc) g c + tPre n (kP c.pc) c

/-- **A CPU's own rank.** -/
def own (n : Nat) (g : Store) (c : Cpu) : Nat := if busyP c.pc then st c.pc + dyn n g c else 0

/-- One term's code at `q` is 0, or the code at `p` with none of the
locals the term reads assigned. -/
def compOK (k : Nat → Nat) (vars : List String) (p q : Nat) (d : Option String) : Bool :=
  k q == 0 || (k q == k p && notIn d vars)

/-- The step from `p` to `q`, assigning `d`, lowers the own rank:
the table falls and each term is gone or as it was. -/
def rkOK (p q : Nat) (d : Option String) : Bool :=
  !busyB p || !busyB q || (decide (st q < st p) &&
    compOK kA ["b", "q"] p q d && compOK kB ["p", "q"] p q d && compOK kC ["q"] p q d &&
    compOK kD ["p", "q"] p q d && compOK kH ["l", "x", "l2"] p q d &&
    compOK kS ["ch", "b", "sv", "tk"] p q d && compOK kP ["l"] p q d)

/-- The step gains its CPU no chain and no ticket (`rolesOK`, less
the fresh read), and loses it none. -/
def rolesFwd (p q : Nat) (x : Option String) : Bool :=
  HoldsF.imp p q x &&
  (!decide (waitP q) ||
    (decide (waitP p) && (decide (hopP p) == decide (hopP q)) && notIn x ["tk", "ch", "b"]))
def rolesBack (p q : Nat) (x : Option String) : Bool :=
  HoldsF.imp q p x &&
  (!decide (waitP p) ||
    (decide (waitP q) && (decide (hopP p) == decide (hopP q)) && notIn x ["tk", "ch", "b"]))

/-- The instruction at `p` writes neither word of a chain lock, is
no step of a spin, and each step it can make keeps its CPU's roles
and lowers its own rank. -/
def nOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "lk_owner" && ins.keepsW "lk_next" && !decide (waitP p) &&
  (ins.nextPcs p).all fun q =>
    rolesFwd p q ins.def? && rolesBack p q ins.def? && rkOK p q ins.def?


/-- The pcs with a case each. -/
def rkPcs : List Nat :=
  [24, 25, 26, 27, 28, 29, 33, 51, 52, 59, 81, 82, 88, 90, 94, 99, 100, 103, 106, 159, 160, 162,
   170, 171, 172, 173, 174, 175, 179, 182, 186, 213, 214, 218, 242, 243, 244, 245, 246, 247, 263,
   266, 292, 301, 306, 307, 310, 313, 343]

set_option maxRecDepth 100000 in
/-- **The table.** -/
theorem tblR : allPcs progL.1 351 (fun p => rkPcs.contains p) nOK = true := by
  decide +kernel

theorem st_pos : ∀ p, p < 351 → busyB p = true → 1 ≤ st p := by decide +kernel

theorem st_le : ∀ p, p < 351 → st p ≤ 231 := by decide +kernel

theorem busyB_iff {p : Nat} : busyB p = true ↔ busyP p := by
  simp [busyB, rg, busyP, or_assoc]

theorem own_busy {g : Store} {c : Cpu} (h : busyP c.pc) : own n g c = st c.pc + dyn n g c := by
  unfold own; exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem own_idle {g : Store} {c : Cpu} (h : ¬ busyP c.pc) : own n g c = 0 := by
  unfold own; exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem tScan_zero (hi lo : Nat) : tScan 0 hi lo = 0 := by simp [tScan]

theorem rank_neutral {g g' : Store} {c c' : Cpu} {d : Option String}
    (hb : busyP c.pc) (hb' : busyP c'.pc) (h : rkOK c.pc c'.pc d = true)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (hg : g' "lk_owner" = g "lk_owner") :
    own n g' c' < own n g c := by
  have e1 : busyB c.pc = true := busyB_iff.2 hb
  have e2 : busyB c'.pc = true := busyB_iff.2 hb'
  simp only [rkOK, e1, e2, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hA⟩, hB⟩, hC⟩, hD⟩, hH⟩, hS⟩, hP⟩ := h
  have key : ∀ (k : Nat → Nat) (vars : List String), compOK k vars c.pc c'.pc d = true →
      k c'.pc = 0 ∨ (k c'.pc = k c.pc ∧ ∀ y ∈ vars, c'.l y = c.l y) := by
    intro k vars hk
    simp only [compOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hk
    rcases hk with hk | ⟨hk, hv⟩
    · exact Or.inl hk
    · exact Or.inr ⟨hk, notIn_frame hv hl⟩
  have dA : tScan (kA c'.pc) (c'.l "b") (c'.l "q") ≤ tScan (kA c.pc) (c.l "b") (c.l "q") := by
    rcases key _ _ hA with e | ⟨e, f⟩
    · rw [e, tScan_zero]; exact Nat.zero_le _
    · rw [e, f "b" (by simp), f "q" (by simp)]; exact Nat.le_refl _
  have dB : tScan (kB c'.pc) (c'.l "p") (c'.l "q") ≤ tScan (kB c.pc) (c.l "p") (c.l "q") := by
    rcases key _ _ hB with e | ⟨e, f⟩
    · rw [e, tScan_zero]; exact Nat.zero_le _
    · rw [e, f "p" (by simp), f "q" (by simp)]; exact Nat.le_refl _
  have dC : tBest (kC c'.pc) (c'.l "q") ≤ tBest (kC c.pc) (c.l "q") := by
    rcases key _ _ hC with e | ⟨e, f⟩
    · rw [e]; simp [tBest]
    · rw [e, f "q" (by simp)]; exact Nat.le_refl _
  have dD : tScan (kD c'.pc) (c'.l "p") (c'.l "q") ≤ tScan (kD c.pc) (c.l "p") (c.l "q") := by
    rcases key _ _ hD with e | ⟨e, f⟩
    · rw [e, tScan_zero]; exact Nat.zero_le _
    · rw [e, f "p" (by simp), f "q" (by simp)]; exact Nat.le_refl _
  have dH : tHop n (kH c'.pc) c' ≤ tHop n (kH c.pc) c := by
    rcases key _ _ hH with e | ⟨e, f⟩
    · rw [e]; simp [tHop]
    · rw [e]; unfold tHop; rw [f "l" (by simp), f "x" (by simp), f "l2" (by simp)]
      exact Nat.le_refl _
  have dS : tSpin (kS c'.pc) g' c' ≤ tSpin (kS c.pc) g c := by
    rcases key _ _ hS with e | ⟨e, f⟩
    · rw [e]; simp [tSpin]
    · rw [e]; unfold tSpin spinCh notice
      rw [hg, f "ch" (by simp), f "b" (by simp), f "sv" (by simp), f "tk" (by simp)]
      exact Nat.le_refl _
  have dP : tPre n (kP c'.pc) c' ≤ tPre n (kP c.pc) c := by
    rcases key _ _ hP with e | ⟨e, f⟩
    · rw [e]; simp [tPre]
    · rw [e]; unfold tPre; rw [f "l" (by simp)]; exact Nat.le_refl _
  rw [own_busy hb, own_busy hb']
  unfold dyn
  omega

/-! ## What a step does to the chains and to its CPU's rank -/

/-- Waiting for a chain with a ticket that is not being served. -/
def unserved (g : Store) (c : Cpu) : Prop := waitP c.pc ∧ g "lk_owner" (wch c) ≠ c.l "tk"

/-- A step that keeps the chains: their words, and what its CPU
holds and waits for. -/
structure KeptF (n : Nat) (g : Store) (c : Cpu) (g' : Store) (c' : Cpu) : Prop where
  lo : g' "lk_owner" = g "lk_owner"
  ln : g' "lk_next" = g "lk_next"
  holds : ∀ b, Holds c' b ↔ Holds c b
  wt : waitP c'.pc ↔ waitP c.pc
  tk : waitP c.pc → wch c' = wch c ∧ c'.l "tk" = c.l "tk"
  rk : busyP c.pc → ¬ unserved g c → own n g' c' < own n g c
  rkU : unserved g c → own n g' c' ≤ own n g c

/-- A ticket drawn for chain `b`: the last of its queue. -/
structure DrawF (n : Nat) (g : Store) (c : Cpu) (g' : Store) (c' : Cpu) (b : Nat) : Prop where
  lo : g' "lk_owner" = g "lk_owner"
  ln : ∀ x, g' "lk_next" x = if x = b then g "lk_next" b + 1 else g "lk_next" x
  holds : ∀ x, Holds c' x ↔ Holds c x
  w0 : ¬ waitP c.pc
  w1 : waitP c'.pc
  ch : wch c' = b
  tk : c'.l "tk" = g "lk_next" b
  busy : busyP c.pc
  rk : own n g' c' + LEND_WAIT n b < own n g c

/-- The chain entered: the ticket was being served. -/
structure EnterF (n : Nat) (g : Store) (c : Cpu) (g' : Store) (c' : Cpu) : Prop where
  lo : g' "lk_owner" = g "lk_owner"
  ln : g' "lk_next" = g "lk_next"
  w0 : waitP c.pc
  w1 : ¬ waitP c'.pc
  sv : g "lk_owner" (wch c) = c.l "tk"
  holds : ∀ x, Holds c' x ↔ (Holds c x ∨ x = wch c)
  rk : own n g' c' < own n g c

/-- Chain `b` released: its owner word one up. -/
structure ServeF (n : Nat) (g : Store) (c : Cpu) (g' : Store) (c' : Cpu) (b : Nat) : Prop where
  lo : ∀ x, g' "lk_owner" x = if x = b then g "lk_owner" b + 1 else g "lk_owner" x
  ln : g' "lk_next" = g "lk_next"
  w0 : ¬ waitP c.pc
  w1 : ¬ waitP c'.pc
  h0 : Holds c b
  holds : ∀ x, Holds c' x ↔ (Holds c x ∧ x ≠ b)
  rk : own n g' c' < own n g c

/-- What a step is to the chains and to its CPU's own rank. -/
def StepF (n : Nat) (g : Store) (c : Cpu) (g' : Store) (c' : Cpu) : Prop :=
  KeptF n g c g' c' ∨ (∃ b, DrawF n g c g' c' b) ∨ EnterF n g c g' c' ∨
    ∃ b, ServeF n g c g' c' b

theorem roles_sound {c c' : Cpu} {x : Option String}
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (h1 : rolesFwd c.pc c'.pc x = true) (h2 : rolesBack c.pc c'.pc x = true) :
    (∀ b, Holds c' b ↔ Holds c b) ∧ (waitP c'.pc ↔ waitP c.pc) ∧
    (waitP c.pc → wch c' = wch c ∧ c'.l "tk" = c.l "tk") := by
  unfold rolesFwd at h1
  unfold rolesBack at h2
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, beq_iff_eq, decide_eq_decide] at h1 h2
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  refine ⟨fun b => ?_, ⟨fun hw => ?_, fun hw => ?_⟩, fun hw => ?_⟩
  · rw [← Holds_fm, ← Holds_fm]
    exact Fm.same_sound hl hid a1 b1
  · rcases a2 with a2 | ⟨⟨a, -⟩, -⟩
    · exact absurd hw a2
    · exact a
  · rcases b2 with b2 | ⟨⟨a, -⟩, -⟩
    · exact absurd hw b2
    · exact a
  · rcases b2 with b2 | ⟨⟨-, e⟩, f⟩
    · exact absurd hw b2
    · have F := notIn_frame f hl
      exact ⟨wch_eq e (F "ch" (by simp)) (F "b" (by simp)), F "tk" (by simp)⟩

/-- An instruction of the table: the chains as they were, and its
CPU's rank lower. -/
theorem neutral_facts {m : Fin n} {v : Nat} {ins : Instr}
    (hi : prog[(s.cpu m).pc]? = some ins) (hN : (s.cpu m).pc < 351)
    (hx : nOK (s.cpu m).pc ins = true) :
    StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m) := by
  simp only [nOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hx
  obtain ⟨⟨⟨⟨hpl, k1⟩, k2⟩, hnw⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  simp only [upd_same]
  obtain ⟨⟨c1, c2⟩, c3⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu m) v ins)
  have hl := exec_frame s.g (s.cpu m) v ins
  have hid := Wait.exec_id s.g (s.cpu m) v ins
  obtain ⟨r1, r2, r3⟩ := roles_sound hl hid c1 c2
  refine Or.inl ⟨exec_keepsW k1 _ _ _, exec_keepsW k2 _ _ _, r1, r2, r3, fun hb _ => ?_,
    fun hu => absurd hu.1 hnw⟩
  by_cases hb' : busyP (execInstr s.g (s.cpu m) v ins).2.pc
  · refine rank_neutral hb hb' ?_ hl (exec_keepsW k1 _ _ _)
    exact c3
  · rw [own_idle hb', own_busy hb]
    have := st_pos _ hN (busyB_iff.2 hb)
    omega

/-! ## The constants -/

theorem ten_ge (n b : Nat) : LEND_OWN ≤ LEND_SECTION_MAX n b :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

/-- A tenure of a chain and the waits of `n` CPUs for it are within
a tenure of any chain below it. -/
theorem ten_step (n : Nat) {x b : Nat} (h : x < b) (hb : b ≤ NLOCKS) :
    (n + 1) * LEND_SECTION_MAX n b ≤ LEND_SECTION_MAX n x := by
  unfold LEND_SECTION_MAX
  calc (n + 1) * (LEND_OWN * (n + 1) ^ (NLOCKS - b))
      = LEND_OWN * (n + 1) ^ (NLOCKS - b + 1) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ LEND_OWN * (n + 1) ^ (NLOCKS - x) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem hopG_step (n : Nat) {x b : Nat} (h : x < b) (hb : b ≤ NLOCKS) :
    hopG n b + LEND_HOP + LEND_WAIT n b ≤ hopG n x := by
  have h1 := ten_step n h hb
  have h2 := ten_ge n b
  have h3 : LEND_HOP * (NLOCKS - b) + LEND_HOP ≤ LEND_HOP * (NLOCKS - x) := by
    have : NLOCKS - x = (NLOCKS - b) + 1 + (NLOCKS - x - (NLOCKS - b) - 1) := by omega
    rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  unfold hopG fut LEND_WAIT
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem notice_le (k : Nat) (c : Cpu) : notice k c ≤ 6 := by
  unfold notice; (repeat' split) <;> omega

theorem tSpin_le (k : Nat) (g : Store) (c : Cpu) : tSpin k g c ≤ 6 := by
  unfold tSpin
  have := notice_le k c
  (repeat' split) <;> omega

/-! ## The release's scan asks a level at most NPRIO -/

abbrev pleP (p : Nat) : Prop := (302 ≤ p ∧ p ≤ 310) ∨ (312 ≤ p ∧ p ≤ 314)
def pleB (p : Nat) : Bool := rg 302 310 p || rg 312 314 p

theorem pleB_iff {p : Nat} : pleB p = true ↔ pleP p := by
  simp [pleB, rg, pleP]

/-- From the release's `p = NPRIO` (301) through its scan of the
heads, to the scan's own assignment of `p` (310): `p` is at most
NPRIO. -/
def PLe (s : Sys n) : Prop := ∀ k, pleP (s.cpu k).pc → (s.cpu k).l "p" ≤ NPRIO

def plOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.nextPcs p).all fun q => stayOK pleB ["p"] p q ins.def?

set_option maxRecDepth 100000 in
theorem tblPl : allPcs progL.1 351 (fun p => p == 301) plOK = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ple_step (hP : PLe s) (m : Fin n) (v : Nat) : PLe (step prog s m v) := by
  by_cases hN' : 351 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hP
  have hN : (s.cpu m).pc < 351 := by omega
  by_cases hp : (s.cpu m).pc = 301
  · step_simp hp prog_eq
    intro k hk
    by_cases e : k = m
    · subst e; simp [upd_apply, NPRIO, Concurrency.Lend.NPRIO]
    · simp only [upd_ne _ _ _ _ e] at hk ⊢; exact hP k hk
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblPl hN (by simpa using hp)
    rw [← progL.2] at hi
    simp only [plOK, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨hpl, hq⟩ := ho
    rw [step_plain hi hpl]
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

/-! ## The table's values at the pcs the cases name -/

theorem st_24 : st 24 = 229 := by decide
theorem st_25 : st 25 = 222 := by decide
theorem st_26 : st 26 = 222 := by decide
theorem st_27 : st 27 = 222 := by decide
theorem st_28 : st 28 = 222 := by decide
theorem st_29 : st 29 = 222 := by decide
theorem st_30 : st 30 = 222 := by decide
theorem st_33 : st 33 = 1 := by decide
theorem st_34 : st 34 = 0 := by decide
theorem st_51 : st 51 = 207 := by decide
theorem st_52 : st 52 = 142 := by decide
theorem st_53 : st 53 = 147 := by decide
theorem st_59 : st 59 = 144 := by decide
theorem st_60 : st 60 = 143 := by decide
theorem st_61 : st 61 = 141 := by decide
theorem st_81 : st 81 = 122 := by decide
theorem st_82 : st 82 = 57 := by decide
theorem st_83 : st 83 = 56 := by decide
theorem st_88 : st 88 = 10 := by decide
theorem st_89 : st 89 = 9 := by decide
theorem st_90 : st 90 = 8 := by decide
theorem st_91 : st 91 = 7 := by decide
theorem st_93 : st 93 = 5 := by decide
theorem st_99 : st 99 = 49 := by decide
theorem st_100 : st 100 = 48 := by decide
theorem st_101 : st 101 = 52 := by decide
theorem st_103 : st 103 = 49 := by decide
theorem st_104 : st 104 = 48 := by decide
theorem st_106 : st 106 = 50 := by decide
theorem st_107 : st 107 = 49 := by decide
theorem st_108 : st 108 = 47 := by decide
theorem st_159 : st 159 = 12 := by decide
theorem st_160 : st 160 = 11 := by decide
theorem st_161 : st 161 = 10 := by decide
theorem st_162 : st 162 = 9 := by decide
theorem st_163 : st 163 = 8 := by decide
theorem st_165 : st 165 = 6 := by decide
theorem st_170 : st 170 = 1 := by decide
theorem st_171 : st 171 = 148 := by decide
theorem st_172 : st 172 = 148 := by decide
theorem st_173 : st 173 = 148 := by decide
theorem st_174 : st 174 = 148 := by decide
theorem st_175 : st 175 = 148 := by decide
theorem st_176 : st 176 = 148 := by decide
theorem st_179 : st 179 = 7 := by decide
theorem st_180 : st 180 = 6 := by decide
theorem st_186 : st 186 = 7 := by decide
theorem st_187 : st 187 = 6 := by decide
theorem st_213 : st 213 = 123 := by decide
theorem st_214 : st 214 = 122 := by decide
theorem st_218 : st 218 = 1 := by decide
theorem st_219 : st 219 = 0 := by decide
theorem st_242 : st 242 = 199 := by decide
theorem st_243 : st 243 = 192 := by decide
theorem st_244 : st 244 = 192 := by decide
theorem st_245 : st 245 = 192 := by decide
theorem st_246 : st 246 = 192 := by decide
theorem st_247 : st 247 = 192 := by decide
theorem st_248 : st 248 = 192 := by decide
theorem st_263 : st 263 = 181 := by decide
theorem st_264 : st 264 = 116 := by decide
theorem st_266 : st 266 = 102 := by decide
theorem st_267 : st 267 = 117 := by decide
theorem st_292 : st 292 = 85 := by decide
theorem st_293 : st 293 = 100 := by decide
theorem st_301 : st 301 = 91 := by decide
theorem st_302 : st 302 = 26 := by decide
theorem st_306 : st 306 = 24 := by decide
theorem st_307 : st 307 = 23 := by decide
theorem st_308 : st 308 = 27 := by decide
theorem st_310 : st 310 = 24 := by decide
theorem st_311 : st 311 = 23 := by decide
theorem st_313 : st 313 = 25 := by decide
theorem st_314 : st 314 = 24 := by decide
theorem st_315 : st 315 = 22 := by decide
theorem st_343 : st 343 = 1 := by decide
theorem st_344 : st 344 = 0 := by decide

/-! ## The cases by name -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem rkf_51 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 51) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  have hb := (h.cpu m).bB (by omega)
  have hNP : NPRIO = 4 := rfl
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_51, st_52] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_59 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 59) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_59, st_60] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_81 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 81) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  have hpB := (h.cpu m).pB (by omega)
  have hNP : NPRIO = 4 := rfl
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_81, st_82] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_99 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 99) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_99, st_100] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_103 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 103) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_103, st_104] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_106 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 106) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_106, st_107] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_159 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 159) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_159, st_160] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_213 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 213) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hne := (h.cpu m).hopNe (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hne]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_213, st_214] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_214 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 214) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hpB := (h.cpu m).pB (by omega)
  have hNP : NPRIO = 4 := rfl
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_214, st_82] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_263 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 263) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hNP : NPRIO = 4 := rfl
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_263, st_264] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_266 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat) (hq : (s.cpu m).l "q" < NPRIO)
    (hp : (s.cpu m).pc = 266) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hNP : NPRIO = 4 := rfl
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_266, st_267] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_292 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat) (hq : (s.cpu m).l "q" < NPRIO)
    (hp : (s.cpu m).pc = 292) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hNP : NPRIO = 4 := rfl
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_292, st_293] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_301 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 301) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hNP : NPRIO = 4 := rfl
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_301, st_302] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_306 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 306) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_306, st_307] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_310 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 310) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_310, st_311] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_313 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 313) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_313, st_314] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_52 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 52) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  step_simp hp prog_eq
  simp only [upd_same]
  split <;> rename_i hc
  · replace hc := of_decide_eq_true hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_52, st_53] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
  · replace hc : ¬ _ := fun a => hc (decide_eq_true a)
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_52, st_61] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_88 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 88) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  step_simp hp prog_eq
  simp only [upd_same]
  split <;> rename_i hc
  · try simp at hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_88, st_89] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
  · try simp at hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_88, st_93] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_100 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 100) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  split <;> rename_i hc
  · replace hc := of_decide_eq_true hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_100, st_101] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
  · replace hc : ¬ _ := fun a => hc (decide_eq_true a)
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_100, st_108] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_160 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 160) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  split <;> rename_i hc
  · try simp at hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_160, st_161] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
  · try simp at hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hc]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_160, st_165] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_307 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 307) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  split <;> rename_i hc
  · replace hc := of_decide_eq_true hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_307, st_308] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])
  · replace hc : ¬ _ := fun a => hc (decide_eq_true a)
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [waitP, hp] at hw
    · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_307, st_315] <;> (repeat' split) <;> omega
    · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_82 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 82) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun hw => ?_, fun _ _ => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [waitP, hp] at hw
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_82, st_83] <;> (repeat' split) <;> omega
  · exact absurd hu.1 (by simp [waitP, hp])

theorem rkf_94 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 94) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        :=
  ((h.cpu m).dead (by omega)).elim

theorem rkf_182 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 182) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) :=
  ((h.cpu m).dead (by omega)).elim

theorem rkf_25 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 25) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_25, st_26, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_25, st_26, hu]

theorem rkf_27 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 27) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_27, st_28, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_27, st_28, hu]

theorem rkf_28 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 28) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_28, st_29, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_28, st_29, hu]

theorem rkf_29 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 29) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_29, st_26, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_29, st_26, hu]

theorem rkf_171 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 171) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_171, st_172, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_171, st_172, hu]

theorem rkf_173 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 173) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_173, st_174, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_173, st_174, hu]

theorem rkf_174 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 174) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_174, st_175, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_174, st_175, hu]

theorem rkf_175 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 175) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_175, st_172, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_175, st_172, hu]

theorem rkf_243 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 243) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_243, st_244, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_243, st_244, hu]

theorem rkf_245 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 245) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_245, st_246, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_245, st_246, hu]

theorem rkf_246 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 246) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_246, st_247, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_246, st_247, hu]

theorem rkf_247 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 247) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · simp [waitP, hp]
  · simp [wch, hopP, upd_apply, hp]
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_247, st_244, hu] <;> (repeat' split) <;> omega
  · simp [unserved, waitP, wch, hopP, hp] at hu
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
        notice, LVL, hp, upd_apply, st_247, st_244, hu]

theorem rkf_26 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 26) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  have h1 := (h.chains.sv m (by simp [freshP, hp]))
  have h2 := (h.chains.tk m (by simp [waitP, hp])).1
  have hch := (h.cpu m).chB (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  split <;> rename_i hc
  · simp at hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [wch, hopP, hp]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
          notice, LVL, hp, upd_apply, st_26, st_27, hu, hc]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
          notice, LVL, hp, upd_apply, st_26, st_27, hu]
  · simp at hc
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP, hp], by simp [waitP], hsv,
      fun x => ?_, ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP, hch]
    · simp [wch, hopP, hp] at hsv
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
          notice, LVL, hp, upd_apply, st_26, st_30, hsv, hc]

theorem rkf_172 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 172) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have h1 := (h.chains.sv m (by simp [freshP, hp]))
  have h2 := (h.chains.tk m (by simp [waitP, hp])).1
  have hch := (h.cpu m).chHop (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  split <;> rename_i hc
  · simp at hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [wch, hopP, hp]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
          notice, LVL, hp, upd_apply, st_172, st_173, hu, hc]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
          notice, LVL, hp, upd_apply, st_172, st_173, hu]
  · simp at hc
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP, hp], by simp [waitP], hsv,
      fun x => ?_, ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP, hch]
    · simp [wch, hopP, hp] at hsv
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
          notice, LVL, hp, upd_apply, st_172, st_176, hsv, hc]

theorem rkf_244 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 244) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have h1 := (h.chains.sv m (by simp [freshP, hp]))
  have h2 := (h.chains.tk m (by simp [waitP, hp])).1
  have hch := (h.cpu m).chB (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  split <;> rename_i hc
  · simp at hc
    refine Or.inl ⟨rfl, rfl, fun b => ?_, ?_, fun _ => ?_, fun _ hu => ?_, fun hu => ?_⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
    · simp [waitP, hp]
    · simp [wch, hopP, hp]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
          notice, LVL, hp, upd_apply, st_244, st_245, hu, hc]
    · simp [unserved, waitP, wch, hopP, hp] at hu
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
          notice, LVL, hp, upd_apply, st_244, st_245, hu]
  · simp at hc
    have hsv : s.g "lk_owner" (wch (s.cpu m)) = (s.cpu m).l "tk" := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [waitP, hp], by simp [waitP], hsv,
      fun x => ?_, ?_⟩))
    · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, wch, hopP, hch]
    · simp [wch, hopP, hp] at hsv
      simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
          notice, LVL, hp, upd_apply, st_244, st_248, hsv, hc]

theorem rkf_24 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 24) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  have hch := (h.cpu m).chB (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inl ⟨(s.cpu m).l "b", by funext x; simp [Store.set_def], fun x => ?_,
      fun x => ?_,
    by simp [waitP, hp], by simp [waitP], by simp [wch, hopP, upd_apply], by simp [upd_apply],
    by simp [busyP, hp], ?_⟩)
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · have hs := tSpin_le (kS 25) (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l
      "b") + 1))
      { pc := 25, id := (s.cpu m).id, l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "b")) }
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, tPre, LVL, hp, upd_apply,
        st_24, st_25, hch] at hs ⊢
    omega

theorem rkf_242 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 242) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hch := (h.cpu m).chB (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inl ⟨(s.cpu m).l "b", by funext x; simp [Store.set_def], fun x => ?_,
      fun x => ?_,
    by simp [waitP, hp], by simp [waitP], by simp [wch, hopP, upd_apply], by simp [upd_apply],
    by simp [busyP, hp], ?_⟩)
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · have hs := tSpin_le (kS 243) (s.g.set "lk_next" ((s.cpu m).l "b") (s.g "lk_next" ((s.cpu m).l
      "b") + 1))
      { pc := 243, id := (s.cpu m).id, l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "b")) }
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, tPre, LVL, hp, upd_apply,
        st_242, st_243, hch] at hs ⊢
    omega

theorem rkf_170 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 170) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hch := (h.cpu m).chHop (by omega)
  have hl2B := (h.cpu m).l2B (by omega)
  have hl2P := (h.cpu m).l2Pos (by omega)
  have hab := (hO m).l2Above (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inl ⟨(s.cpu m).l "ch", by funext x; simp [Store.set_def], fun x => ?_,
      fun x => ?_,
    by simp [waitP, hp], by simp [waitP], by simp [wch, hopP, upd_apply], by simp [upd_apply],
    by simp [busyP, hp], ?_⟩)
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply]
  · have hs := tSpin_le (kS 171) (s.g.set "lk_next" ((s.cpu m).l "ch") (s.g "lk_next" ((s.cpu m).l
      "ch") + 1))
      { pc := 171, id := (s.cpu m).id,
          l := upd (s.cpu m).l "tk" (s.g "lk_next" ((s.cpu m).l "ch")) }
    have hG := hopG_step n (x := (s.cpu m).l "x") (b := (s.cpu m).l "l2") (by omega) hl2B
    simp [own, busyP, dyn, kA, kB, kC, kD, kH, kP, tScan, tBest, tHop, tPre, LVL, hp, upd_apply,
        st_170, st_171, hch, LEND_HOP] at hs hG ⊢
    omega

theorem rkf_33 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 33) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  have hch := (h.cpu m).chB (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "b", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP, hp], by simp [waitP], ?_, fun x => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]; omega
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch]
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_33, st_34] <;> (repeat' split) <;> omega

theorem rkf_343 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 343) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hch := (h.cpu m).chB (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "b", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP, hp], by simp [waitP], ?_, fun x => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "b" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]; omega
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch]
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_343, st_344] <;> (repeat' split) <;> omega

theorem rkf_218 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 218) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hch := (h.cpu m).chOwn (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP, hp], by simp [waitP], ?_, fun x => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]; omega
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch]
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_218, st_219] <;> (repeat' split) <;> omega

theorem rkf_90 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 90) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m)
        := by
  have hch := (h.cpu m).chDrop (by omega)
  have hne := (h.cpu m).xNe (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP, hp], by simp [waitP], ?_, fun x => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]; omega
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch,
      hne]; constructor <;> intro hh <;> omega
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_90, st_91] <;> (repeat' split) <;> omega

theorem rkf_162 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 162) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hch := (h.cpu m).chDrop (by omega)
  have hne := (h.cpu m).xNe (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP, hp], by simp [waitP], ?_, fun x => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]; omega
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply, hch,
      hne]; constructor <;> intro hh <;> omega
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_162, st_163] <;> (repeat' split) <;> omega

theorem rkf_179 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 179) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hch := (h.cpu m).chHop (by omega)
  have hne := (h.cpu m).hopNe (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP, hp], by simp [waitP], ?_, fun x => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]; omega
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply,
      hch]; constructor <;> intro hh <;> omega
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_179, st_180] <;> (repeat' split) <;> omega

theorem rkf_186 (h : Inv s) (hO : OInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 186) : StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu
        m) := by
  have hch := (h.cpu m).chHop (by omega)
  have hne := (h.cpu m).hopNe (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  refine Or.inr (Or.inr (Or.inr ⟨(s.cpu m).l "ch", fun x => ?_, by funext x; simp [Store.set_def],
    by simp [waitP, hp], by simp [waitP], ?_, fun x => ?_, ?_⟩))
  · by_cases e : x = (s.cpu m).l "ch" <;> simp [Store.set_def, e]
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp]; omega
  · simp [Holds, outerP, relP, hopNewP, hopOldP, hp, upd_apply,
      hch]; constructor <;> intro hh <;> omega
  · simp [own, busyP, dyn, kA, kB, kC, kD, kH, kS, kP, tScan, tBest, tHop, tSpin, tPre, spinCh,
      notice, LVL, hp, upd_apply, st_186, st_187] <;> (repeat' split) <;> omega

/-! ## Every step -/

/-- The pop's scans read a level below NPRIO: turnstile2.lean's
`tNone`, through the view. -/
theorem pop_q_lt (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m : Fin n) (hp : (s.cpu m).pc = 266 ∨ (s.cpu m).pc = 292) : (s.cpu m).l "q" < NPRIO := by
  obtain ⟨hI, hK, s2, hr2, hR⟩ := vinv_reach hn hr
  have hT := Concurrency.Turnstile2.inv_reach (agents_le hn) hr2
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu m
  have hp2 : (s2.cpu (aI m)).pc = 57 ∨ (s2.cpu (aI m)).pc = 83 := by
    rw [hC.apc]; rcases hp with hp | hp <;> rw [hp] <;> decide
  have hq := ((hC2 (aI m)).tNone hp2).2.2
  have e : (s2.cpu (aI m)).l "q" = (s.cpu m).l "q" := by
    simpa [ρa] using hC.la "q" (by rcases hp with hp | hp <;> rw [hp] <;> decide)
  rw [e] at hq
  exact hq

/-- **What a step does**, of every reachable state: it keeps the
chains' words and its CPU's roles, or draws a ticket, or enters the
chain its ticket is served at, or releases a chain; and its CPU's
own rank falls unless the CPU waits unserved. -/
theorem step_facts (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m : Fin n) (v : Nat) :
    StepF n s.g (s.cpu m) (step prog s m v).g ((step prog s m v).cpu m) := by
  have hI := inv_reach hr
  have hO := ord_reach hn hr
  by_cases hN' : 351 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
    exact Or.inl ⟨rfl, rfl, fun _ => Iff.rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩,
      fun hb _ => by unfold busyP at hb; omega,
          fun hu => by have := hu.1; unfold waitP at this; omega⟩
  have hN : (s.cpu m).pc < 351 := by omega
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
        hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact rkf_24 hI hO m v hp
    · exact rkf_25 hI hO m v hp
    · exact rkf_26 hI hO m v hp
    · exact rkf_27 hI hO m v hp
    · exact rkf_28 hI hO m v hp
    · exact rkf_29 hI hO m v hp
    · exact rkf_33 hI hO m v hp
    · exact rkf_51 hI hO m v hp
    · exact rkf_52 hI hO m v hp
    · exact rkf_59 hI hO m v hp
    · exact rkf_81 hI hO m v hp
    · exact rkf_82 hI hO m v hp
    · exact rkf_88 hI hO m v hp
    · exact rkf_90 hI hO m v hp
    · exact rkf_94 hI hO m v hp
    · exact rkf_99 hI hO m v hp
    · exact rkf_100 hI hO m v hp
    · exact rkf_103 hI hO m v hp
    · exact rkf_106 hI hO m v hp
    · exact rkf_159 hI hO m v hp
    · exact rkf_160 hI hO m v hp
    · exact rkf_162 hI hO m v hp
    · exact rkf_170 hI hO m v hp
    · exact rkf_171 hI hO m v hp
    · exact rkf_172 hI hO m v hp
    · exact rkf_173 hI hO m v hp
    · exact rkf_174 hI hO m v hp
    · exact rkf_175 hI hO m v hp
    · exact rkf_179 hI hO m v hp
    · exact rkf_182 hI hO m v hp
    · exact rkf_186 hI hO m v hp
    · exact rkf_213 hI hO m v hp
    · exact rkf_214 hI hO m v hp
    · exact rkf_218 hI hO m v hp
    · exact rkf_242 hI hO m v hp
    · exact rkf_243 hI hO m v hp
    · exact rkf_244 hI hO m v hp
    · exact rkf_245 hI hO m v hp
    · exact rkf_246 hI hO m v hp
    · exact rkf_247 hI hO m v hp
    · exact rkf_263 hI hO m v hp
    · exact rkf_266 hI hO m v (pop_q_lt hn hr m (by omega)) hp
    · exact rkf_292 hI hO m v (pop_q_lt hn hr m (by omega)) hp
    · exact rkf_301 hI hO m v hp
    · exact rkf_306 hI hO m v hp
    · exact rkf_307 hI hO m v hp
    · exact rkf_310 hI hO m v hp
    · exact rkf_313 hI hO m v hp
    · exact rkf_343 hI hO m v hp

/-- info: 'Concurrency.LendLock.step_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_facts

end Concurrency.LendLock
