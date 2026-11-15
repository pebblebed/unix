-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_epoch

/-!
# concurrency/lend_walk2_exact.lean

The other direction, stated (PLAN.md, B1's w9 to w12). Everything
proved of the walk says a level is at least as good as something
(`level_covers`, `quiet_covers`, `lent_queued`). `E1` says a level is
no better than something standing warrants:

  `E1`   a thread enrolled on a lock is queued at its own base level
         or at a level some turnstile lends it now, outside two
         windows: `counting`, a lender between its count of a loan to
         the thread and its turnstile's words; and `hopping`, a
         walker that lent to the thread and has not yet raised it,
         which excuses only a level no better than every warrant.

It is concurrency/lend_walk2_sim.py's `exact` check, clause E1, word
for word (`exact_failing`, `exact_windows`, `better`); w9's third
window, `raising`, is E2's. Of the walk without the count it is
FALSE: a walker raised a thread on a loan that no longer stood
(`noepoch`: seed 2125, step 32162, pc 162), which is why the walk
counts enrolments. Of the walk with the count it has held on every
execution tried (PLAN.md, w11 and w12).

NOT PROVED. What is here is the statement, the invariant it would be
proved by, and the one theorem that the invariant gives it
(`e1_of_exact`). The invariant, `Exact`, is checked at every step by
the simulator (failures `X.<clause>`; it fails of the walk without
the count at the seed above). It says the level a thread is queued
at, or is about to queue at, is warranted (`Warr`): its base; a
turnstile's level; `Cntg`, a lender has counted that level for it
and not yet shown it; or `Hopw`, a turnstile lends it a better level
and a walker that lent it, fresh in lend_walk2_epoch.lean's sense, is
on its way to raise it. By the pc of the thread's own CPU:

  `bk`      48: `bk` is `back[t][q]` still, or `Hopw` (a walker has
            lowered a loan of level `q` meanwhile and counted it
            back);
  `ln`      49: if `bk` is not `ln`, level `q` is warranted;
  `lvl`     50, and the result at 51, 56 and 57: warranted;
  `bs`      45 to 55: `b` is the thread's base;
  `queued`  58 to 174: the queued level is warranted.

Why it should be inductive, for whoever proves it. A loan to a
thread that is scanning (45 to 57) or asleep is never taken away,
only lowered: the thread owns the lock that lends (a turnstile
lends to a candidate, and a candidate that is enrolled elsewhere is
the owner), so no walk at that lock is refused and waives, and the
loan's return is the thread's own (41, 199). A lowering (98) leaves
its walker a witness at 99, and the witness cannot finish before the
thread is queued, since it needs the chain the thread holds. So at
49 the count read at 48, if it differs from `bk`, is a loan standing
(lend_walk2_count.lean's `Cnt`: the count is the turnstiles that
lend the level and the CPUs between a count and its words), or one
lowered since 47 (`bk`). A witness ends by raising the thread to the
level its turnstile lends (162: `HopWit`'s `p ≤ tepri[b]` with
lend_walk2_cover.lean's `good`, `tepri[b] ≤ p`), never otherwise:
it is fresh, so the comparison at 265 lets it go on, and it cannot
leave at 157, the thread being queued worse than the turnstile
lends. Owed: that proof, a seventh invariant by
lend_walk2_hop.lean's method over `prog0` with the witness's
condition a parameter, as `Hop` has it.
-/

set_option warningAsError true

namespace Concurrency.LendWalk2
open Model

variable {n : Nat} {s : Sys n}

/-! ## E1, as the simulator's `exact` check states it -/

/-- Thread `w + 1` is enrolled on a lock and its level is written
(the simulator's `queued`). -/
def Queued (s : Sys n) (w : Fin n) : Prop :=
  s.g "on" (w.val + 1) ≠ 0 ∧ 58 ≤ seenPc (s.cpu w).pc ∧ seenPc (s.cpu w).pc ≤ 174

/-- Level `q` is warranted for thread `t` by what stands in memory:
it is t's base, or a turnstile lends `t` the level `q` now. -/
def Warranted (g : Store) (t q : Nat) : Prop :=
  q = g "base" t ∨ ∃ b, 1 ≤ b ∧ b ≤ NLOCKS ∧ g "inh" b = t ∧ g "tepri" b = q

/-- Thread `t` is queued better than every warrant (the simulator's
`better`). -/
def Better (g : Store) (t : Nat) : Prop :=
  g "tpri" t < g "base" t ∧
  ∀ b, 1 ≤ b → b ≤ NLOCKS → g "inh" b = t → g "tpri" t < g "tepri" b

/-- A walker that lent to `t` and has not yet raised it. -/
def hopping (c : Cpu) (t : Nat) : Prop :=
  99 ≤ seenPc c.pc ∧ seenPc c.pc ≤ 162 ∧ c.l "o" = t

/-- A lender that has counted a loan to `t` and not yet shown it in
its turnstile. -/
def counting (c : Cpu) (t : Nat) : Prop :=
  (c.pc = 92 ∨ c.pc = 93 ∨ c.pc = 98 ∨ c.pc = 121 ∨ c.pc = 122 ∨ c.pc = 127 ∨ c.pc = 241 ∨
    c.pc = 242 ∨ c.pc = 247) ∧ c.l "t" = t

/-- **E1.** A thread enrolled on a lock is queued at its own base
level or at a level some turnstile lends it now, unless a lender is
`counting` for it, or a walker is `hopping` for it and it is queued
no better than every warrant. -/
def E1 (s : Sys n) : Prop :=
  ∀ w : Fin n, Queued s w →
    Warranted s.g (w.val + 1) (s.g "tpri" (w.val + 1)) ∨
    (∃ c : Fin n, counting (s.cpu c) (w.val + 1)) ∨
    ((∃ c : Fin n, hopping (s.cpu c) (w.val + 1)) ∧ ¬ Better s.g (w.val + 1))

/-! ## The invariant it would be proved by -/

/-- A lender has counted level `q` for `t` and not yet shown it. -/
def Cntg (s : Sys n) (t q : Nat) : Prop :=
  ∃ c : Fin n, ((s.cpu c).pc = 92 ∨ (s.cpu c).pc = 93 ∨ (s.cpu c).pc = 98 ∨ (s.cpu c).pc = 121 ∨
    (s.cpu c).pc = 122 ∨ (s.cpu c).pc = 241 ∨ (s.cpu c).pc = 242 ∨ (s.cpu c).pc = 247) ∧
    (s.cpu c).l "t" = t ∧ (s.cpu c).l "p" = q

/-- A turnstile lends `t` a level better than `q`, and a walker that
lent it, fresh, is on its way to raise `t`. -/
def Hopw (s : Sys n) (t q : Nat) : Prop :=
  ∃ (b : Nat) (c : Fin n), 1 ≤ b ∧ b ≤ NLOCKS ∧ s.g "inh" b = t ∧ s.g "tepri" b < q ∧
    hopWit s c b t ∧ 99 ≤ seenPc (s.cpu c).pc

/-- Level `q` is warranted for thread `t`. -/
def Warr (s : Sys n) (t q : Nat) : Prop := Warranted s.g t q ∨ Cntg s t q ∨ Hopw s t q

/-- What thread `w + 1`, enrolled, knows of its level, by the pc of
its CPU. -/
structure ExactOK (s : Sys n) (w : Fin n) : Prop where
  bs : (45 ≤ seenPc (s.cpu w).pc ∧ seenPc (s.cpu w).pc ≤ 55) →
    (s.cpu w).l "b" = s.g "base" (w.val + 1)
  bk : seenPc (s.cpu w).pc = 48 →
    (s.cpu w).l "bk" = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
    Hopw s (w.val + 1) ((s.cpu w).l "q")
  ln : seenPc (s.cpu w).pc = 49 → (s.cpu w).l "bk" ≠ (s.cpu w).l "ln" →
    Warr s (w.val + 1) ((s.cpu w).l "q")
  lvl : seenPc (s.cpu w).pc = 50 → Warr s (w.val + 1) ((s.cpu w).l "q")
  res : (seenPc (s.cpu w).pc = 51 ∨ seenPc (s.cpu w).pc = 56) →
    Warr s (w.val + 1) ((s.cpu w).l "r")
  top : seenPc (s.cpu w).pc = 57 → Warr s (w.val + 1) ((s.cpu w).l "p")
  queued : (58 ≤ seenPc (s.cpu w).pc ∧ seenPc (s.cpu w).pc ≤ 174) →
    Warr s (w.val + 1) (s.g "tpri" (w.val + 1))

/-- The invariant: of every enrolled thread. Checked on executions,
not proved. -/
def Exact (s : Sys n) : Prop := ∀ w : Fin n, s.g "on" (w.val + 1) ≠ 0 → ExactOK s w

/-- **The invariant gives E1**: a warrant is the base, a turnstile's
level, a lender counting, or a walker hopping with a turnstile that
lends better than the thread is queued. -/
theorem e1_of_exact (h : Exact s) : E1 s := by
  intro w ⟨hon, hlo, hhi⟩
  rcases (h w hon).queued ⟨hlo, hhi⟩ with a | ⟨c, hc, ht, _⟩ | ⟨b, c, hb1, hb2, hi, hlt, ⟨hw, _⟩, h99⟩
  · exact Or.inl a
  · refine Or.inr (Or.inl ⟨c, ?_, ht⟩)
    omega
  · refine Or.inr (Or.inr ⟨⟨c, h99, ?_, ?_⟩, fun hb => ?_⟩)
    · have := hw.win.2.1
      rw [seenC_pc] at this; exact this
    · have := hw.2.1
      rw [seenC_o] at this; exact this
    · have := hb.2 b hb1 hb2 hi
      omega

/-- info: 'Concurrency.LendWalk2.e1_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1_of_exact

end Concurrency.LendWalk2
