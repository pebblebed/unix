-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_busy
import concurrency.lendlock_count
import concurrency.lendlock_level

/-!
# concurrency/lendlock_whole.lean

The cover with no chain lock held, of concurrency/lendlock.lean's
listing (PLAN.md, "G8f"): lend_walk2_lends.lean's `cover_whole`. Of
every state the listing reaches on at most four CPUs (`n + n ≤ 8`),
under SC.

  `cover_lent`    with no chain lock held on `b` and no releaser of
                  `b` clearing, if a thread is enrolled on `b` then
                  b's record lends, and the thread it lends to has
                  an effective priority (lend.lean's `best`, from
                  any base) at least as good as the level the record
                  lends
  `cover_whole`   and at least as good as that sleeper's level: the
                  family's theorem, the simulator's `Q:`

and `lends_counted`, `lends_or_busy`, `quiet_lends`, `cover_lent`
and `cover_whole` under x86-TSO (`*_tso`).

`cover_lent` is `quiet_lends` (concurrency/lendlock_busy.lean) and
`epri_covers` (concurrency/lendlock_count.lean). `cover_whole` adds
the third part, that the level lent covers the sleeper's:
concurrency/lendlock_level.lean's `level_quiet` (PLAN.md's G8e,
proved beside this grain and in before it landed), which asks that
the sleeper be past its store of its level (78); with no holder of
the lock's chain a thread enrolled on it is past its block's chain
section (`asleep_above`), so it is. `cover_of_level` is the step
between, of any thread whose level the record's covers.

What is not the family's: "no releaser clearing" is the listing's
`clearing` (lendlock_busy.lean), which leaves out a release on its
fast path, so fewer states are excused; and the family names its
sleeper by its pc (58 to 174 there), here it is any CPU whose
thread's `on` word names the lock.
-/

set_option warningAsError true

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-- **A quiet lock with a sleeper lends, to a thread whose effective
priority covers what it lends.** With no chain lock held on `b` and
no releaser of `b` clearing, a thread enrolled on `b` means b's
record lends, and the effective priority of the thread lent to, by
its counts and any base, is at least as good as the level lent. -/
theorem cover_lent (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) b)
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (τ : Nat) (hon : s.g "on" τ = b) (base : Nat) :
    s.g "inh" b ≠ 0 ∧ Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tepri" b := by
  have hl := quiet_lends hn h b hb hq hc τ hon
  exact ⟨hl, epri_covers hn h b hl base⟩

/-- The same against a thread's level, where the level the record
lends is at least as good as it (`hlv`). -/
theorem cover_of_level (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) b)
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (τ : Nat) (hon : s.g "on" τ = b) (hlv : s.g "tepri" b ≤ s.g "tpri" τ) (base : Nat) :
    s.g "inh" b ≠ 0 ∧ Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tpri" τ := by
  obtain ⟨h1, h2⟩ := cover_lent hn h b hb hq hc τ hon base
  exact ⟨h1, Nat.le_trans h2 hlv⟩

/-- **The cover with no chain lock held, whole.** With no chain lock
held on `b` and no releaser of `b` clearing, if a thread is asleep on
`b` then b's record lends, and the thread it lends to has an
effective priority (lend.lean's `best`, from any base) at least as
good as that sleeper's level. -/
theorem cover_whole (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) b)
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (k : Fin n) (hon : s.g "on" (k.val + 1) = b) (base : Nat) :
    s.g "inh" b ≠ 0 ∧
      Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tpri" (k.val + 1) := by
  have hl := quiet_lends hn h b hb hq hc _ hon
  obtain ⟨hpc, hlk⟩ := asleep_above hn h k (by rw [hon]; exact hb)
  have h78 : 78 ≤ (s.cpu k).pc := by
    refine Classical.byContradiction fun hlt => hq k ?_
    rw [← hon, hlk]
    exact outHolds (show (30 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 33) ∨
      (37 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 218) by omega)
  exact cover_of_level hn h b hb hq hc _ hon (level_quiet hn h b hb hq hl k hon h78) base

/-! ## Under x86-TSO

Of the drained view of every state the listing reaches under x86-TSO,
which is a state it reaches under SC (concurrency/lendlock_tso.lean,
`lendlock_view_tso`). The record, the counts, `on` and the owner
word are written by read-modify-writes only, so those words are in
memory as the view has them (`unprot_tso`); the pcs and locals are
the state's own. Any other theorem of this grain has its form the
same way, in a line. -/

section tso
variable {T : SysT n}

theorem lends_counted_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (hb : T.view.g "inh" b ≠ 0) :
    T.view.g "back" (T.view.g "inh" b * NPRIO + T.view.g "tepri" b) <
      T.view.g "lent" (T.view.g "inh" b * NPRIO + T.view.g "tepri" b) :=
  lends_counted hn (lendlock_view_tso hn h) b hb

theorem lends_or_busy_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (hb : b ≠ 0) (t : Nat) (ht : T.view.g "on" t = b) :
    T.view.g "inh" b ≠ 0 ∨ Clr T.view b ∨ ∃ c : Fin n, unWin (T.view.cpu c) b :=
  lends_or_busy hn (lendlock_view_tso hn h) b hb t ht

theorem quiet_lends_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Holds (T.view.cpu c) b)
    (hc : ∀ c : Fin n, ¬ (clearing (T.view.cpu c) ∧ (T.view.cpu c).l "l" = b))
    (t : Nat) (ht : T.view.g "on" t = b) : T.view.g "inh" b ≠ 0 :=
  quiet_lends hn (lendlock_view_tso hn h) b hb hq hc t ht

theorem cover_lent_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Holds (T.view.cpu c) b)
    (hc : ∀ c : Fin n, ¬ (clearing (T.view.cpu c) ∧ (T.view.cpu c).l "l" = b))
    (τ : Nat) (hon : T.view.g "on" τ = b) (base : Nat) :
    T.view.g "inh" b ≠ 0 ∧
      Concurrency.Lend.best T.view.g (T.view.g "inh" b) base ≤ T.view.g "tepri" b :=
  cover_lent hn (lendlock_view_tso hn h) b hb hq hc τ hon base

theorem cover_whole_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Holds (T.view.cpu c) b)
    (hc : ∀ c : Fin n, ¬ (clearing (T.view.cpu c) ∧ (T.view.cpu c).l "l" = b))
    (k : Fin n) (hon : T.view.g "on" (k.val + 1) = b) (base : Nat) :
    T.view.g "inh" b ≠ 0 ∧
      Concurrency.Lend.best T.view.g (T.view.g "inh" b) base ≤ T.view.g "tpri" (k.val + 1) :=
  cover_whole hn (lendlock_view_tso hn h) b hb hq hc k hon base

end tso

/-- info: 'Concurrency.LendLock.cover_lent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_lent

/-- info: 'Concurrency.LendLock.cover_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_whole

/-- info: 'Concurrency.LendLock.cover_whole_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_whole_tso

end Concurrency.LendLock
