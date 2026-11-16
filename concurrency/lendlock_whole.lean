-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_busy
import concurrency.lendlock_count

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
  `cover_whole`   so, where the level the record lends is at least
                  as good as a sleeper's level, the thread lent to
                  has an effective priority at least as good as that
                  sleeper's level: the simulator's `Q:`

and `lends_counted`, `lends_or_busy`, `quiet_lends` and `cover_lent`
under x86-TSO (`*_tso`).

`cover_lent` is `quiet_lends` (concurrency/lendlock_busy.lean) and
`epri_covers` (concurrency/lendlock_count.lean), and has no
hypothesis but the lock's quiet. `cover_whole` is the family's
statement with its third part, that the level lent covers the
sleeper's (`level_covers`: PLAN.md's G8e, concurrency/
lendlock_level.lean, proved beside this grain), taken as a
hypothesis of the state: of the theorems this grain proves it is the
one that rests on a layer not under it, and it rests on it by one
`Nat.le_trans`.

What is not the family's: "no releaser clearing" is the listing's
`clearing` (lendlock_busy.lean), which leaves out a release on its
fast path; the family's sleeper is a CPU in its block by pc, here a
thread whose `on` word names the lock, which is what `quiet_lends`
takes.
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

/-- **The cover with no chain lock held, whole.** With no chain lock
held on `b` and no releaser of `b` clearing, if a thread is asleep on
`b`, and the level b's record lends is at least as good as that
thread's level (`hlv`: level_covers), then b's record lends, and the
thread it lends to has an effective priority at least as good as the
sleeper's level. -/
theorem cover_whole (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) b)
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (τ : Nat) (hon : s.g "on" τ = b) (hlv : s.g "tepri" b ≤ s.g "tpri" τ) (base : Nat) :
    s.g "inh" b ≠ 0 ∧ Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tpri" τ := by
  obtain ⟨h1, h2⟩ := cover_lent hn h b hb hq hc τ hon base
  exact ⟨h1, Nat.le_trans h2 hlv⟩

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

end tso

/-- info: 'Concurrency.LendLock.cover_lent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_lent

/-- info: 'Concurrency.LendLock.cover_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_whole

/-- info: 'Concurrency.LendLock.cover_lent_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_lent_tso

end Concurrency.LendLock
