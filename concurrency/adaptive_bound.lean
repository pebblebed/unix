-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_live
import model.Progress
import model.Sim

/-!
# concurrency/adaptive_bound.lean

The adaptive lock's bound: a wake that is owed is made within a
bounded number of steps of the CPUs waited on (PLAN.md, proof
backlog, "the adaptive lock's progress"; HACKING.md, recipe 11).
Proof-only, over concurrency/adaptive.lean's program; nothing here is
printed.

adaptive_live.lean proves that a wake is always coming (`pipe`): while
lock `l` owes one, `l` is held, or a releaser of `l` is between its
clear of the owner and its wake, or a thread is on its way to `l`'s
fast path. That is an invariant. This module counts the way, in
model/Progress.lean's form.

The goal. A wake of `l` is pending (`Pend`) while a thread is enrolled
on `l` or about to be, or has been popped and not yet woken, until a
releaser of `l` makes the wake's compare-and-swap (pc 69); `pend_exit`
says nothing else ends it.

Who is waited on. A candidate (`cand`) is a CPU in the pipeline: the
holder of `l`, a releaser of it, a thread on its way. Each has a rank
(`rk`): its own steps to the compare-and-swap, with every wait still
ahead of it at its worst. A thread on its way has the holder's whole
tenure ahead; the holder has its section, the release and the chain
lock's queue; the releaser has the queue (`lp`: a tenure for each
ticket ahead, as scheduler/whole_live.lean counts the run queue
lock's) and the pop. The lock barges, so there may be several
candidates at once and new ones arrive; the CPU awaited (`Aw`) is the
one a candidate of least rank waits on: that candidate itself, or,
while it spins for the chain lock, the holder of the ticket being
served. No step of any CPU raises the least rank and every step of an
awaited CPU lowers it (`cand_step`); a thread at the fast path that
finds the lock held is replaced by the holder, whose rank is lower,
and that is where "an owner word names a holder" is needed.

What is proved, for any number of CPUs up to the model's four threads:

* `wake_bounded_from`: from any state the invariants admit (`Sound`),
  while a wake of `l` is pending the awaited CPUs take at most
  `WAKE_MAX n S = S + 34 + n * CHAIN` steps between them.
* `awaited_some`: while a wake is pending some CPU is awaited; a
  spinner's ticket queue has a holder at its head (`Tickets`). The
  bound is not met by standing still.
* `pend_exit`: a step that ends the pending wake and leaves no bad
  pick in flight is the compare-and-swap at pc 69 by a releaser of
  `l`.
* `owner_held`: an owner word that is not 0 names a thread whose CPU
  holds the lock (`Held`; adaptive.lean has the converse, `holdS`).
* `never_blocks`, `test_owes_none`: see "The test never blocks".

Two assumptions are in the statement.

The pick is good (PLAN.md, DECIDED 2026-11-11). adaptive.lean's pop
retries a `choose` until it names an enrolled thread (pcs 61 to 66),
which no step count bounds. `Pend` holds only while no pick in flight
is bad (`GoodPick`): the thread chosen is enrolled on the chooser's
lock, every chooser's, since a releaser waits in the chain lock's
queue behind the pops of other locks. A run in which every choice at
pcs 61 and 64 names such a thread keeps `GoodPick`; a bad choice ends
`Pend` and the count with it. This is what
concurrency/turnstile_step.lean proves of the real pop, which takes
the queue's head (`fifos`).

The holder's section is the client's. In the test it is one label
(pc 43). The ranking gives it `S` steps, a parameter, and needs only
that `S` is positive: the bound is linear in the section, and a
client states its own.

The test never blocks. In adaptive.lean's test a thread holds one
lock at a time and is RUNNING while it holds it, so a spinner's read
of the owner's state says RUNNING every time, the spin never gives
up, and no state reached from the initial one has a CPU in a slow
path (`never_blocks`). Nothing is ever pending there
(`test_owes_none`), so `wake_bounded`, the bound of the test's states,
holds with nothing to count, and so do adaptive_live.lean's
`wake_coming` and adaptive_step.lean's `wake_finds_blocked` of those
states. The content is in the invariants, which constrain no local a
spinner reads the state into and admit every state of the slow paths;
`wake_bounded_from` is stated of all of them. A test in which a
holder can be seen asleep (a holder that blocks on a second lock, or
a `choose` for the state read) would reach them; that is a change to
adaptive.lean and is not made here.

concurrency/adaptive_sim.py checks the same ranking on random
executions, the spin made to give up at random; it was tried there
first.

Assumptions beyond the model: adaptive.lean's (one thread per CPU,
the two abstractions); sequential consistency. The program is free of
plain stores and every state x86-TSO reaches is one of these
(`ReachT_storeFree`); the bound is a count over a trace and is stated
of this semantics' traces only.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Adaptive
open Model

variable {n : Nat} {s : Sys n}

/-! ## The chain locks: a step takes a ticket, serves one, or neither -/

/-- A step that neither takes nor serves a chain lock's ticket. -/
structure LockSame (s : Sys n) (k : Fin n) (s' : Sys n) : Prop where
  own : ∀ q, s'.g "lk_owner" q = s.g "lk_owner" q
  nxt : ∀ q, s'.g "lk_next" q = s.g "lk_next" q
  hold : holding (s'.cpu k) ↔ holding (s.cpu k)
  same : holding (s.cpu k) →
    (s'.cpu k).l "b" = (s.cpu k).l "b" ∧ (s'.cpu k).l "tk" = (s.cpu k).l "tk"
  /-- A tenure stays on its side: the acquire's or the release's. -/
  side : holding (s.cpu k) → ((s'.cpu k).pc ≤ 35 ↔ (s.cpu k).pc ≤ 35)
  ns : (s.cpu k).pc ≠ 18 ∧ (s.cpu k).pc ≠ 51 ∧ (s.cpu k).pc ≠ 27 ∧ (s.cpu k).pc ≠ 35 ∧
    (s.cpu k).pc ≠ 74

/-- A step that takes a ticket. -/
structure LockTake (s : Sys n) (k : Fin n) (s' : Sys n) : Prop where
  pcs : (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 51
  nh : ¬ holding (s.cpu k)
  h' : holding (s'.cpu k)
  b : (s'.cpu k).l "b" = (s.cpu k).l "b"
  tk : (s'.cpu k).l "tk" = s.g "lk_next" ((s.cpu k).l "b")
  own : ∀ q, s'.g "lk_owner" q = s.g "lk_owner" q
  nxt : ∀ q, s'.g "lk_next" q =
    if q = (s.cpu k).l "b" then s.g "lk_next" q + 1 else s.g "lk_next" q

/-- A step that serves the next ticket. -/
structure LockServe (s : Sys n) (k : Fin n) (s' : Sys n) : Prop where
  pcs : (s.cpu k).pc = 27 ∨ (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 74
  cr : inCrit (s.cpu k)
  nh' : ¬ holding (s'.cpu k)
  own : ∀ q, s'.g "lk_owner" q =
    if q = (s.cpu k).l "b" then s.g "lk_owner" q + 1 else s.g "lk_owner" q
  nxt : ∀ q, s'.g "lk_next" q = s.g "lk_next" q

set_option hygiene false in
/-- One pc of `lock_cases` that neither takes nor serves, after
`step_simp`. -/
macro "ls_fin " hp:ident : tactic => `(tactic| (
  exact ⟨by intro q; simp [Store.set_def], by intro q; simp [Store.set_def],
    by simp [holding, $hp:ident, upd_apply],
    by first | (intro hh; simp [holding, $hp:ident] at hh; done) | (intro _; simp [upd_apply]),
    by first | (intro hh; simp [holding, $hp:ident] at hh; done) | (intro _; simp [$hp:ident]),
    by omega⟩))

set_option hygiene false in
macro "ls_k " hp:ident : tactic => `(tactic| (
  left
  step_simp $hp prog_eq
  (try split) <;> ls_fin $hp))

set_option hygiene false in
/-- The same at a compare-and-swap, whose test is `h0`. -/
macro "ls_cas " hp:ident h0:ident : tactic => `(tactic| (
  left
  step_simp $hp prog_eq
  simp only [$h0:ident, ↓reduceIte]
  ls_fin $hp))

set_option maxHeartbeats 4000000 in
/-- Every step takes a ticket, serves one, or does neither. -/
theorem lock_cases (s : Sys n) (k : Fin n) (v : Nat) :
    LockSame s k (step prog s k v) ∨ LockTake s k (step prog s k v) ∨
    LockServe s k (step prog s k v) := by
  pc_cases (s.cpu k).pc : 77 with hp
  · ls_k hp   -- 0
  · ls_k hp   -- 1
  · ls_k hp   -- 2
  · ls_k hp   -- 3
  · ls_k hp   -- 4
  · ls_k hp   -- 5
  · ls_k hp   -- 6
  · ls_k hp   -- 7
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0   -- 8
    · ls_cas hp h0
    · ls_cas hp h0
  · ls_k hp   -- 9
  · ls_k hp   -- 10
  · ls_k hp   -- 11
  · ls_k hp   -- 12
  · ls_k hp   -- 13
  · ls_k hp   -- 14
  · ls_k hp   -- 15
  · ls_k hp   -- 16
  · ls_k hp   -- 17
  · right; left   -- 18
    step_simp hp prog_eq
    exact ⟨by omega, by simp [holding, hp], by simp [holding, upd_apply], by simp [upd_apply],
      by simp [upd_apply], by intro q; simp [Store.set_def],
      by intro q; simp [Store.set_def]; split <;> simp_all⟩
  · ls_k hp   -- 19
  · ls_k hp   -- 20
  · ls_k hp   -- 21
  · ls_k hp   -- 22
  · ls_k hp   -- 23
  · ls_k hp   -- 24
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0   -- 25
    · ls_cas hp h0
    · ls_cas hp h0
  · ls_k hp   -- 26
  · right; right   -- 27
    step_simp hp prog_eq
    exact ⟨by omega, by simp [inCrit, hp], by simp [holding, upd_apply],
      by intro q; simp [Store.set_def]; split <;> simp_all, by intro q; simp [Store.set_def]⟩
  · ls_k hp   -- 28
  · ls_k hp   -- 29
  · ls_k hp   -- 30
  · ls_k hp   -- 31
  · ls_k hp   -- 32
  · ls_k hp   -- 33
  · ls_k hp   -- 34
  · right; right   -- 35
    step_simp hp prog_eq
    exact ⟨by omega, by simp [inCrit, hp], by simp [holding, upd_apply],
      by intro q; simp [Store.set_def]; split <;> simp_all, by intro q; simp [Store.set_def]⟩
  · ls_k hp   -- 36
  · ls_k hp   -- 37
  · ls_k hp   -- 38
  · ls_k hp   -- 39
  · ls_k hp   -- 40
  · ls_k hp   -- 41
  · ls_k hp   -- 42
  · ls_k hp   -- 43
  · ls_k hp   -- 44
  · ls_k hp   -- 45
  · ls_k hp   -- 46
  · ls_k hp   -- 47
  · ls_k hp   -- 48
  · ls_k hp   -- 49
  · ls_k hp   -- 50
  · right; left   -- 51
    step_simp hp prog_eq
    exact ⟨by omega, by simp [holding, hp], by simp [holding, upd_apply], by simp [upd_apply],
      by simp [upd_apply], by intro q; simp [Store.set_def],
      by intro q; simp [Store.set_def]; split <;> simp_all⟩
  · ls_k hp   -- 52
  · ls_k hp   -- 53
  · ls_k hp   -- 54
  · ls_k hp   -- 55
  · ls_k hp   -- 56
  · ls_k hp   -- 57
  · ls_k hp   -- 58
  · ls_k hp   -- 59
  · ls_k hp   -- 60
  · ls_k hp   -- 61
  · ls_k hp   -- 62
  · ls_k hp   -- 63
  · ls_k hp   -- 64
  · ls_k hp   -- 65
  · ls_k hp   -- 66
  · ls_k hp   -- 67
  · ls_k hp   -- 68
  · by_cases h0 : s.g "state" ((s.cpu k).l "t") = 0   -- 69
    · ls_cas hp h0
    · ls_cas hp h0
  · ls_k hp   -- 70
  · ls_k hp   -- 71
  · ls_k hp   -- 72
  · ls_k hp   -- 73
  · right; right   -- 74
    step_simp hp prog_eq
    exact ⟨by omega, by simp [inCrit, hp], by simp [holding, upd_apply],
      by intro q; simp [Store.set_def]; split <;> simp_all, by intro q; simp [Store.set_def]⟩
  · ls_k hp   -- 75
  · ls_k hp   -- 76
  · left
    have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have e : step prog s k v = s := by simp only [step, hnone]
    rw [e]
    exact ⟨fun _ => rfl, fun _ => rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩, fun _ => Iff.rfl, by omega⟩

/-! ## Every ticket has a holder -/

/-- The ticket being served and every ticket taken after it are held:
a CPU spinning for a chain lock is waiting on someone. -/
def Tickets (s : Sys n) : Prop :=
  ∀ q t, s.g "lk_owner" q ≤ t → t < s.g "lk_next" q →
    ∃ c, holding (s.cpu c) ∧ (s.cpu c).l "b" = q ∧ (s.cpu c).l "tk" = t

theorem tickets_step (hI : Inv s) (hT : Tickets s) (k : Fin n) (v : Nat) :
    Tickets (step prog s k v) := by
  have hother : ∀ c, c ≠ k → (step prog s k v).cpu c = s.cpu c :=
    fun c hc => step_cpu_other prog s k c v hc
  rcases lock_cases s k v with hS | hTk | hSv
  · intro q t ho hn
    rw [hS.own] at ho; rw [hS.nxt] at hn
    obtain ⟨c, hc, hq, ht⟩ := hT q t ho hn
    by_cases e : c = k
    · subst e
      obtain ⟨e1, e2⟩ := hS.same hc
      exact ⟨c, hS.hold.2 hc, e1.trans hq, e2.trans ht⟩
    · exact ⟨c, by rw [hother c e]; exact ⟨hc, hq, ht⟩⟩
  · intro q t ho hn
    rw [hTk.own] at ho; rw [hTk.nxt] at hn
    by_cases e : q = (s.cpu k).l "b" ∧ t = s.g "lk_next" q
    · exact ⟨k, hTk.h', by rw [hTk.b]; exact e.1.symm, by rw [hTk.tk, ← e.1]; exact e.2.symm⟩
    · have hn' : t < s.g "lk_next" q := by
        by_cases e1 : q = (s.cpu k).l "b"
        · simp only [e1, ↓reduceIte] at hn
          have : t ≠ s.g "lk_next" q := fun e2 => e ⟨e1, e2⟩
          rw [e1] at this
          rw [e1]
          omega
        · simpa [e1] using hn
      obtain ⟨c, hc, hq, ht⟩ := hT q t ho hn'
      have hne : c ≠ k := fun e' => hTk.nh (e' ▸ hc)
      exact ⟨c, by rw [hother c hne]; exact ⟨hc, hq, ht⟩⟩
  · intro q t ho hn
    rw [hSv.own] at ho; rw [hSv.nxt] at hn
    have hk := (hI.lkCpu k).2.2 hSv.cr
    by_cases e : q = (s.cpu k).l "b"
    · simp only [e, ↓reduceIte] at ho
      obtain ⟨c, hc, hq, ht⟩ := hT q t (by rw [e]; omega) hn
      have hne : c ≠ k := fun e' => by subst e'; omega
      exact ⟨c, by rw [hother c hne]; exact ⟨hc, hq, ht⟩⟩
    · simp only [e, ↓reduceIte] at ho
      obtain ⟨c, hc, hq, ht⟩ := hT q t ho hn
      have hne : c ≠ k := fun e' => by subst e'; exact e hq.symm
      exact ⟨c, by rw [hother c hne]; exact ⟨hc, hq, ht⟩⟩

theorem tickets_init (n : Nat) : Tickets (init n) := by
  intro q t ho hn'; simp [init] at ho hn' <;> omega

/-! ## An owner word names a holder

adaptive.lean has that a holder's lock names it (`holdS`). The bound
needs the converse: a lock whose owner word is not 0 has a CPU that
holds it, which is who a sleeper is waiting for. -/

/-- A lock whose owner word is set is held by some CPU. -/
def Held (s : Sys n) : Prop :=
  ∀ l, s.g "owner" l ≠ 0 → ∃ c, holds (s.cpu c) ∧ (s.cpu c).l "l" = l

theorem held_frame {k : Fin n} {c' : Cpu} {g' : Store} (hH : Held s)
    (hown : ∀ l, g' "owner" l ≠ 0 → s.g "owner" l ≠ 0 ∨ (holds c' ∧ c'.l "l" = l))
    (hk : ∀ l, g' "owner" l ≠ 0 → holds (s.cpu k) → (s.cpu k).l "l" = l →
      holds c' ∧ c'.l "l" = l) :
    Held { s with g := g', cpu := upd s.cpu k c' } := by
  intro l hl
  rcases hown l hl with h | h
  · obtain ⟨c, hc, hcl⟩ := hH l h
    by_cases hck : c = k
    · subst hck
      exact ⟨c, by simpa [upd_apply] using hk l hl hc hcl⟩
    · exact ⟨c, by simpa [upd_apply, hck] using And.intro hc hcl⟩
  · exact ⟨k, by simpa [upd_apply] using h⟩

set_option hygiene false in
/-- One pc of `held_step`, after `step_simp`: the owner words are as
they were, and a holder that moves still holds. -/
macro "hd_fin " hp:ident : tactic => `(tactic| (
  refine held_frame hH (fun l hl => Or.inl (by first | exact hl | simpa [Store.set_def] using hl))
    (fun l hl hh e => ?_)
  first
  | (exfalso; simp [holds, $hp:ident] at hh; done)
  | (simp [holds, $hp:ident, upd_apply] at hh ⊢; simp_all; done)
  | (simp [holds, $hp:ident, upd_apply] at hh ⊢; exact e)))

set_option hygiene false in
macro "hd_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  (try split) <;> hd_fin $hp))

set_option maxHeartbeats 4000000 in
theorem held_step (hH : Held s) (k : Fin n) (v : Nat) : Held (step prog s k v) := by
  pc_cases (s.cpu k).pc : 77 with hp
  · hd_k hp   -- 0
  · hd_k hp   -- 1
  · hd_k hp   -- 2
  · hd_k hp   -- 3
  · hd_k hp   -- 4
  · hd_k hp   -- 5
  · hd_k hp   -- 6
  · hd_k hp   -- 7
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0   -- 8
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine held_frame hH (fun l hl => ?_) (fun l hl hh e => by exfalso; simp [holds, hp] at hh)
      by_cases e : l = (s.cpu k).l "l"
      · exact Or.inr (by simp [holds, upd_apply, e, h0])
      · exact Or.inl (by simpa [Store.set_def, e] using hl)
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      hd_fin hp
  · hd_k hp   -- 9
  · hd_k hp   -- 10
  · hd_k hp   -- 11
  · hd_k hp   -- 12
  · hd_k hp   -- 13
  · hd_k hp   -- 14
  · hd_k hp   -- 15
  · hd_k hp   -- 16
  · hd_k hp   -- 17
  · hd_k hp   -- 18
  · hd_k hp   -- 19
  · hd_k hp   -- 20
  · hd_k hp   -- 21
  · hd_k hp   -- 22
  · hd_k hp   -- 23
  · hd_k hp   -- 24
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0   -- 25
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine held_frame hH (fun l hl => ?_) (fun l hl hh e => by exfalso; simp [holds, hp] at hh)
      by_cases e : l = (s.cpu k).l "l"
      · exact Or.inr (by simp [holds, upd_apply, e, h0])
      · exact Or.inl (by simpa [Store.set_def, e] using hl)
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      hd_fin hp
  · hd_k hp   -- 26
  · hd_k hp   -- 27
  · hd_k hp   -- 28
  · hd_k hp   -- 29
  · hd_k hp   -- 30
  · hd_k hp   -- 31
  · hd_k hp   -- 32
  · hd_k hp   -- 33
  · hd_k hp   -- 34
  · hd_k hp   -- 35
  · hd_k hp   -- 36
  · hd_k hp   -- 37
  · hd_k hp   -- 38
  · hd_k hp   -- 39
  · hd_k hp   -- 40
  · hd_k hp   -- 41
  · hd_k hp   -- 42
  · hd_k hp   -- 43
  · step_simp hp prog_eq   -- 44
    refine held_frame hH (fun l hl => Or.inl ?_) (fun l hl hh e => ?_)
    · by_cases e : l = (s.cpu k).l "l"
      · simp [Store.set_def, e] at hl
      · simpa [Store.set_def, e] using hl
    · simp [Store.set_def, e] at hl
  · hd_k hp   -- 45
  · hd_k hp   -- 46
  · hd_k hp   -- 47
  · hd_k hp   -- 48
  · hd_k hp   -- 49
  · hd_k hp   -- 50
  · hd_k hp   -- 51
  · hd_k hp   -- 52
  · hd_k hp   -- 53
  · hd_k hp   -- 54
  · hd_k hp   -- 55
  · hd_k hp   -- 56
  · hd_k hp   -- 57
  · hd_k hp   -- 58
  · hd_k hp   -- 59
  · hd_k hp   -- 60
  · hd_k hp   -- 61
  · hd_k hp   -- 62
  · hd_k hp   -- 63
  · hd_k hp   -- 64
  · hd_k hp   -- 65
  · hd_k hp   -- 66
  · hd_k hp   -- 67
  · hd_k hp   -- 68
  · by_cases h0 : s.g "state" ((s.cpu k).l "t") = 0   -- 69
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      hd_fin hp
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      hd_fin hp
  · hd_k hp   -- 70
  · hd_k hp   -- 71
  · hd_k hp   -- 72
  · hd_k hp   -- 73
  · hd_k hp   -- 74
  · hd_k hp   -- 75
  · hd_k hp   -- 76
  · step_halted prog prog_eq hH (s.cpu k).pc

theorem held_init (n : Nat) : Held (init n) := by
  intro l hl; simp [init] at hl

/-- **An owner word names its holder.** The CPU of the thread an owner
word names holds that lock. -/
theorem Inv.ownerHeld (hI : Inv s) (hH : Held s) (l : Nat) (hl : s.g "owner" l ≠ 0) :
    ∃ c : Fin n, c.val + 1 = s.g "owner" l ∧ holds (s.cpu c) ∧ (s.cpu c).l "l" = l := by
  obtain ⟨c, hc, hcl⟩ := hH l hl
  refine ⟨c, ?_, hc, hcl⟩
  have := (hI.cpu c).holdS hc
  rw [hcl, hI.ids c] at this
  exact this.symm

/-! ## What another CPU's step leaves alone -/

set_option hygiene false in
macro "wk_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  first
  | exact h
  | (split <;> exact h)
  | (simp [Store.set_def]; exact h)
  | (simp [Store.set_def, hself, hτ]; exact h)))

set_option maxHeartbeats 4000000 in
/-- A thread that is WAKING stays so until its own CPU moves it. -/
theorem waking_step (hI : Inv s) (k : Fin n) (v : Nat) (τ : Nat) (hτ : τ ≠ (s.cpu k).id + 1)
    (h : s.g "state" τ = WAKING) : (step prog s k v).g "state" τ = WAKING := by
  pc_cases (s.cpu k).pc : 77 with hp
  · wk_k hp   -- 0
  · step_simp hp prog_eq   -- 1
    simp [Store.set_def, hτ]; exact h
  · wk_k hp   -- 2
  · wk_k hp   -- 3
  · wk_k hp   -- 4
  · wk_k hp   -- 5
  · wk_k hp   -- 6
  · wk_k hp   -- 7
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;>   -- 8
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      first | exact h | (simp [Store.set_def]; exact h)
  · wk_k hp   -- 9
  · wk_k hp   -- 10
  · wk_k hp   -- 11
  · wk_k hp   -- 12
  · wk_k hp   -- 13
  · wk_k hp   -- 14
  · wk_k hp   -- 15
  · wk_k hp   -- 16
  · wk_k hp   -- 17
  · wk_k hp   -- 18
  · wk_k hp   -- 19
  · wk_k hp   -- 20
  · wk_k hp   -- 21
  · wk_k hp   -- 22
  · wk_k hp   -- 23
  · wk_k hp   -- 24
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;>   -- 25
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      first | exact h | (simp [Store.set_def]; exact h)
  · wk_k hp   -- 26
  · wk_k hp   -- 27
  · wk_k hp   -- 28
  · wk_k hp   -- 29
  · wk_k hp   -- 30
  · wk_k hp   -- 31
  · wk_k hp   -- 32
  · wk_k hp   -- 33
  · have hself := (hI.cpu k).self (by omega)   -- 34
    wk_k hp
  · wk_k hp   -- 35
  · wk_k hp   -- 36
  · wk_k hp   -- 37
  · wk_k hp   -- 38
  · wk_k hp   -- 39
  · wk_k hp   -- 40
  · have hself := (hI.cpu k).self (by omega)   -- 41
    wk_k hp
  · wk_k hp   -- 42
  · wk_k hp   -- 43
  · wk_k hp   -- 44
  · wk_k hp   -- 45
  · wk_k hp   -- 46
  · wk_k hp   -- 47
  · wk_k hp   -- 48
  · wk_k hp   -- 49
  · wk_k hp   -- 50
  · wk_k hp   -- 51
  · wk_k hp   -- 52
  · wk_k hp   -- 53
  · wk_k hp   -- 54
  · wk_k hp   -- 55
  · wk_k hp   -- 56
  · wk_k hp   -- 57
  · wk_k hp   -- 58
  · wk_k hp   -- 59
  · wk_k hp   -- 60
  · wk_k hp   -- 61
  · wk_k hp   -- 62
  · wk_k hp   -- 63
  · wk_k hp   -- 64
  · wk_k hp   -- 65
  · wk_k hp   -- 66
  · wk_k hp   -- 67
  · wk_k hp   -- 68
  · by_cases h0 : s.g "state" ((s.cpu k).l "t") = 0   -- 69
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte, Store.set_def]
      split
      · rfl
      · exact h
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      exact h
  · wk_k hp   -- 70
  · wk_k hp   -- 71
  · wk_k hp   -- 72
  · wk_k hp   -- 73
  · wk_k hp   -- 74
  · wk_k hp   -- 75
  · wk_k hp   -- 76
  · step_halted prog prog_eq h (s.cpu k).pc

/-! ## Good picks

adaptive.lean's pop is abstract: it retries a `choose` until the
thread chosen is enrolled on the lock (pcs 61 to 66), and no step
count bounds a retried choice. The bound is of the runs in which the
choice is good, read off the state: a pick in flight names a thread
enrolled on the chooser's lock. -/

/-- No pick in flight is bad: at the loads of the pop (62, 65) the
thread chosen is enrolled on the chooser's lock, and at its tests (63,
66) the word loaded says so. -/
def GoodPick (s : Sys n) : Prop :=
  ∀ c, (((s.cpu c).pc = 62 ∨ (s.cpu c).pc = 65) →
          s.g "onts" ((s.cpu c).l "t") = (s.cpu c).l "l") ∧
       (((s.cpu c).pc = 63 ∨ (s.cpu c).pc = 66) → (s.cpu c).l "m" = (s.cpu c).l "l")

/-! ## A chain lock's tenure

Counted in its holder's steps once its ticket is being served: the
spin's steps to see that (`notice`), then the section (`rkSec`), the
pop's picks being good. -/

instance (c : Cpu) : Decidable (holding c) := by unfold holding; infer_instance
instance (c : Cpu) : Decidable (inCrit c) := by unfold inCrit; infer_instance

/-- A chain lock's tenure, at most: the spin's exit and the longer
section, the release's. -/
def CHAIN : Nat := 19

/-- Steps for a spinner whose ticket is being served to leave the
spin. -/
def notice (c : Cpu) : Nat :=
  if c.pc = 19 ∨ c.pc = 52 then 2
  else if c.pc = 20 ∨ c.pc = 53 then (if c.l "sv" = c.l "tk" then 1 else 5)
  else if c.pc = 21 ∨ c.pc = 54 then 4
  else if c.pc = 22 ∨ c.pc = 55 then 3
  else (if c.l "sv" = c.l "tk" then 2 else 6)

/-- Steps left in the chain lock's section, the serve included. -/
def rkSec (c : Cpu) : Nat :=
  if c.pc = 24 then 8
  else if c.pc = 25 then 7
  else if c.pc = 26 then (if c.l "old" = 0 then 2 else 6)
  else if c.pc = 27 then 1
  else if c.pc ≤ 35 then 36 - c.pc
  else if c.pc = 57 then 13
  else if c.pc = 58 then 12
  else if c.pc = 59 then 6
  else if c.pc = 60 then 5
  else if c.pc = 61 then 11
  else if c.pc = 62 then 10
  else if c.pc = 63 then 9
  else if c.pc = 64 then 12
  else if c.pc = 65 then 11
  else if c.pc = 66 then 10
  else 75 - c.pc

/-- The section's length by side: the acquire's, the release's. -/
def SEC (c : Cpu) : Nat := if c.pc ≤ 35 then 8 else 13

/-- Steps left in a tenure whose ticket is being served. -/
def rkOwner (c : Cpu) : Nat := if inCrit c then rkSec c else notice c + SEC c

theorem notice_le (c : Cpu) : notice c ≤ 6 ∧ 0 < notice c := by
  unfold notice; (repeat' split) <;> omega

theorem rkSec_bd {c : Cpu} (h : inCrit c) : 0 < rkSec c ∧ rkSec c ≤ 13 := by
  unfold inCrit at h
  pc_cases c.pc : 24 .. 75 with hp <;>
    first | omega | (simp [rkSec, hp] <;> (try split) <;> omega)

theorem SEC_le (c : Cpu) : SEC c ≤ 13 := by unfold SEC; split <;> omega

theorem rkOwner_le (c : Cpu) : rkOwner c ≤ CHAIN := by
  unfold rkOwner CHAIN
  split
  · rename_i h; have := (rkSec_bd h).2; omega
  · have := (notice_le c).1; have := SEC_le c; omega

theorem rkOwner_pos (c : Cpu) : 0 < rkOwner c := by
  unfold rkOwner
  split
  · rename_i h; exact (rkSec_bd h).1
  · have := (notice_le c).2; omega

set_option hygiene false in
/-- One step of a tenure being served lowers its rank. -/
macro "rk_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  first
  | (simp [rkOwner, inCrit, notice, rkSec, SEC, $hp:ident, upd_apply, *]; done)
  | (simp [rkOwner, inCrit, notice, rkSec, SEC, $hp:ident, upd_apply, *] <;> omega)
  | (split <;> rename_i hc <;> simp at hc <;>
       simp [rkOwner, inCrit, notice, rkSec, SEC, $hp:ident, upd_apply, *] <;> omega)))

set_option maxHeartbeats 4000000 in
/-- The holder of the ticket being served lowers its tenure's rank by
every step short of the serve, its pick being good. -/
theorem rkOwner_dec (hg : GoodPick s) (k : Fin n) (v : Nat) (hh : holding (s.cpu k))
    (hsv : s.g "lk_owner" ((s.cpu k).l "b") = (s.cpu k).l "tk")
    (hns : (s.cpu k).pc ≠ 27 ∧ (s.cpu k).pc ≠ 35 ∧ (s.cpu k).pc ≠ 74) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  have hm := (hg k).2
  unfold holding at hh
  pc_cases (s.cpu k).pc : 19 .. 75 with hp
  · omega
  · rk_k hp   -- 19
  · rk_k hp   -- 20
  · rk_k hp   -- 21
  · rk_k hp   -- 22
  · step_simp hp prog_eq   -- 23
    by_cases hx : (s.cpu k).l "sv" = (s.cpu k).l "tk" <;>
      simp [rkOwner, inCrit, notice, SEC, hp, upd_apply, hx]
  · rk_k hp   -- 24
  · step_simp hp prog_eq   -- 25
    by_cases hx : s.g "owner" ((s.cpu k).l "l") = 0 <;>
      simp [rkOwner, inCrit, rkSec, hp, upd_apply, hx]
  · rk_k hp   -- 26
  · omega   -- 27
  · omega   -- 28
  · omega   -- 29
  · omega   -- 30
  · rk_k hp   -- 31
  · rk_k hp   -- 32
  · rk_k hp   -- 33
  · rk_k hp   -- 34
  · omega   -- 35
  · omega   -- 36
  · omega   -- 37
  · omega   -- 38
  · omega   -- 39
  · omega   -- 40
  · omega   -- 41
  · omega   -- 42
  · omega   -- 43
  · omega   -- 44
  · omega   -- 45
  · omega   -- 46
  · omega   -- 47
  · omega   -- 48
  · omega   -- 49
  · omega   -- 50
  · omega   -- 51
  · rk_k hp   -- 52
  · rk_k hp   -- 53
  · rk_k hp   -- 54
  · rk_k hp   -- 55
  · step_simp hp prog_eq   -- 56
    by_cases hx : (s.cpu k).l "sv" = (s.cpu k).l "tk" <;>
      simp [rkOwner, inCrit, notice, SEC, hp, upd_apply, hx]
  · rk_k hp   -- 57
  · rk_k hp   -- 58
  · rk_k hp   -- 59
  · rk_k hp   -- 60
  · rk_k hp   -- 61
  · rk_k hp   -- 62
  · have hml := hm (Or.inl hp)   -- 63
    step_simp hp prog_eq
    simp [rkOwner, inCrit, rkSec, hp, upd_apply, hml]
  · rk_k hp   -- 64
  · rk_k hp   -- 65
  · rk_k hp   -- 66
  · rk_k hp   -- 67
  · rk_k hp   -- 68
  · rk_k hp   -- 69
  · rk_k hp   -- 70
  · rk_k hp   -- 71
  · rk_k hp   -- 72
  · rk_k hp   -- 73
  · omega   -- 74
  · omega

/-! ## The wait for a chain lock -/

/-- What CPU `c` costs a CPU waiting with ticket `tk` at chain `b`
whose owner word reads `o`: nothing unless it holds an earlier ticket;
then its rank if that ticket is being served, a whole tenure if not. -/
def costAhead (o b tk : Nat) (c : Cpu) : Nat :=
  if holding c ∧ c.l "b" = b ∧ c.l "tk" < tk then (if c.l "tk" = o then rkOwner c else CHAIN)
  else 0

theorem costAhead_le (o b tk : Nat) (c : Cpu) : costAhead o b tk c ≤ CHAIN := by
  unfold costAhead
  split
  · split
    · exact rkOwner_le c
    · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- The tenures ahead of `c` at its chain lock. -/
def wait (s : Sys n) (c : Cpu) : Nat :=
  cpuSum s.cpu (costAhead (s.g "lk_owner" (c.l "b")) (c.l "b") (c.l "tk"))

theorem wait_le (s : Sys n) (c : Cpu) : wait s c ≤ n * CHAIN :=
  cpuSum_le_mul (fun j => costAhead_le _ _ _ (s.cpu j))

/-- A spinner's wait: the spin's exit once its ticket is served, until
then the exit to come and the tenures ahead. -/
def lp (s : Sys n) (c : Cpu) : Nat :=
  if s.g "lk_owner" (c.l "b") = c.l "tk" then notice c else 6 + wait s c

theorem lp_le (s : Sys n) (c : Cpu) : lp s c ≤ 6 + n * CHAIN := by
  unfold lp
  split
  · have := (notice_le c).1; omega
  · have := wait_le s c; omega

/-- The step of another CPU does not lengthen a spinner's wait, and
shortens it if that CPU holds the ticket being served. -/
theorem lp_other (hI : Inv s) (hg : GoodPick s) (c k : Fin n) (hkc : k ≠ c) (v : Nat)
    (hh : holding (s.cpu c)) :
    lp (step prog s k v) (s.cpu c) ≤ lp s (s.cpu c) ∧
    (s.g "lk_owner" ((s.cpu c).l "b") ≠ (s.cpu c).l "tk" → holding (s.cpu k) →
      (s.cpu k).l "b" = (s.cpu c).l "b" → (s.cpu k).l "tk" = s.g "lk_owner" ((s.cpu c).l "b") →
      lp (step prog s k v) (s.cpu c) < lp s (s.cpu c)) := by
  have hother : ∀ j, j ≠ k → (step prog s k v).cpu j = s.cpu j :=
    fun j hj => step_cpu_other prog s k j v hj
  obtain ⟨hlo, hhi⟩ := (hI.lkCpu c).1 hh
  rcases lock_cases s k v with hS | hT | hSv
  · -- neither a take nor a serve
    have hterm : ∀ j, costAhead (s.g "lk_owner" ((s.cpu c).l "b")) ((s.cpu c).l "b")
        ((s.cpu c).l "tk") ((step prog s k v).cpu j) ≤
        costAhead (s.g "lk_owner" ((s.cpu c).l "b")) ((s.cpu c).l "b") ((s.cpu c).l "tk")
          (s.cpu j) := by
      intro j
      by_cases hj : j = k
      · subst hj
        unfold costAhead
        by_cases hk : holding (s.cpu j)
        · obtain ⟨e1, e2⟩ := hS.same hk
          have hk' := hS.hold.2 hk
          rw [e1, e2]
          by_cases ha : (s.cpu j).l "b" = (s.cpu c).l "b" ∧ (s.cpu j).l "tk" < (s.cpu c).l "tk"
          · simp only [hk, hk', ha, and_self, ↓reduceIte]
            split
            · rename_i ho
              exact Nat.le_of_lt (rkOwner_dec hg j v hk (by rw [ha.1, ho])
                ⟨hS.ns.2.2.1, hS.ns.2.2.2.1, hS.ns.2.2.2.2⟩)
            · exact Nat.le_refl _
          · simp only [hk, hk', ha, and_false, true_and, ↓reduceIte, Nat.le_refl]
        · have hk' : ¬ holding ((step prog s j v).cpu j) := fun h => hk (hS.hold.1 h)
          simp only [hk', false_and, ↓reduceIte, Nat.zero_le]
      · rw [hother j hj]; exact Nat.le_refl _
    unfold lp
    rw [hS.own]
    by_cases hsv : s.g "lk_owner" ((s.cpu c).l "b") = (s.cpu c).l "tk"
    · simp only [hsv, ↓reduceIte, Nat.le_refl, ne_eq, not_true_eq_false, false_implies, and_self]
    · simp only [hsv, ↓reduceIte]
      unfold wait
      rw [hS.own]
      refine ⟨Nat.add_le_add_left (cpuSum_mono hterm) 6, fun _ hk hb ht => ?_⟩
      refine Nat.add_lt_add_left (cpuSum_lt hterm k ?_) 6
      obtain ⟨e1, e2⟩ := hS.same hk
      have hk' := hS.hold.2 hk
      have hlt : s.g "lk_owner" ((s.cpu c).l "b") < (s.cpu c).l "tk" := by omega
      unfold costAhead
      rw [e1, e2]
      simp only [hk, hk', hb, ht, hlt, and_self, ↓reduceIte]
      exact rkOwner_dec hg k v hk (by rw [hb, ht]) ⟨hS.ns.2.2.1, hS.ns.2.2.2.1, hS.ns.2.2.2.2⟩
  · -- a take: the new ticket is behind every ticket held
    have hterm : ∀ j, costAhead (s.g "lk_owner" ((s.cpu c).l "b")) ((s.cpu c).l "b")
        ((s.cpu c).l "tk") ((step prog s k v).cpu j) ≤
        costAhead (s.g "lk_owner" ((s.cpu c).l "b")) ((s.cpu c).l "b") ((s.cpu c).l "tk")
          (s.cpu j) := by
      intro j
      by_cases hj : j = k
      · subst hj
        unfold costAhead
        have hna : ¬ (holding ((step prog s j v).cpu j) ∧
            ((step prog s j v).cpu j).l "b" = (s.cpu c).l "b" ∧
            ((step prog s j v).cpu j).l "tk" < (s.cpu c).l "tk") := by
          rintro ⟨-, hb, ht⟩
          rw [hT.b] at hb
          rw [hT.tk, hb] at ht
          omega
        simp only [hna, ↓reduceIte, Nat.zero_le]
      · rw [hother j hj]; exact Nat.le_refl _
    unfold lp
    rw [hT.own]
    refine ⟨?_, fun _ hk => absurd hk hT.nh⟩
    split
    · exact Nat.le_refl _
    · unfold wait
      rw [hT.own]
      exact Nat.add_le_add_left (cpuSum_mono hterm) 6
  · -- a serve
    have hkh : holding (s.cpu k) := holding_of_inCrit hSv.cr
    have htk := (hI.lkCpu k).2.2 hSv.cr
    by_cases hb : (s.cpu k).l "b" = (s.cpu c).l "b"
    · have hne : (s.cpu c).l "tk" ≠ (s.cpu k).l "tk" :=
        hI.lkTk c k (Ne.symm hkc) hh hkh hb.symm
      rw [hb] at htk
      have hlt : s.g "lk_owner" ((s.cpu c).l "b") < (s.cpu c).l "tk" := by omega
      have hnsv : s.g "lk_owner" ((s.cpu c).l "b") ≠ (s.cpu c).l "tk" := by omega
      have hkcost : costAhead (s.g "lk_owner" ((s.cpu c).l "b")) ((s.cpu c).l "b")
          ((s.cpu c).l "tk") (s.cpu k) = rkOwner (s.cpu k) := by
        unfold costAhead
        simp only [hkh, hb, htk, hlt, and_self, ↓reduceIte]
      have hkpos := rkOwner_pos (s.cpu k)
      have hge := cpuSum_ge s.cpu (costAhead (s.g "lk_owner" ((s.cpu c).l "b"))
        ((s.cpu c).l "b") ((s.cpu c).l "tk")) k
      rw [hkcost] at hge
      have hterm : ∀ j, costAhead (s.g "lk_owner" ((s.cpu c).l "b") + 1) ((s.cpu c).l "b")
          ((s.cpu c).l "tk") ((step prog s k v).cpu j) ≤
          costAhead (s.g "lk_owner" ((s.cpu c).l "b")) ((s.cpu c).l "b") ((s.cpu c).l "tk")
            (s.cpu j) := by
        intro j
        by_cases hj : j = k
        · subst hj
          unfold costAhead
          simp only [hSv.nh', false_and, ↓reduceIte, Nat.zero_le]
        · rw [hother j hj]
          unfold costAhead
          by_cases ha : holding (s.cpu j) ∧ (s.cpu j).l "b" = (s.cpu c).l "b" ∧
              (s.cpu j).l "tk" < (s.cpu c).l "tk"
          · have hjk : (s.cpu j).l "tk" ≠ (s.cpu k).l "tk" :=
              hI.lkTk j k hj ha.1 hkh (ha.2.1.trans hb.symm)
            have hjo : ¬ (s.cpu j).l "tk" = s.g "lk_owner" ((s.cpu c).l "b") := by
              rw [← htk]; exact hjk
            simp only [ha, and_self, hjo, ↓reduceIte]
            split
            · exact rkOwner_le _
            · exact Nat.le_refl _
          · simp only [ha, ↓reduceIte, Nat.le_refl]
      have hstrict : costAhead (s.g "lk_owner" ((s.cpu c).l "b") + 1) ((s.cpu c).l "b")
          ((s.cpu c).l "tk") ((step prog s k v).cpu k) <
          costAhead (s.g "lk_owner" ((s.cpu c).l "b")) ((s.cpu c).l "b") ((s.cpu c).l "tk")
            (s.cpu k) := by
        rw [hkcost]
        unfold costAhead
        simp only [hSv.nh', false_and, ↓reduceIte]
        exact hkpos
      have hlt' : lp (step prog s k v) (s.cpu c) < lp s (s.cpu c) := by
        unfold lp
        rw [hSv.own]
        simp only [hb, ↓reduceIte, hnsv]
        split
        · have := (notice_le (s.cpu c)).1
          unfold wait; omega
        · unfold wait
          rw [hSv.own]
          simp only [hb, ↓reduceIte]
          exact Nat.add_lt_add_left (cpuSum_lt hterm k hstrict) 6
      exact ⟨Nat.le_of_lt hlt', fun _ _ _ _ => hlt'⟩
    · have hown : (step prog s k v).g "lk_owner" ((s.cpu c).l "b") =
          s.g "lk_owner" ((s.cpu c).l "b") := by
        have hb' : ¬ (s.cpu c).l "b" = (s.cpu k).l "b" := fun e => hb e.symm
        rw [hSv.own]; simp only [hb', ↓reduceIte]
      have hterm : ∀ j, costAhead (s.g "lk_owner" ((s.cpu c).l "b")) ((s.cpu c).l "b")
          ((s.cpu c).l "tk") ((step prog s k v).cpu j) ≤
          costAhead (s.g "lk_owner" ((s.cpu c).l "b")) ((s.cpu c).l "b") ((s.cpu c).l "tk")
            (s.cpu j) := by
        intro j
        by_cases hj : j = k
        · subst hj
          unfold costAhead
          simp only [hSv.nh', false_and, ↓reduceIte, Nat.zero_le]
        · rw [hother j hj]; exact Nat.le_refl _
      unfold lp
      rw [hown]
      refine ⟨?_, fun _ _ hb' => absurd hb' hb⟩
      split
      · exact Nat.le_refl _
      · unfold wait
        rw [hown]
        exact Nat.add_le_add_left (cpuSum_mono hterm) 6

/-! ## The pending wake and who is on the way to it -/

/-- A releaser of `l` has popped a thread and stands at the wake's
compare-and-swap. -/
def popped (s : Sys n) (l : Nat) : Prop := ∃ c, (s.cpu c).pc = 69 ∧ (s.cpu c).l "l" = l
/-- A wake of `l` was just made: its waker is one step past the
compare-and-swap. -/
def woke (s : Sys n) (l : Nat) : Prop := ∃ c, (s.cpu c).pc = 70 ∧ (s.cpu c).l "l" = l

/-- A wake of lock `l` is pending: a thread is enrolled on `l` or
about to be, or popped and not yet woken; no pick in flight is bad;
and no wake of `l` has just been made. -/
structure Pend (s : Sys n) (l : Nat) : Prop where
  lock : 1 ≤ l
  good : GoodPick s
  owed : owes s l ∨ popped s l
  fresh : ¬ woke s l

/-- On the way to the wake of `l`: its holder, a releaser of it past
the clear, or a thread on its way to its fast path
(adaptive_live.lean's `pipe`, by CPU). -/
def cand (g : Store) (l : Nat) (c : Cpu) : Prop := c.l "l" = l ∧ (holds c ∨ rel c ∨ com g c)

/-- The bound: a wake owed on `n` CPUs, in steps of the CPUs waited
on, with `S` the holder's section. A thread on its way to the lock,
the holder's section and release, the chain lock's queue, the pop. -/
def WAKE_MAX (n S : Nat) : Nat := S + 34 + n * CHAIN

/-- A candidate's rank: its own steps to the wake's compare-and-swap,
each wait ahead of it at its worst, and the wait it is in. -/
def rk (S : Nat) (s : Sys n) (c : Cpu) : Nat :=
  if c.pc = 69 then 1
  else if c.pc = 68 then 2
  else if c.pc = 67 then 3
  else if c.pc = 63 then 4
  else if c.pc = 66 then 5
  else if c.pc = 65 then 6
  else if c.pc = 64 then 7
  else if c.pc = 62 then 5
  else if c.pc = 61 then 6
  else if c.pc = 58 then 7
  else if c.pc = 57 then 8
  else if 52 ≤ c.pc ∧ c.pc ≤ 56 then 8 + lp s c
  else if 49 ≤ c.pc ∧ c.pc ≤ 51 then 66 - c.pc + n * CHAIN
  else if c.pc = 46 then 18 + n * CHAIN
  else if c.pc = 45 then 19 + n * CHAIN
  else if c.pc = 44 then 20 + n * CHAIN
  else if c.pc = 43 then S + 20 + n * CHAIN
  else if c.pc = 10 then S + 21 + n * CHAIN
  else if c.pc = 9 then S + 22 + n * CHAIN
  else if 26 ≤ c.pc ∧ c.pc ≤ 29 then S + 50 - c.pc + n * CHAIN
  else if c.pc = 8 then S + 25 + n * CHAIN
  else if c.pc = 7 then S + 26 + n * CHAIN
  else if c.pc = 42 then S + 27 + n * CHAIN
  else if c.pc = 41 then S + 28 + n * CHAIN
  else if c.pc = 37 then (if c.l "st2" = 0 then S + 33 + n * CHAIN else S + 29 + n * CHAIN)
  else if c.pc = 40 then (if c.l "st2" = 0 then S + 34 + n * CHAIN else S + 30 + n * CHAIN)
  else if c.pc = 39 then S + 31 + n * CHAIN
  else if c.pc = 38 then S + 32 + n * CHAIN
  else S + 30 + n * CHAIN

/-- A candidate's rank is positive and within the bound. -/
theorem rk_bd (S : Nat) (s : Sys n) {l : Nat} {c : Cpu} (h : cand s.g l c) :
    0 < rk S s c ∧ rk S s c ≤ WAKE_MAX n S := by
  have hlp := lp_le s c
  obtain ⟨-, h⟩ := h
  unfold holds rel com at h
  unfold WAKE_MAX
  pc_cases c.pc : 77 with hp <;>
    first
    | omega
    | (simp [rk, hp] <;> omega)
    | (simp [rk, hp]; split <;> omega)

/-- A holder's rank. -/
theorem rk_holds (S : Nat) (s : Sys n) {c : Cpu} (h : holds c) :
    rk S s c ≤ S + 24 + n * CHAIN := by
  unfold holds at h
  pc_cases c.pc : 77 with hp <;> first | omega | (simp [rk, hp] <;> omega)

/-- Only a spinner's rank reads memory. -/
theorem rk_out (S : Nat) (s s' : Sys n) {c : Cpu} (h : ¬ (52 ≤ c.pc ∧ c.pc ≤ 56)) :
    rk S s' c = rk S s c := by
  unfold rk; simp only [h, ↓reduceIte]

/-- A candidate that waits for a chain lock is a releaser in its
spin. -/
theorem cand_spin (hI : Inv s) {l : Nat} {c : Fin n} (hc : cand s.g l (s.cpu c))
    (hh : holding (s.cpu c))
    (hu : s.g "lk_owner" ((s.cpu c).l "b") ≠ (s.cpu c).l "tk") :
    52 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 56 := by
  have hcr : ¬ inCrit (s.cpu c) := fun h => hu ((hI.lkCpu c).2.2 h).symm
  obtain ⟨-, h⟩ := hc
  unfold holding at hh
  unfold inCrit at hcr
  unfold holds rel com at h
  omega

/-- A lock that owes a wake has its flag set. -/
theorem owes_flag (hI : Inv s) {l : Nat} (hl : 1 ≤ l) (ho : owes s l) : s.g "waiters" l = 1 := by
  rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
  · have := hI.flagCovers τ (by omega); rw [hτ] at this; exact this
  · have := (hI.cpu c).flagSet (by unfold ent at hc; unfold flagPinned; omega)
    rw [hlc] at this; exact this

/-- A releaser that reads the count as zero owes no wake. -/
theorem cnt_zero_owes (hI : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 58)
    (hcnt : (s.cpu k).l "cnt" = 0) : ¬ owes s ((s.cpu k).l "l") := by
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hl := (hI.cpu k).lRange (by omega)
  have hm := (hI.cpu k).cntOK (by omega)
  rintro (⟨τ, hτ⟩ | ⟨c', hc', hlc⟩)
  · have hτn : 1 ≤ τ ∧ τ ≤ n := by
      refine Classical.byContradiction fun hx => ?_
      have := hI.ontsDead τ (by omega); omega
    have hpos := countEnr_pos hτ NTHREADS hτn.1 (by have := hI.small; omega)
    have hidle := hI.cntIdle _ hl (fun c2 ⟨hw, hlc⟩ => by
      have : c2 = k := hI.sameLock c2 k (by unfold window at hw; unfold inCrit; omega) hkc hlc
      subst this; unfold window at hw; omega)
    omega
  · have : c' = k := hI.sameLock c' k (by unfold ent at hc'; unfold inCrit; omega) hkc hlc
    subst this; unfold ent at hc'; omega

/-- The compare-and-swap at pc 69 is the wake. -/
theorem woke_after (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 69) :
    woke (step prog s k v) ((s.cpu k).l "l") := by
  refine ⟨k, ?_, ?_⟩
  · step_simp hp prog_eq; simp
  · step_simp hp prog_eq; simp [upd_apply]

/-! ## A candidate's own steps -/

set_option hygiene false in
/-- One pc of `own_step` that no candidate is at. -/
macro "oc_no " hp:ident : tactic => `(tactic| (exfalso; simp [holds, rel, com, $hp:ident] at hrole; done))

set_option hygiene false in
/-- One pc of `own_step`: the candidate is a candidate still, at a
lower rank. -/
macro "oc_k " hp:ident : tactic => `(tactic| (
  clear hI hH hg ho hsv
  (try simp [holds, rel, com, $hp:ident] at hrole)
  step_simp $hp prog_eq
  first
  | (refine ⟨k, ?_, ?_⟩ <;>
       simp [cand, holds, rel, com, rk, lp, notice, CHAIN, WAKING, $hp:ident, upd_apply, *] <;> omega)
  | (split <;> rename_i hc <;> simp at hc <;> refine ⟨k, ?_, ?_⟩ <;>
       simp [cand, holds, rel, com, rk, lp, notice, CHAIN, WAKING, $hp:ident, upd_apply, *] <;> omega)))

set_option maxHeartbeats 4000000 in
/-- A candidate that waits on nobody lowers the least rank by its
step: it is a candidate still at a lower rank, or it found the lock
held and the holder is one. -/
theorem own_step {S : Nat} (hI : Inv s) (hH : Held s) (hS : 0 < S) {l : Nat} (k : Fin n) (v : Nat)
    (hl1 : 1 ≤ l) (hg : GoodPick s) (ho : owes s l ∨ popped s l) (h69 : (s.cpu k).pc ≠ 69)
    (hc : cand s.g l (s.cpu k))
    (hsv : holding (s.cpu k) → s.g "lk_owner" ((s.cpu k).l "b") = (s.cpu k).l "tk") :
    ∃ c', cand (step prog s k v).g l ((step prog s k v).cpu c') ∧
      rk S (step prog s k v) ((step prog s k v).cpu c') < rk S s (s.cpu k) := by
  obtain ⟨hl, hrole⟩ := hc
  pc_cases (s.cpu k).pc : 77 with hp
  · oc_no hp   -- 0
  · oc_no hp   -- 1
  · oc_no hp   -- 2
  · oc_no hp   -- 3
  · oc_no hp   -- 4
  · oc_no hp   -- 5
  · oc_no hp   -- 6
  · oc_k hp   -- 7
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0   -- 8
    · clear hI hH hg ho hsv
      step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine ⟨k, ?_, ?_⟩ <;> simp [cand, holds, rk, CHAIN, hp, upd_apply, hl, h0] <;> omega
    · -- the lock is held: its holder is on the way
      obtain ⟨c2, hc2, hcl2⟩ := hH _ h0
      have hne : c2 ≠ k := by intro e; subst e; simp [holds, hp] at hc2
      refine ⟨c2, ?_, ?_⟩
      · rw [step_cpu_other prog s k c2 v hne]; exact ⟨hcl2.trans hl, Or.inl hc2⟩
      · rw [step_cpu_other prog s k c2 v hne]
        refine Nat.lt_of_le_of_lt (rk_holds S _ hc2) ?_
        simp [rk, hp]
  · oc_k hp   -- 9
  · oc_k hp   -- 10
  · oc_no hp   -- 11
  · oc_no hp   -- 12
  · oc_no hp   -- 13
  · oc_no hp   -- 14
  · oc_no hp   -- 15
  · oc_no hp   -- 16
  · oc_no hp   -- 17
  · oc_no hp   -- 18
  · oc_no hp   -- 19
  · oc_no hp   -- 20
  · oc_no hp   -- 21
  · oc_no hp   -- 22
  · oc_no hp   -- 23
  · oc_no hp   -- 24
  · oc_no hp   -- 25
  · oc_k hp   -- 26
  · oc_k hp   -- 27
  · oc_k hp   -- 28
  · oc_k hp   -- 29
  · oc_no hp   -- 30
  · oc_no hp   -- 31
  · oc_no hp   -- 32
  · oc_no hp   -- 33
  · oc_no hp   -- 34
  · oc_no hp   -- 35
  · have hself := (hI.cpu k).self (by omega)   -- 36
    oc_k hp
  · oc_k hp   -- 37
  · oc_k hp   -- 38
  · have hself := (hI.cpu k).self (by omega)   -- 39
    oc_k hp
  · clear hI hH hg ho hsv   -- 40
    simp [holds, rel, com, hp] at hrole
    step_simp hp prog_eq
    by_cases hx : (s.cpu k).l "st2" = 0 <;> refine ⟨k, ?_, ?_⟩ <;>
      simp [cand, holds, rel, com, rk, hp, upd_apply, hl, hx, hrole]
  · have hself := (hI.cpu k).self (by omega)   -- 41
    oc_k hp
  · oc_k hp   -- 42
  · oc_k hp   -- 43
  · oc_k hp   -- 44
  · by_cases hw : s.g "waiters" ((s.cpu k).l "l") = 0   -- 45
    · -- the flag reads 0: nothing is owed, so a thread was popped
      have hno : ¬ owes s l := fun ho => by
        have := owes_flag hI hl1 ho; rw [← hl] at this; omega
      obtain ⟨c2, hp2, hl2⟩ := ho.resolve_left hno
      have hne : c2 ≠ k := by intro e; subst e; omega
      refine ⟨c2, ?_, ?_⟩
      · rw [step_cpu_other prog s k c2 v hne]; exact ⟨hl2, Or.inr (Or.inl (by unfold rel; omega))⟩
      · rw [step_cpu_other prog s k c2 v hne]
        simp [rk, hp, hp2] <;> omega
    · clear hI hH hg ho hsv
      rw [hl] at hw
      step_simp hp prog_eq
      refine ⟨k, ?_, ?_⟩ <;> simp [cand, rel, rk, CHAIN, hp, upd_apply, hl, hw]
  · oc_k hp   -- 46
  · oc_no hp   -- 47
  · oc_no hp   -- 48
  · oc_k hp   -- 49
  · oc_k hp   -- 50
  · have hw := lp_le (step prog s k v) ((step prog s k v).cpu k)   -- 51
    have hpc : ((step prog s k v).cpu k).pc = 52 := by step_simp hp prog_eq; simp
    have hl' : ((step prog s k v).cpu k).l "l" = l := by
      step_simp hp prog_eq; simp [upd_apply, hl]
    refine ⟨k, ⟨hl', Or.inr (Or.inl (by unfold rel; omega))⟩, ?_⟩
    have e1 : rk S (step prog s k v) ((step prog s k v).cpu k) =
        8 + lp (step prog s k v) ((step prog s k v).cpu k) := by simp [rk, hpc]
    have e2 : rk S s (s.cpu k) = 15 + n * CHAIN := by simp [rk, hp]
    omega
  · have hs := hsv (by simp [holding, hp])   -- 52
    oc_k hp
  · have hs := hsv (by simp [holding, hp])   -- 53
    oc_k hp
  · have hs := hsv (by simp [holding, hp])   -- 54
    oc_k hp
  · have hs := hsv (by simp [holding, hp])   -- 55
    oc_k hp
  · have hs := hsv (by simp [holding, hp])   -- 56
    clear hI hH hg ho hsv
    step_simp hp prog_eq
    by_cases hx : (s.cpu k).l "sv" = (s.cpu k).l "tk" <;> refine ⟨k, ?_, ?_⟩ <;>
      simp [cand, rel, rk, lp, notice, hp, upd_apply, hl, hs, hx]
  · oc_k hp   -- 57
  · by_cases hcnt : (s.cpu k).l "cnt" = 0   -- 58
    · -- a count of zero with a wake pending: neither owed nor popped
      exfalso
      rcases ho with ho | ⟨c2, hp2, hl2⟩
      · exact cnt_zero_owes hI k hp hcnt (hl ▸ ho)
      · have : c2 = k := hI.sameLock c2 k (by unfold inCrit; omega) (by unfold inCrit; omega)
          (hl2.trans hl.symm)
        subst this; omega
    · clear hI hH hg ho hsv
      step_simp hp prog_eq
      refine ⟨k, ?_, ?_⟩ <;> simp [cand, rel, rk, CHAIN, hp, upd_apply, hl, hcnt]
  · oc_no hp   -- 59
  · oc_no hp   -- 60
  · oc_k hp   -- 61
  · oc_k hp   -- 62
  · have hml := (hg k).2 (Or.inl hp)   -- 63
    clear hI hH hg ho hsv
    step_simp hp prog_eq
    refine ⟨k, ?_, ?_⟩ <;> simp [cand, rel, rk, CHAIN, hp, upd_apply, hl, hml]
  · oc_k hp   -- 64
  · oc_k hp   -- 65
  · oc_k hp   -- 66
  · oc_k hp   -- 67
  · oc_k hp   -- 68
  · exact absurd hp h69   -- 69: the wake
  · oc_no hp   -- 70
  · oc_no hp   -- 71
  · oc_no hp   -- 72
  · oc_no hp   -- 73
  · oc_no hp   -- 74
  · oc_no hp   -- 75
  · oc_no hp   -- 76
  · exfalso; have := (hI.cpu k).pcMax; omega

/-! ## A spinner's own steps -/

theorem rk_spin (S : Nat) (s : Sys n) {c : Cpu} (h : 52 ≤ c.pc ∧ c.pc ≤ 56) :
    rk S s c = 8 + lp s c := by
  obtain ⟨h1, h2⟩ := h
  pc_cases c.pc : 52 .. 57 with hp <;> first | omega | simp [rk, hp]

/-- A CPU's own tenure costs its own wait nothing. -/
theorem wait_upd {k : Fin n} {c' : Cpu} {g' : Store}
    (hg : g' "lk_owner" ((s.cpu k).l "b") = s.g "lk_owner" ((s.cpu k).l "b"))
    (hb : c'.l "b" = (s.cpu k).l "b") (htk : c'.l "tk" = (s.cpu k).l "tk") :
    wait { s with g := g', cpu := upd s.cpu k c' } c' = wait s (s.cpu k) := by
  unfold wait
  simp only [hb, htk, hg]
  have h := cpuSum_upd s.cpu k c' (costAhead (s.g "lk_owner" ((s.cpu k).l "b"))
    ((s.cpu k).l "b") ((s.cpu k).l "tk"))
  have z1 : costAhead (s.g "lk_owner" ((s.cpu k).l "b")) ((s.cpu k).l "b") ((s.cpu k).l "tk")
      (s.cpu k) = 0 := by unfold costAhead; simp
  have z2 : costAhead (s.g "lk_owner" ((s.cpu k).l "b")) ((s.cpu k).l "b") ((s.cpu k).l "tk")
      c' = 0 := by unfold costAhead; simp [htk]
  omega

set_option hygiene false in
macro "sp_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine ⟨by simp [upd_apply, hl], by simp [rel], ?_⟩
  rw [rk_spin S _ (by simp), rk_spin S s (by omega)]
  unfold lp
  simp only [upd_same, upd_apply, String.reduceEq, ↓reduceIte, hu]
  exact congrArg (fun x => 8 + (6 + x)) (wait_upd rfl (by simp [upd_apply]) (by simp [upd_apply]))))

/-- A releaser spinning behind an earlier ticket stays a candidate at
the same rank: its steps there are not the awaited ones. -/
theorem spin_step {S : Nat} (hI : Inv s) {l : Nat} (k : Fin n) (v : Nat)
    (hpc : 52 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 56)
    (hu : s.g "lk_owner" ((s.cpu k).l "b") ≠ (s.cpu k).l "tk") (hl : (s.cpu k).l "l" = l) :
    ((step prog s k v).cpu k).l "l" = l ∧ rel ((step prog s k v).cpu k) ∧
    rk S (step prog s k v) ((step prog s k v).cpu k) = rk S s (s.cpu k) := by
  have hfr := (hI.lkCpu k).2.1
  have hho := (hI.lkCpu k).1 (by unfold holding; omega)
  pc_cases (s.cpu k).pc : 52 .. 57 with hp
  · omega
  · sp_k hp   -- 52
  · have hne : (s.cpu k).l "sv" ≠ (s.cpu k).l "tk" := by   -- 53
      have := hfr (by unfold freshSv; omega); omega
    step_simp hp prog_eq
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    refine ⟨by simp [hl], by simp [rel], ?_⟩
    rw [rk_spin S _ (by simp), rk_spin S s (by omega)]
    unfold lp
    simp only [upd_same, ↓reduceIte, hu]
    exact congrArg (fun x => 8 + (6 + x)) (wait_upd rfl rfl rfl)
  · sp_k hp   -- 54
  · sp_k hp   -- 55
  · sp_k hp   -- 56
  · omega

/-! ## Every candidate, every step -/

/-- Whom candidate `c` waits on: the holder of the ticket being served
while `c` spins behind it, otherwise `c` itself. -/
def aw (s : Sys n) (c k : Fin n) : Prop :=
  if holding (s.cpu c) ∧ s.g "lk_owner" ((s.cpu c).l "b") ≠ (s.cpu c).l "tk" then
    holding (s.cpu k) ∧ (s.cpu k).l "b" = (s.cpu c).l "b" ∧
      (s.cpu k).l "tk" = s.g "lk_owner" ((s.cpu c).l "b")
  else k = c

/-- No step leaves a candidate without one at its rank or below, and a
step of the CPU it waits on leaves one strictly below. -/
theorem cand_step {S : Nat} (hI : Inv s) (hH : Held s) (hS : 0 < S) {l : Nat} (k : Fin n)
    (v : Nat) (hP : Pend s l) (hP' : Pend (step prog s k v) l) (c : Fin n)
    (hc : cand s.g l (s.cpu c)) :
    ∃ c', cand (step prog s k v).g l ((step prog s k v).cpu c') ∧
      rk S (step prog s k v) ((step prog s k v).cpu c') ≤ rk S s (s.cpu c) ∧
      (aw s c k → rk S (step prog s k v) ((step prog s k v).cpu c') < rk S s (s.cpu c)) := by
  by_cases hkc : k = c
  · subst hkc
    by_cases hu : holding (s.cpu k) ∧ s.g "lk_owner" ((s.cpu k).l "b") ≠ (s.cpu k).l "tk"
    · obtain ⟨h1, h1', h2⟩ := spin_step (S := S) hI k v (cand_spin hI hc hu.1 hu.2) hu.2 hc.1
      refine ⟨k, ⟨h1, Or.inr (Or.inl h1')⟩, Nat.le_of_eq h2, fun ha => ?_⟩
      unfold aw at ha
      simp only [hu, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at ha
      exact absurd ha.2.2.symm hu.2
    · have h69 : (s.cpu k).pc ≠ 69 := fun hp =>
        hP'.fresh (hc.1 ▸ woke_after k v hp)
      obtain ⟨c', h1, h2⟩ := own_step hI hH hS k v hP.lock hP.good hP.owed h69 hc
        (fun hh => Classical.byContradiction fun hne => hu ⟨hh, hne⟩)
      exact ⟨c', h1, Nat.le_of_lt h2, fun _ => h2⟩
  · have e := step_cpu_other prog s k c v (Ne.symm hkc)
    have hid : (s.cpu c).id + 1 ≠ (s.cpu k).id + 1 := by
      rw [hI.ids c, hI.ids k]; intro h; exact hkc (Fin.ext (by omega))
    have hc' : cand (step prog s k v).g l ((step prog s k v).cpu c) := by
      rw [e]
      obtain ⟨hl, hr⟩ := hc
      refine ⟨hl, ?_⟩
      rcases hr with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ?_)
        rcases h with h | h | h | h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, waking_step hI k v _ hid h3⟩)))
    refine ⟨c, hc', ?_⟩
    rw [e]
    by_cases hsp : 52 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 56
    · have hh : holding (s.cpu c) := by unfold holding; omega
      obtain ⟨hle, hlt⟩ := lp_other hI hP.good c k hkc v hh
      rw [rk_spin S _ hsp, rk_spin S s hsp]
      refine ⟨by omega, fun ha => ?_⟩
      unfold aw at ha
      split at ha
      · rename_i hu
        obtain ⟨a1, a2, a3⟩ := ha
        have := hlt hu.2 a1 a2 a3
        omega
      · exact absurd ha hkc
    · rw [rk_out S s _ hsp]
      refine ⟨Nat.le_refl _, fun ha => ?_⟩
      unfold aw at ha
      split at ha
      · rename_i hu; exact absurd (cand_spin hI hc hu.1 hu.2) hsp
      · exact absurd ha hkc

/-! ## What holds of every state -/

/-- adaptive.lean's invariant, adaptive_live.lean's, and this
module's two. Everything below is proved of every state these admit,
reached from the initial state or not. -/
structure Sound (s : Sys n) : Prop where
  inv : Inv s
  live : Live s
  held : Held s
  tick : Tickets s

theorem sound_step (h : Sound s) (k : Fin n) (v : Nat) : Sound (step prog s k v) :=
  ⟨inv_step s k v h.inv, live_step h.inv h.live k v, held_step h.held k v,
    tickets_step h.inv h.tick k v⟩

theorem sound_init (hn : n ≤ NTHREADS) : Sound (init n) :=
  ⟨inv_init hn, live_init n, held_init n, tickets_init n⟩

theorem sound_reach {s0 : Sys n} (h0 : Sound s0) (h : Reach prog s0 s) : Sound s := by
  induction h with
  | refl => exact h0
  | next i v _ ih => exact sound_step ih i v

/-- While a wake is pending, someone is on the way to it. -/
theorem cand_exists (hs : Sound s) {l : Nat} (hP : Pend s l) : ∃ c, cand s.g l (s.cpu c) := by
  rcases hP.owed with ho | ⟨c, hp, hl⟩
  · rcases hs.live.cov l hP.lock ho with h | ⟨c, hc, hl⟩ | ⟨c, hc, hl⟩
    · obtain ⟨c, hc, hl⟩ := hs.held l h
      exact ⟨c, hl, Or.inl hc⟩
    · exact ⟨c, hl, Or.inr (Or.inl hc)⟩
    · exact ⟨c, hl, Or.inr (Or.inr hc)⟩
  · exact ⟨c, hl, Or.inr (Or.inl (by unfold rel; omega))⟩

/-! ## The ranking -/

/-- The ranking of the wake of `l`: some candidate's rank is within
`m`. -/
def Meas (S l : Nat) (s : Sys n) (m : Nat) : Prop :=
  ∃ c, cand s.g l (s.cpu c) ∧ rk S s (s.cpu c) ≤ m

/-- The CPUs awaited for the wake of `l`: whom a candidate of least
rank waits on. -/
def Aw (S l : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ∃ c, cand s.g l (s.cpu c) ∧
    (∀ c', cand s.g l (s.cpu c') → rk S s (s.cpu c) ≤ rk S s (s.cpu c')) ∧ aw s c k

theorem ranked {S : Nat} {s0 : Sys n} (h0 : Sound s0) (hS : 0 < S) (l : Nat) :
    Ranked prog s0 (fun s => Pend s l) (Aw S l) (Meas S l) where
  pos := by
    intro s m _ _ hm
    obtain ⟨c, hc, hle⟩ := hm
    exact Nat.lt_of_lt_of_le (rk_bd S s hc).1 hle
  step := by
    intro s m k v hr hP hm hP'
    obtain ⟨c, hc, hle⟩ := hm
    have hs := sound_reach h0 hr
    by_cases ha : Aw S l s k
    · obtain ⟨c0, hc0, hmin, haw⟩ := ha
      obtain ⟨c', h1, -, h3⟩ := cand_step hs.inv hs.held hS k v hP hP' c0 hc0
      have := h3 haw
      have := hmin c hc
      exact ⟨_, ⟨c', h1, Nat.le_refl _⟩, by omega, fun _ => by omega⟩
    · obtain ⟨c', h1, h2, -⟩ := cand_step hs.inv hs.held hS k v hP hP' c hc
      exact ⟨_, ⟨c', h1, Nat.le_refl _⟩, by omega, fun h => absurd h ha⟩

/-! ## The theorems -/

/-- **A wake owed is made within a bound.** From any state the
invariants admit, while a wake of lock `l` is pending the CPUs awaited
for it take at most `WAKE_MAX n S` steps between them: a thread on
its way to the lock, the holder through its section and its release,
the holders of the chain lock's tickets ahead of the releaser, and
the releaser through its pop. `S` is the holder's section, the
client's; the test's is one label. -/
theorem wake_bounded_from {S : Nat} {s0 s : Sys n} (h0 : Sound s0) (hS : 0 < S) (l : Nat)
    {σ : Trace n} {c : Nat} (hr : Reach prog s0 s)
    (ha : Awaited prog (fun s => Pend s l) (Aw S l) s σ c) : c ≤ WAKE_MAX n S := by
  by_cases hP : Pend s l
  · obtain ⟨c0, hc0⟩ := cand_exists (sound_reach h0 hr) hP
    exact (ranked h0 hS l).bound hr ⟨c0, hc0, (rk_bd S s hc0).2⟩ ha
  · have := ha.zero_of_done hP; omega

/-- The same of the states adaptive.lean's test reaches. -/
theorem wake_bounded {S : Nat} (hn : n ≤ NTHREADS) (hS : 0 < S) (l : Nat) {s : Sys n}
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => Pend s l) (Aw S l) s σ c) : c ≤ WAKE_MAX n S :=
  wake_bounded_from (sound_init hn) hS l hr ha

theorem least_cand (S l : Nat) (s : Sys n) (h : ∃ c, cand s.g l (s.cpu c)) :
    ∃ c, cand s.g l (s.cpu c) ∧
      ∀ c', cand s.g l (s.cpu c') → rk S s (s.cpu c) ≤ rk S s (s.cpu c') := by
  have key : ∀ m, ∀ c, cand s.g l (s.cpu c) → rk S s (s.cpu c) = m →
      ∃ c0, cand s.g l (s.cpu c0) ∧
        ∀ c', cand s.g l (s.cpu c') → rk S s (s.cpu c0) ≤ rk S s (s.cpu c') := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro c hc hm
      by_cases hmin : ∀ c', cand s.g l (s.cpu c') → rk S s (s.cpu c) ≤ rk S s (s.cpu c')
      · exact ⟨c, hc, hmin⟩
      · have : ∃ c', cand s.g l (s.cpu c') ∧ rk S s (s.cpu c') < rk S s (s.cpu c) :=
          Classical.byContradiction fun hne => hmin fun c' hc' =>
            Nat.le_of_not_lt fun h => hne ⟨c', hc', h⟩
        obtain ⟨c', hc', hlt⟩ := this
        exact ih _ (by omega) c' hc' rfl
  obtain ⟨c, hc⟩ := h
  exact key _ c hc rfl

/-- **Someone is awaited.** While a wake is pending some CPU's steps
are the ones counted: a candidate of least rank, or the holder of the
chain lock's ticket it spins behind, who exists (`Tickets`). The bound
is not met by everyone standing still. -/
theorem awaited_some {S : Nat} (hs : Sound s) {l : Nat} (hP : Pend s l) : ∃ k, Aw S l s k := by
  obtain ⟨c, hc, hmin⟩ := least_cand S l s (cand_exists hs hP)
  by_cases hu : holding (s.cpu c) ∧ s.g "lk_owner" ((s.cpu c).l "b") ≠ (s.cpu c).l "tk"
  · obtain ⟨hlo, hhi⟩ := (hs.inv.lkCpu c).1 hu.1
    obtain ⟨k, hk, hb, ht⟩ := hs.tick ((s.cpu c).l "b") (s.g "lk_owner" ((s.cpu c).l "b"))
      (Nat.le_refl _) (by omega)
    refine ⟨k, c, hc, hmin, ?_⟩
    unfold aw
    simp only [hu, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact ⟨hk, hb, ht⟩
  · refine ⟨c, c, hc, hmin, ?_⟩
    unfold aw
    simp only [hu, ↓reduceIte]

/-! ## How the wait ends

`Pend` is a predicate of the state, so that it ends is a statement
about a step: with the picks good, only the wake's compare-and-swap
ends it. -/

theorem owes_keep {k : Fin n} {c' : Cpu} {g' : Store} {l : Nat}
    (honts : ∀ τ, s.g "onts" τ = l → g' "onts" τ = l)
    (hent : ent (s.cpu k) → (s.cpu k).l "l" = l → (ent c' ∧ c'.l "l" = l) ∨ ∃ τ, g' "onts" τ = l)
    (h : owes s l) : owes { s with g := g', cpu := upd s.cpu k c' } l := by
  rcases h with ⟨τ, hτ⟩ | ⟨c, hc, hl⟩
  · exact Or.inl ⟨τ, honts τ hτ⟩
  · by_cases hck : c = k
    · subst hck
      rcases hent hc hl with h | h
      · exact Or.inr ⟨c, by simpa [upd_apply] using h⟩
      · exact Or.inl h
    · exact Or.inr ⟨c, by simpa [upd_apply, hck] using And.intro hc hl⟩

set_option hygiene false in
/-- One pc of `owes_fwd`, after `step_simp`: no enrolment word of `l`
is cleared and a thread about to enrol still is. -/
macro "of_fin " hp:ident : tactic => `(tactic| (
  refine Or.inl (owes_keep (fun τ h => by first | exact h | simpa [Store.set_def] using h)
    (fun he e => ?_) ho)
  first
  | (exfalso; simp [ent, $hp:ident] at he; done)
  | (left; simp [ent, $hp:ident, upd_apply] at he ⊢; simp_all; done)))

set_option hygiene false in
macro "of_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  (try split) <;> of_fin $hp))

set_option maxHeartbeats 4000000 in
/-- A wake owed stays owed until a thread is popped for it. -/
theorem owes_fwd (hI : Inv s) {l : Nat} (hl : 1 ≤ l) (k : Fin n) (v : Nat) (ho : owes s l) :
    owes (step prog s k v) l ∨ popped (step prog s k v) l := by
  pc_cases (s.cpu k).pc : 77 with hp
  · of_k hp   -- 0
  · of_k hp   -- 1
  · of_k hp   -- 2
  · of_k hp   -- 3
  · of_k hp   -- 4
  · of_k hp   -- 5
  · of_k hp   -- 6
  · of_k hp   -- 7
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;>   -- 8
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      of_fin hp
  · of_k hp   -- 9
  · of_k hp   -- 10
  · of_k hp   -- 11
  · of_k hp   -- 12
  · of_k hp   -- 13
  · of_k hp   -- 14
  · of_k hp   -- 15
  · of_k hp   -- 16
  · of_k hp   -- 17
  · of_k hp   -- 18
  · of_k hp   -- 19
  · of_k hp   -- 20
  · of_k hp   -- 21
  · of_k hp   -- 22
  · of_k hp   -- 23
  · of_k hp   -- 24
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;>   -- 25
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      of_fin hp
  · of_k hp   -- 26
  · of_k hp   -- 27
  · of_k hp   -- 28
  · of_k hp   -- 29
  · of_k hp   -- 30
  · have hself := (hI.cpu k).self (by omega)   -- 31: the enrolment
    have hclean := (hI.cpu k).ontsClean (by omega)
    step_simp hp prog_eq
    refine Or.inl (owes_keep (fun τ h => ?_) (fun _ e => Or.inr ⟨(s.cpu k).l "self", ?_⟩) ho)
    · by_cases e : τ = (s.cpu k).l "self"
      · rw [e, hself, hclean] at h; omega
      · simpa [Store.set_def, e] using h
    · simp [Store.set_def, e]
  · of_k hp   -- 32
  · of_k hp   -- 33
  · of_k hp   -- 34
  · of_k hp   -- 35
  · of_k hp   -- 36
  · of_k hp   -- 37
  · of_k hp   -- 38
  · of_k hp   -- 39
  · of_k hp   -- 40
  · of_k hp   -- 41
  · of_k hp   -- 42
  · of_k hp   -- 43
  · of_k hp   -- 44
  · of_k hp   -- 45
  · of_k hp   -- 46
  · of_k hp   -- 47
  · of_k hp   -- 48
  · of_k hp   -- 49
  · of_k hp   -- 50
  · of_k hp   -- 51
  · of_k hp   -- 52
  · of_k hp   -- 53
  · of_k hp   -- 54
  · of_k hp   -- 55
  · of_k hp   -- 56
  · of_k hp   -- 57
  · of_k hp   -- 58
  · of_k hp   -- 59
  · of_k hp   -- 60
  · of_k hp   -- 61
  · of_k hp   -- 62
  · of_k hp   -- 63
  · of_k hp   -- 64
  · of_k hp   -- 65
  · of_k hp   -- 66
  · of_k hp   -- 67
  · have hfound := (hI.cpu k).found (by omega)   -- 68: the pop
    by_cases e : (s.cpu k).l "l" = l
    · refine Or.inr ⟨k, ?_, ?_⟩
      · step_simp hp prog_eq; simp
      · step_simp hp prog_eq; simp [upd_apply, e]
    · step_simp hp prog_eq
      refine Or.inl (owes_keep (fun τ h => ?_) (fun he _ => by simp [ent, hp] at he) ho)
      by_cases e2 : τ = (s.cpu k).l "t"
      · rw [e2, hfound] at h; exact absurd h e
      · simpa [Store.set_def, e2] using h
  · by_cases h0 : s.g "state" ((s.cpu k).l "t") = 0 <;>   -- 69
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      of_fin hp
  · of_k hp   -- 70
  · of_k hp   -- 71
  · of_k hp   -- 72
  · of_k hp   -- 73
  · of_k hp   -- 74
  · of_k hp   -- 75
  · of_k hp   -- 76
  · have hh : owes s l ∨ popped s l := Or.inl ho
    step_halted prog prog_eq hh (s.cpu k).pc

set_option hygiene false in
macro "t70_k " hp:ident : tactic => `(tactic| (
  revert h
  step_simp $hp prog_eq
  first
  | (simp [upd_apply, $hp:ident]; done)
  | (split <;> simp)))

set_option maxHeartbeats 4000000 in
/-- Pc 70 is entered from the wake's compare-and-swap alone. -/
theorem to70 (k : Fin n) (v : Nat) (h : ((step prog s k v).cpu k).pc = 70) :
    (s.cpu k).pc = 69 ∧ ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" := by
  pc_cases (s.cpu k).pc : 77 with hp
  · t70_k hp   -- 0
  · t70_k hp   -- 1
  · t70_k hp   -- 2
  · t70_k hp   -- 3
  · t70_k hp   -- 4
  · t70_k hp   -- 5
  · t70_k hp   -- 6
  · t70_k hp   -- 7
  · t70_k hp   -- 8
  · t70_k hp   -- 9
  · t70_k hp   -- 10
  · t70_k hp   -- 11
  · t70_k hp   -- 12
  · t70_k hp   -- 13
  · t70_k hp   -- 14
  · t70_k hp   -- 15
  · t70_k hp   -- 16
  · t70_k hp   -- 17
  · t70_k hp   -- 18
  · t70_k hp   -- 19
  · t70_k hp   -- 20
  · t70_k hp   -- 21
  · t70_k hp   -- 22
  · t70_k hp   -- 23
  · t70_k hp   -- 24
  · t70_k hp   -- 25
  · t70_k hp   -- 26
  · t70_k hp   -- 27
  · t70_k hp   -- 28
  · t70_k hp   -- 29
  · t70_k hp   -- 30
  · t70_k hp   -- 31
  · t70_k hp   -- 32
  · t70_k hp   -- 33
  · t70_k hp   -- 34
  · t70_k hp   -- 35
  · t70_k hp   -- 36
  · t70_k hp   -- 37
  · t70_k hp   -- 38
  · t70_k hp   -- 39
  · t70_k hp   -- 40
  · t70_k hp   -- 41
  · t70_k hp   -- 42
  · t70_k hp   -- 43
  · t70_k hp   -- 44
  · t70_k hp   -- 45
  · t70_k hp   -- 46
  · t70_k hp   -- 47
  · t70_k hp   -- 48
  · t70_k hp   -- 49
  · t70_k hp   -- 50
  · t70_k hp   -- 51
  · t70_k hp   -- 52
  · t70_k hp   -- 53
  · t70_k hp   -- 54
  · t70_k hp   -- 55
  · t70_k hp   -- 56
  · t70_k hp   -- 57
  · t70_k hp   -- 58
  · t70_k hp   -- 59
  · t70_k hp   -- 60
  · t70_k hp   -- 61
  · t70_k hp   -- 62
  · t70_k hp   -- 63
  · t70_k hp   -- 64
  · t70_k hp   -- 65
  · t70_k hp   -- 66
  · t70_k hp   -- 67
  · t70_k hp   -- 68
  · t70_k hp   -- 69
  · t70_k hp   -- 70
  · t70_k hp   -- 71
  · t70_k hp   -- 72
  · t70_k hp   -- 73
  · t70_k hp   -- 74
  · t70_k hp   -- 75
  · t70_k hp   -- 76
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have e : step prog s k v = s := by simp only [step, hnone]
    rw [e] at h; omega

/-- **The wait ends by the wake.** A step that ends a pending wake of
`l` and leaves no bad pick in flight is the wake's compare-and-swap
(pc 69) by a releaser of `l`; adaptive_step.lean's
`wake_finds_blocked` says it finds its thread BLOCKED. -/
theorem pend_exit (hs : Sound s) {l : Nat} (hP : Pend s l) (k : Fin n) (v : Nat)
    (hg : GoodPick (step prog s k v)) (hn : ¬ Pend (step prog s k v) l) :
    (s.cpu k).pc = 69 ∧ (s.cpu k).l "l" = l := by
  have hother : ∀ c, c ≠ k → (step prog s k v).cpu c = s.cpu c :=
    fun c hc => step_cpu_other prog s k c v hc
  by_cases hw : woke (step prog s k v) l
  · obtain ⟨c, hpc, hlc⟩ := hw
    by_cases hck : c = k
    · subst hck
      obtain ⟨h1, h2⟩ := to70 c v hpc
      exact ⟨h1, h2 ▸ hlc⟩
    · rw [hother c hck] at hpc hlc
      exact absurd ⟨c, hpc, hlc⟩ hP.fresh
  · have hno : ¬ (owes (step prog s k v) l ∨ popped (step prog s k v) l) :=
      fun ho => hn ⟨hP.lock, hg, ho, hw⟩
    rcases hP.owed with ho | ⟨c, hpc, hlc⟩
    · exact absurd (owes_fwd hs.inv hP.lock k v ho) hno
    · by_cases hck : c = k
      · subst hck; exact ⟨hpc, hlc⟩
      · exact absurd (Or.inr ⟨c, by rw [hother c hck]; exact ⟨hpc, hlc⟩⟩) hno

/-- **An owner word names its holder**, of the states the test
reaches: the CPU of the thread a lock's owner word names holds the
lock. -/
theorem owner_held (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (l : Nat)
    (hl : s.g "owner" l ≠ 0) :
    ∃ c : Fin n, c.val + 1 = s.g "owner" l ∧ holds (s.cpu c) ∧ (s.cpu c).l "l" = l :=
  have hs := sound_reach (sound_init hn) h
  hs.inv.ownerHeld hs.held l hl

/-- **Every chain lock ticket has a holder**, of the states the test
reaches. -/
theorem tickets_held (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Tickets s :=
  (sound_reach (sound_init hn) h).tick

/-! ## The test never blocks

In adaptive.lean's test a thread holds one lock at a time and is
RUNNING while it holds it, so the read of the owner's state says
RUNNING every time: the spin never gives up, the flag is never set,
and no state reached from the initial one has a CPU in the slow path
of either procedure. The theorems above about a pending wake are
therefore of states the invariants admit and the test does not reach;
`wake_bounded_from` is their statement, and `wake_bounded` holds of
the test's states with nothing pending in any of them. -/

/-- Every CPU is on the fast paths, no flag is set, and what a spinner
read of the owner is a thread whose CPU is past its prologue. -/
structure Fast (s : Sys n) : Prop where
  pcs : ∀ c, (s.cpu c).pc ≤ 15 ∨ (42 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 47) ∨ (s.cpu c).pc = 76
  flag : ∀ l, s.g "waiters" l = 0
  old : ∀ c, ((s.cpu c).pc = 9 ∨ (s.cpu c).pc = 12) → (s.cpu c).l "old" ≠ 0 →
    ∃ c2 : Fin n, c2.val + 1 = (s.cpu c).l "old" ∧ 2 ≤ (s.cpu c2).pc
  old12 : ∀ c, (s.cpu c).pc = 12 → (s.cpu c).l "old" ≠ 0
  st : ∀ c, (s.cpu c).pc = 13 → (s.cpu c).l "st" = RUNNING
  w : ∀ c, (s.cpu c).pc = 46 → (s.cpu c).l "w" = 0

theorem fast_frame {k : Fin n} {c' : Cpu} {g' : Store} (hF : Fast s)
    (hflag : ∀ l, g' "waiters" l = 0)
    (hpc : c'.pc ≤ 15 ∨ (42 ≤ c'.pc ∧ c'.pc ≤ 47) ∨ c'.pc = 76)
    (hmono : 2 ≤ (s.cpu k).pc → 2 ≤ c'.pc)
    (hold : (c'.pc = 9 ∨ c'.pc = 12) → c'.l "old" ≠ 0 →
      ∃ c2 : Fin n, c2.val + 1 = c'.l "old" ∧ 2 ≤ (s.cpu c2).pc)
    (h12 : c'.pc = 12 → c'.l "old" ≠ 0) (hst : c'.pc = 13 → c'.l "st" = RUNNING)
    (hw : c'.pc = 46 → c'.l "w" = 0) :
    Fast { s with g := g', cpu := upd s.cpu k c' } := by
  have hkeep : ∀ c2 : Fin n, 2 ≤ (s.cpu c2).pc → 2 ≤ (upd s.cpu k c' c2).pc := by
    intro c2 h
    by_cases e : c2 = k
    · subst e; simpa [upd_apply] using hmono h
    · simpa [upd_apply, e] using h
  refine ⟨forall_upd (P := fun _ c => c.pc ≤ 15 ∨ (42 ≤ c.pc ∧ c.pc ≤ 47) ∨ c.pc = 76) hF.pcs hpc,
    hflag, ?_, forall_upd (P := fun _ c => c.pc = 12 → c.l "old" ≠ 0) hF.old12 h12,
    forall_upd (P := fun _ c => c.pc = 13 → c.l "st" = RUNNING) hF.st hst,
    forall_upd (P := fun _ c => c.pc = 46 → c.l "w" = 0) hF.w hw⟩
  intro c hp ho
  by_cases e : c = k
  · subst e
    simp only [upd_same] at hp ho
    obtain ⟨c2, h1, h2⟩ := hold hp ho
    exact ⟨c2, by simpa [upd_apply] using h1, hkeep c2 h2⟩
  · simp only [upd_apply, e, ↓reduceIte] at hp ho
    obtain ⟨c2, h1, h2⟩ := hF.old c hp ho
    exact ⟨c2, by simpa [upd_apply, e] using h1, hkeep c2 h2⟩

set_option hygiene false in
/-- One pc of `fast_step` on the fast paths, after `step_simp`. -/
macro "fs_fin " hp:ident : tactic => `(tactic| (
  refine fast_frame hF (fun l => by first | exact hF.flag l | (simp [Store.set_def]; exact hF.flag l))
    (by simp) (by simp [$hp:ident]) (by simp) (by simp) (by simp) (by simp)))

set_option hygiene false in
macro "fs_k " hp:ident : tactic => `(tactic| (step_simp $hp prog_eq; fs_fin $hp))

set_option maxHeartbeats 4000000 in
theorem fast_step (hI : Inv s) (hH : Held s) (hF : Fast s) (k : Fin n) (v : Nat) :
    Fast (step prog s k v) := by
  have hk := hF.pcs k
  pc_cases (s.cpu k).pc : 77 with hp
  · fs_k hp   -- 0
  · fs_k hp   -- 1
  · fs_k hp   -- 2
  · fs_k hp   -- 3
  · fs_k hp   -- 4
  · fs_k hp   -- 5
  · fs_k hp   -- 6
  · fs_k hp   -- 7
  · -- 8: what the compare-and-swap reads is a holder's thread
    have hw : s.g "owner" ((s.cpu k).l "l") ≠ 0 →
        ∃ c2 : Fin n, c2.val + 1 = s.g "owner" ((s.cpu k).l "l") ∧ 2 ≤ (s.cpu c2).pc := by
      intro h0
      obtain ⟨c2, e2, hc2, -⟩ := hI.ownerHeld hH _ h0
      exact ⟨c2, e2, by unfold holds at hc2; omega⟩
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine fast_frame hF (fun l => by simp [Store.set_def]; exact hF.flag l)
        (by simp) (by simp) (by simp [upd_apply, h0]) (by simp) (by simp) (by simp)
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine fast_frame hF hF.flag (by simp) (by simp) ?_ (by simp) (by simp) (by simp)
      intro _ _
      simpa [upd_apply] using hw h0
  · have ho := hF.old k (Or.inl hp)   -- 9
    step_simp hp prog_eq
    split <;> rename_i hc <;> simp at hc
    · refine fast_frame hF hF.flag (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · refine fast_frame hF hF.flag (by simp) (by simp) (fun _ h => ho h) (fun _ => hc)
        (by simp) (by simp)
  · fs_k hp   -- 10
  · exact absurd hp (hI.cpu k).dead.1   -- 11
  · -- 12: the owner read is past its prologue and on a fast path: RUNNING
    obtain ⟨c2, e2, h2⟩ := hF.old k (Or.inr hp) (hF.old12 k hp)
    have hrun := (hI.cpu c2).running (by have := hF.pcs c2; omega)
    rw [hI.ids c2, e2] at hrun
    step_simp hp prog_eq
    refine fast_frame hF hF.flag (by simp) (by simp) (by simp) (by simp)
      (by simp [upd_apply, hrun]) (by simp)
  · have hst := hF.st k hp   -- 13
    step_simp hp prog_eq
    simp only [hst, RUNNING, beq_self_eq_true, ↓reduceIte]
    refine fast_frame hF hF.flag (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · fs_k hp   -- 14
  · fs_k hp   -- 15
  · omega   -- 16
  · omega   -- 17
  · omega   -- 18
  · omega   -- 19
  · omega   -- 20
  · omega   -- 21
  · omega   -- 22
  · omega   -- 23
  · omega   -- 24
  · omega   -- 25
  · omega   -- 26
  · omega   -- 27
  · omega   -- 28
  · omega   -- 29
  · omega   -- 30
  · omega   -- 31
  · omega   -- 32
  · omega   -- 33
  · omega   -- 34
  · omega   -- 35
  · omega   -- 36
  · omega   -- 37
  · omega   -- 38
  · omega   -- 39
  · omega   -- 40
  · omega   -- 41
  · fs_k hp   -- 42
  · fs_k hp   -- 43
  · fs_k hp   -- 44
  · step_simp hp prog_eq   -- 45
    refine fast_frame hF hF.flag (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [upd_apply, hF.flag])
  · have hw := hF.w k hp   -- 46
    step_simp hp prog_eq
    simp only [hw, beq_self_eq_true, ↓reduceIte]
    refine fast_frame hF hF.flag (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · fs_k hp   -- 47
  · omega   -- 48
  · omega   -- 49
  · omega   -- 50
  · omega   -- 51
  · omega   -- 52
  · omega   -- 53
  · omega   -- 54
  · omega   -- 55
  · omega   -- 56
  · omega   -- 57
  · omega   -- 58
  · omega   -- 59
  · omega   -- 60
  · omega   -- 61
  · omega   -- 62
  · omega   -- 63
  · omega   -- 64
  · omega   -- 65
  · omega   -- 66
  · omega   -- 67
  · omega   -- 68
  · omega   -- 69
  · omega   -- 70
  · omega   -- 71
  · omega   -- 72
  · omega   -- 73
  · omega   -- 74
  · omega   -- 75
  · fs_k hp   -- 76
  · step_halted prog prog_eq hF (s.cpu k).pc

theorem fast_init (n : Nat) : Fast (init n) := by
  constructor <;> simp [init]

theorem fast_reach (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Fast s := by
  induction h with
  | refl => exact fast_init n
  | next i v hr ih =>
    have hs := sound_reach (sound_init hn) hr
    exact fast_step hs.inv hs.held ih i v

/-- **The test never blocks.** No state adaptive.lean's test reaches
has a CPU off the fast paths: none in the chain lock, the enrolment,
the sleep or the pop. -/
theorem never_blocks (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n) :
    (s.cpu c).pc ≤ 15 ∨ (42 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 47) ∨ (s.cpu c).pc = 76 :=
  (fast_reach hn h).pcs c

/-- So no state the test reaches has a wake pending. -/
theorem test_owes_none (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (l : Nat) :
    ¬ Pend s l := by
  intro hP
  have hF := fast_reach hn h
  have hI := inv_reach hn h
  rcases hP.owed with (⟨τ, hτ⟩ | ⟨c, hc, -⟩) | ⟨c, hc, -⟩
  · have h0 : s.g "onts" τ = 0 := by
      by_cases hτn : 1 ≤ τ ∧ τ ≤ n
      · have := (hI.cpu ⟨τ - 1, by omega⟩).ontsClean (by have := hF.pcs ⟨τ - 1, by omega⟩; omega)
        rw [hI.ids] at this
        rw [show τ = τ - 1 + 1 from by omega]; exact this
      · exact hI.ontsDead τ (by omega)
    have := hP.lock; omega
  · have := hF.pcs c; unfold ent at hc; omega
  · have := hF.pcs c; omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.Adaptive.wake_bounded_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_bounded_from
/-- info: 'Concurrency.Adaptive.wake_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_bounded
/-- info: 'Concurrency.Adaptive.awaited_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms awaited_some
/-- info: 'Concurrency.Adaptive.pend_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pend_exit
/-- info: 'Concurrency.Adaptive.owner_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_held
/-- info: 'Concurrency.Adaptive.never_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_blocks
/-- info: 'Concurrency.Adaptive.test_owes_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms test_owes_none
/-- info: 'Concurrency.Adaptive.tickets_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tickets_held

end Concurrency.Adaptive
