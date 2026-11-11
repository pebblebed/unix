-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.thread_wakers_step

/-!
# threads/thread_wakers_thm.lean

The join. threads/thread_life.lean's lifetime theorems assume a
discipline, `Allowed`, that speaks of exits: no arrival names an
exited thread, and no thread begins its exit with an arrival aimed
at it. Here it is a theorem of the runs that obey the wakers' own
discipline, `WAllowed` (threads/thread_wakers.lean): an arrival
names an enrolled thread, the token it takes being in one place, or
a thread of a set `M` none of which calls thread_exit (the stub's
wake of its interrupt thread).

* `wakers_allowed`: a step the wakers' discipline permits is a step
  `Allowed` permits. So a run under it is a run under `Allowed`
  (`WReach.dreach`), and the lifetime theorems hold of it with no
  word about exits assumed: `wakers_recycle_published`,
  `wakers_recycle_unlisted`, `wakers_zombie_states`.
* `token_inv`: the token's invariant, of every such state.
* `hand_exclusive`: two arrivals are never aimed at one thread.
* `hand_alive`: the thread an arrival's compare-and-swap names has
  not exited, and is BLOCKED or being published BLOCKED.
* `exit_holds_token`: the thread at thread_exit's mark is in no
  hand and enrolled nowhere: what scheduler/sched.h asks of
  thread_exit's callers is, of this program, a theorem.

What each waker's module says that makes `WAllowed` its own
statement is in threads/INVARIANTS.md, "The wakers":
scheduler/sleepq_wakers.lean and concurrency/turnstile_wakers.lean
have the two proved queues' forms.
-/

set_option warningAsError true

namespace Threads.Life
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)

variable {n : Nat} {M : Nat → Prop} {s : Sys n} {tok : Nat → Nat} {k : Fin n} {v : Nat}

/-- A step the wakers' discipline permits is a step the lifetime
theorem's discipline permits, in a state with the three invariants. -/
theorem wakers_allowed_of (hF : Sched s) (hL : L s) (hW : W M s tok) (hal : WAllowed M s tok k v) :
    Allowed s k v := by
  have h := hW
  unfold W at h
  refine ⟨fun hp t ht => ?_, fun hp c => ?_⟩
  · have e : tgt v = t + 5 := by
      unfold tgt
      rcases ht with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp [a]
    have hw : isWorker (t + 5) := by unfold isWorker NCPU; omega
    by_cases hM : M (t + 5)
    · simpa [gR, readW] using h.imm _ hM
    · have ht0 : tok (t + 5) = 0 := by
        rcases hal.1 hp with a | a
        · rw [← e]; exact a
        · rw [e] at a; exact absurd a hM
      have h0 := (h.park (t + 5) hw hM (by rw [ht0]; omega)).1
      simpa [gR, readW] using h0
  · have hM := hal.2 hp
    have ht1 := tok_exit hF hL hW hM hp
    refine ⟨fun h24 e => ?_, fun h25 e => ?_⟩
    · have := (h.hand c ((s.cpu k).l "xt") hM).2
        (Or.inl ⟨by simp [key, kpc, a24B, h24], by simpa [key, readL] using e⟩)
      omega
    · have := (h.hand c ((s.cpu k).l "xt") hM).2
        (Or.inr ⟨by simp [key, kpc, a25B, h25], by simpa [key, readL] using e⟩)
      omega

/-- Reachable under the wakers' discipline, the token beside the
state. -/
inductive WReach (M : Nat → Prop) : Sys n → (Nat → Nat) → Prop
  | refl : WReach M (init n) (fun _ => 0)
  | next {s : Sys n} {tok : Nat → Nat} (k : Fin n) (v : Nat) :
      WReach M s tok → WAllowed M s tok k v → WReach M (step prog s k v) (gtok M s k v tok)

theorem WReach.both (hn : n ≤ NCPU) (h : WReach M s tok) : DReach s ∧ W M s tok := by
  induction h with
  | refl => exact ⟨DReach.refl, W_init⟩
  | next k v _ hal ih =>
    have hF := sched_reach hn ih.1
    have hL := L_reach hn ih.1
    exact ⟨DReach.next k v ih.1 (wakers_allowed_of hF hL ih.2 hal), W_step hF hL ih.2 hal⟩

/-- A run under the wakers' discipline is a run under the lifetime
theorem's. -/
theorem WReach.dreach (hn : n ≤ NCPU) (h : WReach M s tok) : DReach s := (h.both hn).1

/-- The token's invariant, of every state reached. -/
theorem token_inv (hn : n ≤ NCPU) (h : WReach M s tok) : W M s tok := (h.both hn).2

/-- The join: the lifetime theorem's discipline, from the wakers'. -/
theorem wakers_allowed (hn : n ≤ NCPU) (h : WReach M s tok) (hal : WAllowed M s tok k v) :
    Allowed s k v :=
  wakers_allowed_of (sched_reach hn (h.dreach hn)) (L_reach hn (h.dreach hn)) (token_inv hn h) hal

/-- The lifetime theorem with nothing assumed of exits. -/
theorem wakers_recycle_published (hn : n ≤ NCPU) (h : WReach M s tok) (k : Fin n)
    (hp : (s.cpu k).pc = 25) :
    isWorker ((s.cpu k).l "rz") ∧
    s.g "dead" ((s.cpu k).l "rz") = 1 ∧
    s.g "state" ((s.cpu k).l "rz") = BLOCKED ∧
    s.g "inq" ((s.cpu k).l "rz") = 0 ∧
    (∀ c, ¬ own s.g (s.cpu c) ((s.cpu k).l "rz")) ∧
    (∀ c, ¬ cr (s.cpu c) ((s.cpu k).l "rz")) ∧
    (∀ c, (s.cpu c).pc = 25 → c = k) :=
  recycle_published hn (h.dreach hn) k hp

theorem wakers_recycle_unlisted (hn : n ≤ NCPU) (h : WReach M s tok) (k : Fin n)
    (hp : (s.cpu k).pc = 25) {Lx : List Nat}
    (hc : Chain (nx s.g) (s.g "zombies" 0) Lx ∨ Chain (nx s.g) (s.g "reaping" 0) Lx) :
    (s.cpu k).l "rz" ∉ Lx :=
  recycle_unlisted hn (h.dreach hn) k hp hc

theorem wakers_zombie_states (hn : n ≤ NCPU) (h : WReach M s tok) (τ : Nat)
    (hd : s.g "dead" τ = 1) :
    isWorker τ ∧
    ((s.g "state" τ = RUNNING ∧ ∃ c, own s.g (s.cpu c) τ) ∨ s.g "state" τ = BLOCKED) :=
  zombie_states hn (h.dreach hn) τ hd

/-- The zombie at thread_free holds its own token until that step:
it is enrolled nowhere and in no hand, so no arrival names it. -/
theorem recycle_unnamed (hn : n ≤ NCPU) (h : WReach M s tok) (k : Fin n)
    (hp : (s.cpu k).pc = 25) :
    ¬ M ((s.cpu k).l "rz") ∧ tok ((s.cpu k).l "rz") = 1 := by
  obtain ⟨hw, hd, -⟩ := wakers_recycle_published hn h k hp
  have hW := token_inv hn h
  unfold W at hW
  have hM : ¬ M ((s.cpu k).l "rz") := fun m => by
    have := hW.imm _ m
    simp [gR, readW, hd] at this
  refine ⟨hM, ?_⟩
  apply Classical.byContradiction
  intro ht
  have := (hW.park _ hw hM ht).1
  simp [gR, readW, hd] at this

/-- Two arrivals are never aimed at one thread. -/
theorem hand_exclusive (hn : n ≤ NCPU) (h : WReach M s tok) (c c' : Fin n)
    (hc : phi (s.cpu c).pc = 25) (hc' : phi (s.cpu c').pc = 25)
    (hM : ¬ M ((s.cpu c).l "t")) (e : (s.cpu c).l "t" = (s.cpu c').l "t") : c = c' := by
  have hW := token_inv hn h
  unfold W at hW
  have h1 := (hW.hand c ((s.cpu c).l "t") hM).2
    (Or.inr ⟨by simp [key, kpc, a25B, hc], by simp [key, readL]⟩)
  have h2 := (hW.hand c' ((s.cpu c).l "t") hM).2
    (Or.inr ⟨by simp [key, kpc, a25B, hc'], by simp [key, readL, e]⟩)
  exact Fin.ext (by omega)

/-- The thread an arrival's compare-and-swap names has not exited, and
is BLOCKED or switched from with SCHED_BLOCK recorded and not yet
published: the compare-and-swap wakes it or changes nothing. -/
theorem hand_alive (hn : n ≤ NCPU) (h : WReach M s tok) (c : Fin n)
    (hc : phi (s.cpu c).pc = 25) (hw : isWorker ((s.cpu c).l "t"))
    (hM : ¬ M ((s.cpu c).l "t")) :
    tok ((s.cpu c).l "t") = 2 + c.val ∧
    s.g "dead" ((s.cpu c).l "t") = 0 ∧
    (s.g "state" ((s.cpu c).l "t") = BLOCKED ∨
     ∃ c', pubB (s.cpu c').pc = true ∧ s.g "prev" (s.cpu c').id = (s.cpu c).l "t" ∧
       s.g "prevst" (s.cpu c').id = 2) := by
  have hW := token_inv hn h
  unfold W at hW
  have h1 := (hW.hand c ((s.cpu c).l "t") hM).2
    (Or.inr ⟨by simp [key, kpc, a25B, hc], by simp [key, readL]⟩)
  obtain ⟨hd, hp⟩ := hW.park _ hw hM (by omega)
  refine ⟨h1, by simpa [gR, readW] using hd, ?_⟩
  rcases hp with h0 | ⟨c', a, b, d⟩
  · exact Or.inl (by simpa [gR, readW, BLOCKED] using h0)
  · exact Or.inr ⟨c', by simpa [key, kpc] using a, by simpa [key, gR, readW] using b,
      by simpa [key, gR, readW] using d⟩

/-- The thread at thread_exit's mark is enrolled nowhere and in no
hand. -/
theorem exit_holds_token (hn : n ≤ NCPU) (h : WReach M s tok) (k : Fin n)
    (hM : ¬ M ((s.cpu k).l "xt")) (hp : (s.cpu k).pc = 46) : tok ((s.cpu k).l "xt") = 1 :=
  tok_exit (sched_reach hn (h.dreach hn)) (L_reach hn (h.dreach hn)) (token_inv hn h) hM hp

/-- A thread of `M` has not exited. -/
theorem immortal_alive (hn : n ≤ NCPU) (h : WReach M s tok) (τ : Nat) (hM : M τ) :
    s.g "dead" τ = 0 := by
  have hW := token_inv hn h
  unfold W at hW
  simpa [gR, readW] using hW.imm τ hM

/-! No `sorry` beneath the theorems. -/

/-- info: 'Threads.Life.wakers_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakers_allowed
/-- info: 'Threads.Life.wakers_recycle_published' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakers_recycle_published
/-- info: 'Threads.Life.wakers_zombie_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakers_zombie_states
/-- info: 'Threads.Life.hand_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_exclusive
/-- info: 'Threads.Life.hand_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_alive
/-- info: 'Threads.Life.exit_holds_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_holds_token

end Threads.Life
