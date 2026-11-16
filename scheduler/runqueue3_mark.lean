-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_thm
import model.Lag

/-!
# scheduler/runqueue3_mark.lean

The releaser is marked and goes to its enqueue (PLAN.md, G8's list
(c), G8o): of scheduler/runqueue3.lean's program, where a CPU whose
running thread's lending counts move (mode 3: it gives back what it
was lent) calls `sched_relevel(t, self)` with `self` not 0.

A running thread is on no list, so there is nothing to requeue; its
level may have fallen below a thread's that waits on its CPU's
queue, and nothing else would bring the CPU to its scheduler before
its slice is out. `sched_relevel` stores 1 in the CPU's need-resched
word instead, and the pass that follows enqueues the thread under its
queue's lock, at the level its counts say then
(scheduler/runqueue3_lent_step.lean, `lent_queued`).

    mark_set       the step at pc 72 leaves need_resched[cpu] = 1
    mark_only      no other instruction of the program writes a
                   need-resched word: the scheduler's pass clears it
                   (scheduler/loop.lean), not the run queue
    release_rank   a releaser past its count's add is at its
                   enqueue within RELEASE_MAX of its own steps,
                   waiting on nobody: every step lowers `rrank`

In this program the releaser's next act after the mark is its
enqueue: the test stands for preempt_enable honouring need-resched
at the release of the lock the caller holds. What the mark is worth
in the scheduler's loop is scheduler/loop_mark3.lean's
`marked_bounded`.
-/

set_option warningAsError true
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-- The releaser's store of its CPU's need-resched word. -/
theorem mark_set (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 72) :
    (step prog s k v).g "need_resched" (s.cpu k).id = 1 ∧ ((step prog s k v).cpu k).pc = 73 := by
  have e : step prog s k v =
      { s with g := s.g.set "need_resched" ((s.cpu k).id) (1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 73 } } := by
    step_simp hp
  rw [e]; simp [Store.set_def]

/-- Every write of a need-resched word in the listing is that store. -/
def markCheck : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins =>
      match ins.wref? with
      | some r => r.name != "need_resched" ||
          (pc == 72 && ins == Instr.store (Ref.at "need_resched" .cpu) (.lit 1))
      | none => true

set_option maxRecDepth 100000 in
theorem mark_only : markCheck = true := by decide +kernel

/-- A releaser between its count's add and its enqueue. -/
def releasing (c : Cpu) : Prop :=
  ((c.pc = 68 ∨ c.pc = 70) ∧ c.l "mode" = 3) ∨
  ((c.pc = 71 ∨ c.pc = 72 ∨ c.pc = 73 ∨ c.pc = 140) ∧ c.l "self" = 1) ∨
  ((c.pc = 141 ∨ c.pc = 142) ∧ c.l "mode" = 1)

/-- Its own steps to the enqueue's first instruction (143), at most. -/
def rrank (c : Cpu) : Nat :=
  if c.pc = 68 then 8 else if c.pc = 70 then 7 else if c.pc = 71 then 6
  else if c.pc = 72 then 5 else if c.pc = 73 then 4 else if c.pc = 140 then 3
  else if c.pc = 141 then 2 else if c.pc = 142 then 1 else 0

/-- From the count's add to the enqueue, in the releaser's own steps. -/
def RELEASE_MAX : Nat := 8

theorem rrank_le (c : Cpu) : rrank c ≤ RELEASE_MAX := by
  unfold rrank RELEASE_MAX; (repeat' split) <;> omega

/-- Every step of a releaser lowers its rank, and it is a releaser
still or at its enqueue. No step waits on another CPU. -/
theorem release_rank (s : Sys n) (k : Fin n) (v : Nat) (h : releasing (s.cpu k)) :
    rrank ((step prog s k v).cpu k) < rrank (s.cpu k) ∧
    (releasing ((step prog s k v).cpu k) ∨ ((step prog s k v).cpu k).pc = 143) := by
  rcases (by unfold releasing at h; omega :
      (s.cpu k).pc = 68 ∨ (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 71 ∨ (s.cpu k).pc = 72 ∨
      (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 140 ∨ (s.cpu k).pc = 141 ∨ (s.cpu k).pc = 142) with
    hp|hp|hp|hp|hp|hp|hp|hp
  all_goals
    simp only [releasing, hp] at h
    step_simp hp
    (simp [rrank, releasing, hp, upd_apply]) <;> first | omega | (simp_all; done) | (split <;> simp_all)

/-- info: 'Scheduler.RunQueue3.release_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms release_rank

end Scheduler.RunQueue3
