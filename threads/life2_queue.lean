-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_thm

/-!
# threads/life2_queue.lean

The run queues in threads/life2.lean's program, for the lifetime
theorem: a thread on a FIFO is not BLOCKED (`queued_not_blocked`), so
the record thread_free resets is on no run queue
(`recycle_unqueued`). threads/thread_life_thm.lean's
`recycle_published` says this of scheduler/loop.lean's membership
word; this program has the real queues, and the fact is scheduler/
whole3_thm.lean's `queued_runnable` of the program beneath (a thread
on a FIFO is RUNNABLE, or an enqueue has linked it and not yet stored
its state), with the state of a linked thread read from the
scheduler's invariants: WAKING at an arrival's and a drain's enqueue,
RUNNING at a yield's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)

variable {n : Nat} {s : Sys n}

set_option maxRecDepth 100000 in
/-- scheduler/whole3.lean's pcs where an enqueue has linked its
thread, on loop.lean's pcs. -/
theorem linked_phi : ∀ p, p < 249 →
    ((p = 52 ∨ (56 ≤ p ∧ p ≤ 59)) → Scheduler.Whole3.phi p = 31) ∧
    ((p = 227 ∨ (231 ≤ p ∧ p ≤ 234)) → Scheduler.Whole3.phi p = 106) := by decide +kernel

/-- **A thread on a run queue is not BLOCKED.** -/
theorem queued_not_blocked (hn : n ≤ NCPU) (h : Reach prog (init n) s) {i τ : Nat}
    {M : List Nat} (hc : Chain (Scheduler.Fifo.Nx s.g) (s.g "qhead" i) M) (hm : τ ∈ M) :
    isWorker τ ∧ s.g "state" τ ≠ BLOCKED := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  obtain ⟨b, hb, hE, -, Q, L, hJ, hW, hS, -, -⟩ := Scheduler.Whole3.rel_reach hn ha
  have hI := (Scheduler.Loop.bound_reach hn hb).1
  have hst : ∀ x, a.g "state" x = s.g "state" x := fun x => rel_word rm he (by decide) x
  have hca : Chain (Scheduler.Fifo.Nx a.g) (a.g "qhead" i) M := by
    have e : Scheduler.Fifo.Nx a.g = Scheduler.Fifo.Nx s.g := by
      funext x y
      simp only [Scheduler.Fifo.Nx, rel_word rm he (w := "qnext") (by decide) x]
    rw [e, rel_word rm he (w := "qhead") (by decide) i]
    exact hc
  obtain ⟨hw, hq⟩ := Scheduler.Whole3.queued_runnable hn ha i τ M hca hm
  refine ⟨hw, ?_⟩
  rcases hq with hr | ⟨k, het, hpc⟩
  · rw [← hst, hr]; decide
  · have hlt : (a.cpu k).pc < 249 := by omega
    have hphi := linked_phi _ hlt
    rw [← hst]
    rcases hpc with h1 | h1 | h1 | h1 | h1 | h1
    all_goals first
      | -- an arrival's enqueue: its thread is `t`, WAKING
        (have hb31 : (b.cpu k).pc = 31 := by rw [hE.pc k]; exact hphi.1 (by omega)
         have het' : (a.cpu k).l "et" = (a.cpu k).l "t" := (hJ.cpu k).etA (by omega)
         have hcr : Scheduler.Loop.creating (b.cpu k) τ :=
           ⟨by rw [hE.locNe k (by decide) (by decide), ← het', het], Or.inr (by omega)⟩
         rw [Scheduler.Whole3.state_of_abs hS (hI.crS k _ hcr) (by decide)]
         decide)
      | -- a drain's: its thread heads the drainer's chain, WAKING
        (have het' : (a.cpu k).l "et" = (a.cpu k).l "wc" := (hJ.cpu k).etB (by omega)
         have hnz : (a.cpu k).l "wc" ≠ 0 := (hW.cpu k).wcNZ (by omega)
         have hch := hW.chD k
         have hrg : (76 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 108) ∨ (a.cpu k).pc = 113 := by omega
         have hroot : Scheduler.Whole3.droot (a.cpu k) = (a.cpu k).l "wc" := by
           have hr1 : ¬ ((a.cpu k).pc = 71 ∨ (a.cpu k).pc = 74) := by omega
           have hr2 : (a.cpu k).pc = 73 ∨ (75 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 108) ∨
               (112 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 114) := by omega
           simp only [Scheduler.Whole3.droot, hr1, hr2, ite_true, ite_false]
         rw [hroot] at hch
         have hmL : L.mem ((a.cpu k).l "wc") := Or.inr ⟨k, hch.head_mem hnz⟩
         have hwk := ((hS _).1 hmL).1
         rw [← het', het] at hwk
         rw [hwk]
         decide)
      | -- a yield's: its thread is the one switched from, RUNNING
        (have hb111 : (b.cpu k).pc = 106 := by rw [hE.pc k]; exact hphi.2 (by omega)
         have het' : (a.cpu k).l "et" = (a.cpu k).l "p" := (hJ.cpu k).etC (by omega)
         have hpl := (hI.cpu k).pLoc (by omega)
         have hpw := (hI.cpu k).prevWorker (by omega)
         rw [hE.locNe k (by decide) (by decide), ← het', het] at hpl
         rw [← hpl] at hpw
         have hown : Scheduler.Loop.owns b.g (b.cpu k) τ :=
           Or.inr (Or.inr ⟨hpl.symm, by omega, by omega, by omega⟩)
         rw [Scheduler.Whole3.state_of_abs hS (hI.ownS k τ hpw hown) (by decide)]
         decide)

/-- **The record thread_free resets is on no run queue.** -/
theorem recycle_unqueued (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : 38 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 42) {i : Nat} {M : List Nat}
    (hc : Chain (Scheduler.Fifo.Nx s.g) (s.g "qhead" i) M) : (s.cpu k).l "rz" ∉ M := fun hm =>
  (queued_not_blocked hn h hc hm).2 (recycle_published hn h k hp).2.2.1

/-- info: 'Threads.Life2.queued_not_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queued_not_blocked
/-- info: 'Threads.Life2.recycle_unqueued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_unqueued

end Threads.Life2
