-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole_r

/-!
# scheduler/whole_thm.lean

PLAN.md, 7b, first stage: scheduler/loop.lean's theorems, of the
program that has the real run queue in the loop's calls
(`progQ`, scheduler/whole.lean), and what the queue's words say there.

scheduler/loop.lean proves its theorems of a loop whose enqueue and
pick are stand-ins on a membership word. scheduler/whole_r.lean
relates every state of the real program to a state of that one. Here
the theorems are read across the relation, so they are statements
about the real program alone: the same five (`context_running`,
`owner_unique`, `current_running`, `preempt_one_at_switch`,
`idle_honest`), with the roles named at the real pcs, and no
membership word. Where loop.lean said "on no queue" of that word,
`idle_honest` here says it of the FIFOs.

Then what the composition was for. A RUNNABLE worker is on a FIFO or
popped by a pick that is about to claim it (`runnable_queued`): the
loop's "RUNNABLE means queued" and the queue's "queued means linked"
are one statement about one program. A thread on a FIFO is a worker,
RUNNABLE unless its enqueue has linked it and not yet stored its
state (`queued_runnable`). The FIFOs hold no thread twice
(`queues_separate`), and the queue's lock sections exclude each other
(`lock_exclusive`).
-/

set_option warningAsError true

namespace Scheduler.Whole
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {c : Sys n}

/-! ## The loop's roles, at the real pcs -/

/-- The thread whose context a CPU runs: a fresh context knows its
thread as the creator's `t` until it names itself. -/
def runQ (c : Cpu) : Nat :=
  if (c.pc = 130 ∨ c.pc = 131) ∧ c.l "fresh" = 1 then c.l "t" else c.l "self"

/-- Chose `τ` and has not yet switched to it: before the pick, where
`next` is the choice so far, and from the claim to the switch. Inside
the pick's scan `next` is a cursor and names no claimed thread. -/
def pickedQ (c : Cpu) (τ : Nat) : Prop :=
  c.l "next" = τ ∧ ((65 ≤ c.pc ∧ c.pc ≤ 78) ∨ (94 ≤ c.pc ∧ c.pc ≤ 129))

/-- Switched away from `τ` and has not yet published it. -/
def switchedQ (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  g "prev" c.id = τ ∧ 130 ≤ c.pc ∧ c.pc ≤ 172 ∧ ¬ (168 ≤ c.pc ∧ c.pc ≤ 170)

/-- The three ways a CPU can own a RUNNING worker. -/
def ownsQ (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  runQ c = τ ∨ pickedQ c τ ∨ switchedQ g c τ

/-- An enqueue has linked `τ` and not yet stored its state. -/
def linked (c : Cpu) (τ : Nat) : Prop :=
  c.l "et" = τ ∧ (c.pc = 49 ∨ c.pc = 52 ∨ c.pc = 53 ∨ c.pc = 163 ∨ c.pc = 166 ∨ c.pc = 167)

/-! ## The map at the roles' pcs -/

set_option maxRecDepth 100000 in
theorem phiQ_roles : ∀ p, p < 182 →
    (phiQ p = 91 ↔ p = 130) ∧ (phiQ p = 92 ↔ p = 131) ∧ (phiQ p = 90 ↔ p = 129) ∧
    (((65 ≤ p ∧ p ≤ 78) ∨ (94 ≤ p ∧ p ≤ 129)) → 41 ≤ phiQ p ∧ phiQ p ≤ 90) ∧
    ((130 ≤ p ∧ p ≤ 172 ∧ ¬ (168 ≤ p ∧ p ≤ 170)) → 91 ≤ phiQ p ∧ phiQ p ≤ 109 ∧ phiQ p ≠ 107) ∧
    (4 ≤ p → 4 ≤ phiQ p) ∧ (6 ≤ p → 6 ≤ phiQ p) := by decide +kernel

variable {a : Sys n}

theorem run_eq (he : E c a) (k : Fin n) : Scheduler.Loop.run (a.cpu k) = runQ (c.cpu k) := by
  have hf := he.locNe k (x := "fresh") (by decide) (by decide)
  have ht := he.locNe k (x := "t") (by decide) (by decide)
  have hs := he.locNe k (x := "self") (by decide) (by decide)
  have hpc : ((a.cpu k).pc = 91 ∨ (a.cpu k).pc = 92) ↔ ((c.cpu k).pc = 130 ∨ (c.cpu k).pc = 131) := by
    rw [he.pc k]
    by_cases hlt : (c.cpu k).pc < 182
    · have := phiQ_roles _ hlt
      rw [this.1, this.2.1]
    · rw [phiQ_big (by omega)]; omega
  unfold Scheduler.Loop.run runQ
  simp only [hpc, hf, ht, hs]

theorem owns_of (he : E c a) (k : Fin n) {τ : Nat} (h : ownsQ c.g (c.cpu k) τ) :
    Scheduler.Loop.owns a.g (a.cpu k) τ := by
  rcases h with h | ⟨hn, hp⟩ | ⟨hv, hp⟩
  · exact Or.inl ((run_eq he k).trans h)
  · have hns : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
    have hr := (phiQ_roles _ (by omega)).2.2.2.1 hp
    exact Or.inr (Or.inl (Or.inr ⟨(he.locOut k hns (by decide)).trans hn, by rw [he.pc k]; exact hr⟩))
  · have hr := (phiQ_roles _ (by omega)).2.2.2.2.1 hp
    refine Or.inr (Or.inr ⟨?_, by rw [he.pc k]; exact hr.1, by rw [he.pc k]; exact hr.2.1,
      by rw [he.pc k]; exact hr.2.2⟩)
    rw [he.id k, he.word (by decide)]; exact hv

/-! ## The loop's theorems, of the real program -/

/-- A thread whose context is on a CPU (past init) is RUNNING. -/
theorem context_running (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach progQ (init n) c) (k : Fin n)
    (hpc : 4 ≤ (c.cpu k).pc) : c.g "state" (runQ (c.cpu k)) = RUNNING := by
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hpa : 4 ≤ (a.cpu k).pc := by
    rw [he.pc k]
    by_cases hlt : (c.cpu k).pc < 182
    · exact (phiQ_roles _ hlt).2.2.2.2.2.1 hpc
    · rw [phiQ_big (by omega)]; omega
  rw [← run_eq he k, ← he.word (by decide)]
  exact hI.context_running k hpa

/-- A worker has at most one owner: the CPU running its context, the
CPU that chose it and has not yet switched to it, or the CPU that
switched away from it and has not yet published that. -/
theorem owner_unique (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach progQ (init n) c) (k k' : Fin n)
    (τ : Nat) (hw : Scheduler.Loop.isWorker τ) (h1 : ownsQ c.g (c.cpu k) τ)
    (h2 : ownsQ c.g (c.cpu k') τ) : k = k' := by
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  exact (Scheduler.Loop.bound_reach hn ha).1.owner_unique k k' τ hw (owns_of he k h1) (owns_of he k' h2)

/-- A CPU whose `current` names a thread has that thread RUNNING. -/
theorem current_running (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach progQ (init n) c) (k : Fin n)
    (hne : c.g "current" k.val ≠ 0) : c.g "state" (c.g "current" k.val) = RUNNING := by
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  rw [← he.word (w := "current") (by decide)] at hne ⊢
  rw [← he.word (w := "state") (by decide)]
  exact hI.current_running k hne

/-- Preemption is off (count exactly 1) at the switch. -/
theorem preempt_one_at_switch (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach progQ (init n) c)
    (k : Fin n) (hpc : (c.cpu k).pc = 129) : c.g "pcount" k.val = 1 := by
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  rw [← he.word (w := "pcount") (by decide)]
  exact hI.preempt_one_at_switch k (by rw [he.pc k, hpc]; rfl)

/-- A CPU's idle thread is RUNNING and on no FIFO. -/
theorem idle_honest (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach progQ (init n) c) (k : Fin n)
    (hpc : 6 ≤ (c.cpu k).pc) :
    c.g "state" (k.val + 1) = RUNNING ∧
    ∀ i L, Chain (Nx c.g) (c.g "qhead" i) L → k.val + 1 ∉ L := by
  obtain ⟨a, ha, he, Q, hJ, h2⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hpa : 6 ≤ (a.cpu k).pc := by
    rw [he.pc k]
    by_cases hlt : (c.cpu k).pc < 182
    · exact (phiQ_roles _ hlt).2.2.2.2.2.2 hpc
    · rw [phiQ_big (by omega)]; omega
  obtain ⟨hs, hq⟩ := hI.idle_honest k hpa
  refine ⟨by rw [← he.word (w := "state") (by decide)]; exact hs, fun i L hc hm => ?_⟩
  have e := Chain.unique (R := Nx c.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc (hJ.qs.chain i)
  exact (h2 _).2 (Or.inl ⟨i, e ▸ hm⟩) hq

/-! ## What the composition was for -/

/-- A RUNNABLE worker is on a FIFO, or popped by a pick about to claim
it. -/
theorem runnable_queued (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach progQ (init n) c) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (hs : c.g "state" τ = RUNNABLE) :
    (∃ i L, Chain (Nx c.g) (c.g "qhead" i) L ∧ τ ∈ L) ∨ ∃ k, popped (c.cpu k) τ := by
  obtain ⟨a, ha, he, Q, hJ, h2⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  rcases (h2 τ).1 (hI.runnableInq τ hw (by rw [he.word (w := "state") (by decide)]; exact hs)) with
    ⟨i, hi⟩ | hp
  · exact Or.inl ⟨i, Q i, hJ.qs.chain i, hi⟩
  · exact Or.inr hp

/-- A thread on a FIFO is a worker, and RUNNABLE unless its enqueue
has linked it and not yet stored its state. -/
theorem queued_runnable (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach progQ (init n) c) (i τ : Nat)
    (L : List Nat) (hc : Chain (Nx c.g) (c.g "qhead" i) L) (hm : τ ∈ L) :
    Scheduler.Loop.isWorker τ ∧ (c.g "state" τ = RUNNABLE ∨ ∃ k, linked (c.cpu k) τ) := by
  obtain ⟨a, ha, he, Q, hJ, h2⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have e := Chain.unique (R := Nx c.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc (hJ.qs.chain i)
  have hinq : a.g "inq" τ ≠ 0 := (h2 τ).2 (Or.inl ⟨i, e ▸ hm⟩)
  have hw : Scheduler.Loop.isWorker τ := by
    unfold Scheduler.Loop.isWorker
    exact Nat.lt_of_not_le fun hle => hinq (hI.inqIdle _ hle)
  refine ⟨hw, ?_⟩
  rcases hI.inqS τ hw hinq with hr | ⟨j, (⟨ht, hpc⟩ | ⟨ht, hpc⟩) | ⟨hpp, hpc⟩⟩
  · exact Or.inl (by rw [← he.word (w := "state") (by decide)]; exact hr)
  · have hjp := phiQ_eq_31 ((he.pc j).symm.trans hpc)
    have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
    refine Or.inr ⟨j, ?_, by omega⟩
    rw [(hJ.cpu j).etA (by omega), ← he.locOut j hns (by decide)]; exact ht
  · exfalso
    have := phiQ_ne_53 (c.cpu j).pc
    rw [← he.pc j] at this
    rcases hpc with h | ⟨h, -⟩ <;> omega
  · have hjp := phiQ_eq_106 ((he.pc j).symm.trans hpc)
    have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
    refine Or.inr ⟨j, ?_, by omega⟩
    rw [(hJ.cpu j).etC (by omega), ← he.locOut j hns (by decide)]; exact hpp

/-- No thread is on a FIFO twice, within one or across two. -/
theorem queues_separate (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach progQ (init n) c) (i i' : Nat)
    (L L' : List Nat) (hc : Chain (Nx c.g) (c.g "qhead" i) L)
    (hc' : Chain (Nx c.g) (c.g "qhead" i') L') :
    L.Nodup ∧ ∀ τ, τ ∈ L → τ ∈ L' → i = i' := by
  obtain ⟨a, -, -, Q, hJ, -⟩ := rel_reach hn h
  have e := Chain.unique (R := Nx c.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc (hJ.qs.chain i)
  have e' := Chain.unique (R := Nx c.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc' (hJ.qs.chain i')
  subst e; subst e'
  exact ⟨hJ.qs.nodup i, fun τ => hJ.qs.disj i i' τ⟩

/-- Two CPUs inside the lock section of one queue are one CPU. -/
theorem lock_exclusive (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach progQ (init n) c) (k k' : Fin n)
    (hk : inCrit (c.cpu k)) (hk' : inCrit (c.cpu k')) (hq : lq (c.cpu k) = lq (c.cpu k')) :
    k = k' := by
  obtain ⟨a, -, -, Q, hJ, -⟩ := rel_reach hn h
  exact hJ.lock.mutex k k' hk hk' hq

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole.context_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_running
/-- info: 'Scheduler.Whole.owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_unique
/-- info: 'Scheduler.Whole.current_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms current_running
/-- info: 'Scheduler.Whole.preempt_one_at_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preempt_one_at_switch
/-- info: 'Scheduler.Whole.idle_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idle_honest
/-- info: 'Scheduler.Whole.runnable_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runnable_queued
/-- info: 'Scheduler.Whole.queued_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queued_runnable
/-- info: 'Scheduler.Whole.queues_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queues_separate
/-- info: 'Scheduler.Whole.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

end Scheduler.Whole
