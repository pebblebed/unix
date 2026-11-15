-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_r

/-!
# scheduler/whole3_thm.lean

The third family's twin of scheduler/whole2_thm.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

the first whole_thm.lean over the second family's program:
scheduler/loop.lean's theorems, of the program that has the doubly
linked run queue and the wake list in the loop's calls (`prog`,
scheduler/whole3.lean), and what the queue's and the list's words say
there. The statements are whole_thm.lean's, the roles at this
program's pcs; of the queue they speak of `qhead`, `qnext` and
`qtail`, as there (scheduler/whole3_j.lean says what is not stated).

scheduler/loop.lean proves its theorems of a loop whose enqueue, pick
and drain are stand-ins. scheduler/whole3_r.lean relates every state
of the real program to a state of that one. Here the theorems are
read across the relation, so they are statements about the real
program alone: the same five (`context_running`, `owner_unique`,
`current_running`, `preempt_one_at_switch`, `idle_honest`), with the
roles named at the real pcs, and no membership word. Where loop.lean
said "on no queue" of that word, `idle_honest` here says it of the
FIFOs and the wake lists.

Then what the composition was for, one statement per state a worker
that is not BLOCKED or RUNNING can be in:

* RUNNABLE: on a FIFO, or popped by a pick about to claim it
  (`runnable_queued`); and a thread on a FIFO is a worker, RUNNABLE
  unless its enqueue has linked it and not yet stored its state
  (`queued_runnable`).
* WAKING: held by the CPU that won its compare-and-swap and has not
  yet enqueued or pushed it, or on a wake list, or on a drainer's
  chain (`waking_held`); and a thread on a list or a chain is a
  WAKING worker (`listed_waking`).

The FIFOs hold no thread twice (`queues_separate`), nor do the wake
lists and chains (`lists_separate`), and the queue's lock sections
exclude each other (`lock_exclusive`).
-/

set_option warningAsError true
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {c : Sys n}

/-! ## The loop's roles, at the real pcs -/

/-- The thread whose context a CPU runs: a fresh context knows its
thread as the creator's `t` until it names itself. -/
def runQ (c : Cpu) : Nat :=
  if (c.pc = 193 ∨ c.pc = 194) ∧ c.l "fresh" = 1 then c.l "t" else c.l "self"

/-- Chose `τ` and has not yet switched to it: before the pick, where
`next` is the choice so far, and from the claim to the switch. Inside
the pick's scan `next` is a cursor and names no claimed thread. -/
def pickedQ (c : Cpu) (τ : Nat) : Prop :=
  c.l "next" = τ ∧ ((124 ≤ c.pc ∧ c.pc ≤ 137) ∨ (157 ≤ c.pc ∧ c.pc ≤ 192))

/-- Switched away from `τ` and has not yet published it. -/
def switchedQ (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  g "prev" c.id = τ ∧ 193 ≤ c.pc ∧ c.pc ≤ 239 ∧ ¬ (235 ≤ c.pc ∧ c.pc ≤ 237)

/-- The three ways a CPU can own a RUNNING worker. -/
def ownsQ (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  runQ c = τ ∨ pickedQ c τ ∨ switchedQ g c τ

/-- An enqueue has linked `τ` and not yet stored its state. -/
def linked (c : Cpu) (τ : Nat) : Prop :=
  c.l "et" = τ ∧ (c.pc = 52 ∨ (56 ≤ c.pc ∧ c.pc ≤ 59) ∨ c.pc = 101 ∨ (105 ≤ c.pc ∧ c.pc ≤ 108) ∨
                  c.pc = 227 ∨ (231 ≤ c.pc ∧ c.pc ≤ 234))

/-- Won the wake's compare-and-swap for `τ` and has not yet stored
its state (an enqueue here) or exchanged it onto a list (a push). -/
def wakingQ (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 26 ∧ c.l "old" = 0) ∨ (27 ≤ c.pc ∧ c.pc ≤ 59) ∨ (63 ≤ c.pc ∧ c.pc ≤ 65))

/-! ## The map at the roles' pcs -/

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1024 in
theorem phi_roles : ∀ p, p < 249 →
    (phi p = 91 ↔ p = 193) ∧ (phi p = 92 ↔ p = 194) ∧ (phi p = 90 ↔ p = 192) ∧
    (((124 ≤ p ∧ p ≤ 137) ∨ (157 ≤ p ∧ p ≤ 192)) → 41 ≤ phi p ∧ phi p ≤ 90) ∧
    ((193 ≤ p ∧ p ≤ 239 ∧ ¬ (235 ≤ p ∧ p ≤ 237)) → 91 ≤ phi p ∧ phi p ≤ 109 ∧ phi p ≠ 107) ∧
    (4 ≤ p → 4 ≤ phi p) ∧ (6 ≤ p → 6 ≤ phi p) := by decide +kernel

set_option maxRecDepth 100000 in
theorem phi_wake : ∀ p, p < 249 →
    (phi p = 26 → p = 26) ∧
    ((27 ≤ phi p ∧ phi p ≤ 31) → (27 ≤ p ∧ p ≤ 59) ∨ (63 ≤ p ∧ p ≤ 65)) ∧
    ((138 ≤ p ∧ p ≤ 156) → phi p = 47) := by decide +kernel

variable {a : Sys n} {L : Lists n}

theorem run_eq (he : E c a) (k : Fin n) : Scheduler.Loop.run (a.cpu k) = runQ (c.cpu k) := by
  have hf := he.locNe k (x := "fresh") (by decide) (by decide)
  have ht := he.locNe k (x := "t") (by decide) (by decide)
  have hs := he.locNe k (x := "self") (by decide) (by decide)
  have hpc : ((a.cpu k).pc = 91 ∨ (a.cpu k).pc = 92) ↔ ((c.cpu k).pc = 193 ∨ (c.cpu k).pc = 194) := by
    rw [he.pc k]
    by_cases hlt : (c.cpu k).pc < 249
    · have := phi_roles _ hlt
      rw [this.1, this.2.1]
    · rw [phi_big (by omega)]; omega
  unfold Scheduler.Loop.run runQ
  simp only [hpc, hf, ht, hs]

theorem owns_of (he : E c a) (k : Fin n) {τ : Nat} (h : ownsQ c.g (c.cpu k) τ) :
    Scheduler.Loop.owns a.g (a.cpu k) τ := by
  rcases h with h | ⟨hn, hp⟩ | ⟨hv, hp⟩
  · exact Or.inl ((run_eq he k).trans h)
  · have hns : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
    have hr := (phi_roles _ (by omega)).2.2.2.1 hp
    exact Or.inr (Or.inl (Or.inr ⟨(he.locOut k hns (by decide)).trans hn, by rw [he.pc k]; exact hr⟩))
  · have hr := (phi_roles _ (by omega)).2.2.2.2.1 hp
    refine Or.inr (Or.inr ⟨?_, by rw [he.pc k]; exact hr.1, by rw [he.pc k]; exact hr.2.1,
      by rw [he.pc k]; exact hr.2.2⟩)
    rw [he.id k, he.word (by decide)]; exact hv

/-- A state other than RUNNABLE is the same on both sides: only a
thread on a wake list differs, and it is RUNNABLE there. -/
theorem state_of_abs (hS : S c a L) {τ x : Nat} (h : a.g "state" τ = x) (hx : x ≠ RUNNABLE) :
    c.g "state" τ = x := by
  have hnm : ¬ L.mem τ := fun hm => hx (h.symm.trans ((hS τ).1 hm).2)
  rw [← (hS τ).2 hnm]; exact h

/-! ## The loop's theorems, of the real program -/

/-- A thread whose context is on a CPU (past init) is RUNNING. -/
theorem context_running (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hpc : 4 ≤ (c.cpu k).pc) : c.g "state" (runQ (c.cpu k)) = RUNNING := by
  obtain ⟨a, ha, he, -, Q, L, -, -, hS, -, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hpa : 4 ≤ (a.cpu k).pc := by
    rw [he.pc k]
    by_cases hlt : (c.cpu k).pc < 249
    · exact (phi_roles _ hlt).2.2.2.2.2.1 hpc
    · rw [phi_big (by omega)]; omega
  rw [← run_eq he k]
  exact state_of_abs hS (hI.context_running k hpa) (by decide)

/-- A worker has at most one owner: the CPU running its context, the
CPU that chose it and has not yet switched to it, or the CPU that
switched away from it and has not yet published that. -/
theorem owner_unique (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k k' : Fin n)
    (τ : Nat) (hw : Scheduler.Loop.isWorker τ) (h1 : ownsQ c.g (c.cpu k) τ)
    (h2 : ownsQ c.g (c.cpu k') τ) : k = k' := by
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  exact (Scheduler.Loop.bound_reach hn ha).1.owner_unique k k' τ hw (owns_of he k h1) (owns_of he k' h2)

/-- A CPU whose `current` names a thread has that thread RUNNING. -/
theorem current_running (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hne : c.g "current" k.val ≠ 0) : c.g "state" (c.g "current" k.val) = RUNNING := by
  obtain ⟨a, ha, he, -, Q, L, -, -, hS, -, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  rw [← he.word (w := "current") (by decide)] at hne ⊢
  exact state_of_abs hS (hI.current_running k hne) (by decide)

/-- Preemption is off (count exactly 1) at the switch. -/
theorem preempt_one_at_switch (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (hpc : (c.cpu k).pc = 192) : c.g "pcount" k.val = 1 := by
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  rw [← he.word (w := "pcount") (by decide)]
  exact hI.preempt_one_at_switch k (by rw [he.pc k, hpc]; rfl)

/-- A CPU's idle thread is RUNNING, on no FIFO and on no wake list. -/
theorem idle_honest (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hpc : 6 ≤ (c.cpu k).pc) :
    c.g "state" (k.val + 1) = RUNNING ∧
    (∀ i M, Chain (Nx c.g) (c.g "qhead" i) M → k.val + 1 ∉ M) ∧
    (∀ d M, Chain (WSucc c) (c.g "whead" d) M → k.val + 1 ∉ M) := by
  obtain ⟨a, ha, he, -, Q, L, hJ, hW, hS, h2, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hpa : 6 ≤ (a.cpu k).pc := by
    rw [he.pc k]
    by_cases hlt : (c.cpu k).pc < 249
    · exact (phi_roles _ hlt).2.2.2.2.2.2 hpc
    · rw [phi_big (by omega)]; omega
  obtain ⟨hs, hq⟩ := hI.idle_honest k hpa
  refine ⟨state_of_abs hS hs (by decide), fun i M hc hm => ?_, fun d M hc hm => ?_⟩
  · have e := Chain.unique (R := Nx c.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc (hJ.qs.chain i)
    exact (h2 _).2 (Or.inl ⟨i, e ▸ hm⟩) hq
  · have e := Chain.unique (R := WSucc c) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hc (hW.chH d)
    exact (h2 _).2 (Or.inr (Or.inr (Or.inl ⟨d, e ▸ hm⟩))) hq

/-! ## What the composition was for -/

/-- A RUNNABLE worker is on a FIFO, or popped by a pick about to claim
it. -/
theorem runnable_queued (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (hs : c.g "state" τ = RUNNABLE) :
    (∃ i M, Chain (Nx c.g) (c.g "qhead" i) M ∧ τ ∈ M) ∨ ∃ k, popped (c.cpu k) τ := by
  obtain ⟨a, ha, he, -, Q, L, hJ, hW, hS, h2, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hnm : ¬ L.mem τ := fun hm => by
    rw [((hS τ).1 hm).1] at hs; simp [RUNNABLE, WAKING] at hs
  have hsa : a.g "state" τ = RUNNABLE := by rw [(hS τ).2 hnm]; exact hs
  rcases (h2 τ).1 (hI.runnableInq τ hw hsa) with ⟨i, hi⟩ | hp | hm
  · exact Or.inl ⟨i, Q i, hJ.qs.chain i, hi⟩
  · exact Or.inr hp
  · exact absurd hm hnm

/-- A thread on a FIFO is a worker, and RUNNABLE unless its enqueue
has linked it and not yet stored its state. -/
theorem queued_runnable (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (i τ : Nat)
    (M : List Nat) (hc : Chain (Nx c.g) (c.g "qhead" i) M) (hm : τ ∈ M) :
    Scheduler.Loop.isWorker τ ∧ (c.g "state" τ = RUNNABLE ∨ ∃ k, linked (c.cpu k) τ) := by
  obtain ⟨a, ha, he, -, Q, L, hJ, hW, hS, h2, hLQ⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have e := Chain.unique (R := Nx c.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc (hJ.qs.chain i)
  have hon : onQ Q τ := ⟨i, e ▸ hm⟩
  have hinq : a.g "inq" τ ≠ 0 := (h2 τ).2 (Or.inl hon)
  have hw : Scheduler.Loop.isWorker τ := by
    unfold Scheduler.Loop.isWorker
    exact Nat.lt_of_not_le fun hle => hinq (hI.inqIdle _ hle)
  refine ⟨hw, ?_⟩
  by_cases hmL : L.mem τ
  · obtain ⟨j, hj⟩ := (hLQ τ hmL).2.2 hon
    have hjp : (c.cpu j).pc = 101 ∨ (105 ≤ (c.cpu j).pc ∧ (c.cpu j).pc ≤ 108) := hj.2
    exact Or.inr ⟨j, hj.1, by omega⟩
  · rcases hI.inqS τ hw hinq with hr | ⟨j, (⟨ht, hpc⟩ | ⟨ht, hpc⟩) | ⟨hpp, hpc⟩⟩
    · exact Or.inl (by rw [← (hS τ).2 hmL]; exact hr)
    · have hjp := phi_eq_31 ((he.pc j).symm.trans hpc)
      have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
      refine Or.inr ⟨j, ?_, by omega⟩
      rw [(hJ.cpu j).etA (by omega), ← he.locOut j hns (by decide)]; exact ht
    · exfalso
      have := phi_ne_53 (c.cpu j).pc
      rw [← he.pc j] at this
      rcases hpc with h | ⟨h, -⟩ <;> omega
    · have hjp := phi_eq_106 ((he.pc j).symm.trans hpc)
      have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
      refine Or.inr ⟨j, ?_, by omega⟩
      rw [(hJ.cpu j).etC (by omega), ← he.locOut j hns (by decide)]; exact hpp

/-- A WAKING worker is held by the CPU that won its compare-and-swap
and has not yet enqueued or pushed it, or is on a wake list or a
drainer's chain. -/
theorem waking_held (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (hs : c.g "state" τ = WAKING) :
    (∃ k, wakingQ (c.cpu k) τ) ∨ (∃ d M, Chain (WSucc c) (c.g "whead" d) M ∧ τ ∈ M) ∨
    (∃ k M, Chain (WSucc c) (droot (c.cpu k)) M ∧ τ ∈ M) := by
  obtain ⟨a, ha, he, hO, Q, L, hJ, hW, hS, h2, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  by_cases hmL : L.mem τ
  · rcases hmL with ⟨d, hd⟩ | ⟨k, hk⟩
    · exact Or.inr (Or.inl ⟨d, L.LH d, hW.chH d, hd⟩)
    · exact Or.inr (Or.inr ⟨k, L.LD k, hW.chD k, hk⟩)
  · have hsa : a.g "state" τ = WAKING := by rw [(hS τ).2 hmL]; exact hs
    obtain ⟨k, ht, hpc⟩ := hI.wakO τ hw hsa
    have hlt : (c.cpu k).pc < 249 := by
      apply Classical.byContradiction
      intro hge
      have := he.pc k
      rw [phi_big (by omega)] at this
      omega
    have hr := phi_wake _ hlt
    have hns : ¬ inScan (c.cpu k).pc := by
      intro hsc
      have h47 := hr.2.2 hsc
      rw [← he.pc k] at h47
      omega
    refine Or.inl ⟨k, (he.locOut k hns (by decide)).symm.trans ht, ?_⟩
    rcases hpc with ⟨h26, hold⟩ | h27
    · have e := hr.1 ((he.pc k).symm.trans h26)
      exact Or.inl ⟨e, (hO k e).2 hold⟩
    · rw [he.pc k] at h27
      exact Or.inr (hr.2.1 h27)

/-- A thread on a wake list or a drainer's chain is a WAKING worker. -/
theorem listed_waking (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hl : (∃ d M, Chain (WSucc c) (c.g "whead" d) M ∧ τ ∈ M) ∨
          (∃ k M, Chain (WSucc c) (droot (c.cpu k)) M ∧ τ ∈ M)) :
    Scheduler.Loop.isWorker τ ∧ c.g "state" τ = WAKING := by
  obtain ⟨a, ha, he, -, Q, L, hJ, hW, hS, h2, hLQ⟩ := rel_reach hn h
  have hmL : L.mem τ := by
    rcases hl with ⟨d, M, hc, hm⟩ | ⟨k, M, hc, hm⟩
    · have e := Chain.unique (R := WSucc c) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hc (hW.chH d)
      exact Or.inl ⟨d, e ▸ hm⟩
    · have e := Chain.unique (R := WSucc c) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hc (hW.chD k)
      exact Or.inr ⟨k, e ▸ hm⟩
  exact ⟨(hLQ τ hmL).1, ((hS τ).1 hmL).1⟩

/-- No thread is on a FIFO twice, within one or across two. -/
theorem queues_separate (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (i i' : Nat)
    (M M' : List Nat) (hc : Chain (Nx c.g) (c.g "qhead" i) M)
    (hc' : Chain (Nx c.g) (c.g "qhead" i') M') :
    M.Nodup ∧ ∀ τ, τ ∈ M → τ ∈ M' → i = i' := by
  obtain ⟨a, -, -, -, Q, L, hJ, -⟩ := rel_reach hn h
  have e := Chain.unique (R := Nx c.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc (hJ.qs.chain i)
  have e' := Chain.unique (R := Nx c.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc' (hJ.qs.chain i')
  subst e; subst e'
  exact ⟨hJ.qs.nodup i, fun τ => hJ.qs.disj i i' τ⟩

/-- No thread is on a wake list twice, on two lists, or on a list and
a drainer's chain. -/
theorem lists_separate (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (d d' : Nat)
    (k : Fin n) (M M' D : List Nat) (hc : Chain (WSucc c) (c.g "whead" d) M)
    (hc' : Chain (WSucc c) (c.g "whead" d') M') (hD : Chain (WSucc c) (droot (c.cpu k)) D) :
    M.Nodup ∧ (∀ τ, τ ∈ M → τ ∈ M' → d = d') ∧ ∀ τ, τ ∈ M → τ ∉ D := by
  obtain ⟨a, -, -, -, Q, L, -, hW, -⟩ := rel_reach hn h
  have e := Chain.unique (R := WSucc c) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hc (hW.chH d)
  have e' := Chain.unique (R := WSucc c) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hc' (hW.chH d')
  have eD := Chain.unique (R := WSucc c) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hD (hW.chD k)
  subst e; subst e'; subst eD
  exact ⟨hW.nodH d, fun τ => hW.HH d d' τ, fun τ => hW.HD d k τ⟩

/-- Two CPUs inside the lock section of one queue are one CPU. -/
theorem lock_exclusive (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k k' : Fin n)
    (hk : inCrit (c.cpu k)) (hk' : inCrit (c.cpu k')) (hq : lq (c.cpu k) = lq (c.cpu k')) :
    k = k' := by
  obtain ⟨a, -, -, -, Q, L, hJ, -⟩ := rel_reach hn h
  exact hJ.lock.mutex k k' hk hk' hq

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3.context_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_running
/-- info: 'Scheduler.Whole3.owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_unique
/-- info: 'Scheduler.Whole3.current_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms current_running
/-- info: 'Scheduler.Whole3.preempt_one_at_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preempt_one_at_switch
/-- info: 'Scheduler.Whole3.idle_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idle_honest
/-- info: 'Scheduler.Whole3.runnable_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runnable_queued
/-- info: 'Scheduler.Whole3.queued_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queued_runnable
/-- info: 'Scheduler.Whole3.waking_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waking_held
/-- info: 'Scheduler.Whole3.listed_waking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms listed_waking
/-- info: 'Scheduler.Whole3.queues_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queues_separate
/-- info: 'Scheduler.Whole3.lists_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_separate
/-- info: 'Scheduler.Whole3.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

end Scheduler.Whole3
