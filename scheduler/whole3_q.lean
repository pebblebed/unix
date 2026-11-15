-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_qs
import scheduler.whole3_thm

/-!
# scheduler/whole3_q.lean

The third family's twin of scheduler/whole2_q.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

The requeue beside the loop (PLAN.md, "Lending", (d); row B1b, G5):
scheduler/whole3_thm.lean's theorems and scheduler/runqueue2_thm.lean's
`requeue_moves`, of every state the joined system reaches.

The system is scheduler/whole3_qa.lean's `Joint n m` with `JReach`:
scheduler/whole3.lean's program on `n` CPUs and `m` agents, each
forever calling `sched_requeue` of scheduler/runqueue2.lean on some
thread and some level, on the same store and the same queue locks. An
agent is a thread in its own code (the lending walk); it is no CPU of
the loop, and to scheduler/loop.lean's program its steps are no steps.

    qi_reach      every reachable state has the invariant `QI`
                  (whole3_qa.lean) against a state loop.lean's program
                  reaches: a step of the program keeps it
                  (whole3_qp.lean), and a step of a requeue
                  (whole3_qs.lean)

Then whole3_thm.lean's twelve, in a namespace of their own
(`Scheduler.Whole3Q`), the statements the same but for three:

* `runnable_queued` gains a case: a RUNNABLE worker is on a FIFO,
  popped by a pick about to claim it, or in mid-move by a requeue
  (off its level's list and not yet on the level asked).
* `lock_exclusive` is of CPUs and agents alike: two of either kind
  inside the section of one queue are one.
* `queued_runnable`, `idle_honest` and `queues_separate` speak of the
  same chains; a requeue's unlinked thread is on none.

And the requeue's own:

    requeue_moves   `RunQueue2.Requeued` of the agents, as
                    runqueue2_thm.lean states it of that module's own
                    program: at either release that returns 1, the
                    thread is RUNNABLE on the list of the level asked,
                    of the queue locked, and `qof` and `qlv` say so.
                    That a requeue returning 0 wrote no list word is
                    scheduler/runqueue2_zero.lean's, of the listing.

Not here: the loop's bounds (whole3_live) and the two liveness
guarantees over this system, where a requeue's tenure of a queue lock
is a wait the rankings do not count (PLAN.md, row B1b, G7); x86-TSO
(loop_tso3 is of the loop's program alone).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.RunQueue2 (NPRIO CpuOK)

variable {n m : Nat}

/-! ## Every reachable state -/

/-- Initially: the loop's initial state, no source. -/
theorem qi_init : QI (jinit n m) (init n) (fun _ => [])
    { LH := fun _ => [], LD := fun _ => [] } := by
  have hmv : ∀ τ, ¬ (srcOf (jinit n m).ag).moving τ := by
    rintro τ ⟨j, hj⟩; simp [jinit, RunQueue2.moving] at hj
  exact {
    ra := Reach.refl
    e := E_init
    o := fun k h => by simp [jinit, init] at h
    jq := (JQF_none.2 JQ_init).src_congr
      (fun i => ⟨fun ⟨j, hj⟩ => by simp [jinit, RunQueue2.stale] at hj, False.elim⟩)
      (fun q t => ⟨fun ⟨j, hj, _⟩ => by simp [jinit, RunQueue2.holding] at hj, False.elim⟩)
    jw := JW_init
    s := fun τ => ⟨fun hm => by simp [Lists.mem] at hm, fun _ => rfl⟩
    j2 := fun τ => by
      refine ⟨fun h0 => absurd rfl h0, ?_⟩
      rintro (⟨i, hi⟩ | ⟨k, hk⟩ | hm | hm)
      · simp at hi
      · have := hk.2.2; simp [jinit, init] at this
      · simp [Lists.mem] at hm
      · exact absurd hm (hmv τ)
    lqc := fun τ hm => by simp [Lists.mem] at hm
    mv := fun τ hτ => absurd hτ (hmv τ)
    jd := (JDF_none.2 JD_init).ex_mono (fun i τ hτ => by simp at hτ) (fun b _ hb => hb.elim)
      (fun τ hτ => hτ.elim) (fun τ hτ => hτ.elim)
    jp := ⟨fun c τ hu => by simp [jinit, init, unlPop] at hu,
      fun c τ hl => by simp [jinit, init, linkX] at hl⟩
    ag := fun j => by
      simp [RunQueue2.cpuOK_iff, jinit, RunQueue2.found, RunQueue2.notFound]
    rng := fun j => by simp [jinit]
    alk := ⟨fun j => by
        simp [jinit, RunQueue2.LockCpu, RunQueue2.holding, RunQueue2.freshSv, RunQueue2.inCrit],
      fun j j' _ hj => by simp [jinit, RunQueue2.holding] at hj⟩
    mvU := fun j j' τ hj => by simp [jinit, RunQueue2.moving] at hj }

/-- **Every state the joined system reaches** has the invariant,
against a state scheduler/loop.lean's program reaches. -/
theorem qi_reach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) :
    ∃ a Q L, QI x a Q L := by
  induction h with
  | init => exact ⟨_, _, _, qi_init⟩
  | step _ hs ih =>
    obtain ⟨a, Q, L, hq⟩ := ih
    cases hs with
    | prog k v => exact hq.pstep hn k v
    | agent j v hne =>
      obtain ⟨Q', hq'⟩ := hq.astep hn j v hne
      exact ⟨a, Q', L, hq'⟩
    | call j hp => exact ⟨a, Q, L, hq.acall j hp⟩

/-- info: 'Scheduler.Whole3.qi_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qi_reach

end Scheduler.Whole3

namespace Scheduler.Whole3Q
open Model Scheduler.Fifo Scheduler.Whole3
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.RunQueue2 (NPRIO)

variable {n m : Nat} {x : Joint n m}

/-! ## The loop's theorems, of the program with requeues beside it -/

/-- A thread whose context is on a CPU (past init) is RUNNING. -/
theorem context_running (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (k : Fin n)
    (hpc : 4 ≤ (x.p.cpu k).pc) : x.p.g "state" (runQ (x.p.cpu k)) = RUNNING := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn hq.ra).1
  have hpa : 4 ≤ (a.cpu k).pc := by
    rw [hq.e.pc k]
    by_cases hlt : (x.p.cpu k).pc < 249
    · exact (phi_roles _ hlt).2.2.2.2.2.1 hpc
    · rw [phi_big (by omega)]; omega
  rw [← run_eq hq.e k]
  exact state_of_abs hq.s (hI.context_running k hpa) (by decide)

/-- A worker has at most one owner among the CPUs. -/
theorem owner_unique (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (k k' : Fin n) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (h1 : ownsQ x.p.g (x.p.cpu k) τ)
    (h2 : ownsQ x.p.g (x.p.cpu k') τ) : k = k' := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  exact (Scheduler.Loop.bound_reach hn hq.ra).1.owner_unique k k' τ hw (owns_of hq.e k h1)
    (owns_of hq.e k' h2)

/-- A CPU whose `current` names a thread has that thread RUNNING. -/
theorem current_running (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (k : Fin n)
    (hne : x.p.g "current" k.val ≠ 0) : x.p.g "state" (x.p.g "current" k.val) = RUNNING := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn hq.ra).1
  rw [← hq.e.word (w := "current") (by decide)] at hne ⊢
  exact state_of_abs hq.s (hI.current_running k hne) (by decide)

/-- Preemption is off (count exactly 1) at the switch. -/
theorem preempt_one_at_switch (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (k : Fin n)
    (hpc : (x.p.cpu k).pc = 192) : x.p.g "pcount" k.val = 1 := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn hq.ra).1
  rw [← hq.e.word (w := "pcount") (by decide)]
  exact hI.preempt_one_at_switch k (by rw [hq.e.pc k, hpc]; rfl)

/-- A CPU's idle thread is RUNNING, on no FIFO and on no wake list. -/
theorem idle_honest (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (k : Fin n)
    (hpc : 6 ≤ (x.p.cpu k).pc) :
    x.p.g "state" (k.val + 1) = RUNNING ∧
    (∀ i M, Chain (Nx x.p.g) (x.p.g "qhead" i) M → k.val + 1 ∉ M) ∧
    (∀ d M, Chain (WSucc x.p) (x.p.g "whead" d) M → k.val + 1 ∉ M) := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn hq.ra).1
  have hpa : 6 ≤ (a.cpu k).pc := by
    rw [hq.e.pc k]
    by_cases hlt : (x.p.cpu k).pc < 249
    · exact (phi_roles _ hlt).2.2.2.2.2.2 hpc
    · rw [phi_big (by omega)]; omega
  obtain ⟨hs, hq0⟩ := hI.idle_honest k hpa
  refine ⟨state_of_abs hq.s hs (by decide), fun i M hc hm => ?_, fun d M hc hm => ?_⟩
  · have e := Chain.unique (R := Nx x.p.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc
      (hq.jq.qs.chain i)
    exact (hq.j2 _).2 (Or.inl ⟨i, e ▸ hm⟩) hq0
  · have e := Chain.unique (R := WSucc x.p) (fun _ _ _ h1 h2 => hq.jw.succ_fun h1 h2) hc
      (hq.jw.chH d)
    exact (hq.j2 _).2 (Or.inr (Or.inr (Or.inl (Or.inl ⟨d, e ▸ hm⟩)))) hq0

/-! ## What the composition was for -/

/-- A RUNNABLE worker is on a FIFO, popped by a pick about to claim
it, or in mid-move by a requeue. -/
theorem runnable_queued (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (hs : x.p.g "state" τ = RUNNABLE) :
    (∃ i M, Chain (Nx x.p.g) (x.p.g "qhead" i) M ∧ τ ∈ M) ∨ (∃ k, popped (x.p.cpu k) τ) ∨
    ∃ j, RunQueue2.moving (x.ag j) τ := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn hq.ra).1
  have hnm : ¬ L.mem τ := fun hm => by
    rw [((hq.s τ).1 hm).1] at hs; simp [RUNNABLE, WAKING] at hs
  have hsa : a.g "state" τ = RUNNABLE := by rw [(hq.s τ).2 hnm]; exact hs
  rcases (hq.j2 τ).1 (hI.runnableInq τ hw hsa) with ⟨i, hi⟩ | hp | hm | hmv
  · exact Or.inl ⟨i, Q i, hq.jq.qs.chain i, hi⟩
  · exact Or.inr (Or.inl hp)
  · exact absurd hm hnm
  · exact Or.inr (Or.inr hmv)

/-- A thread on a FIFO, against the state of scheduler/loop.lean's
program: a worker, and RUNNABLE unless its enqueue has linked it and
not yet stored its state. -/
theorem on_fifo {a : Sys n} {Q : Nat → List Nat} {L : Lists n} (hq : QI x a Q L)
    (hI : Scheduler.Loop.Inv a) {τ : Nat} (hon : onQ Q τ) :
    Scheduler.Loop.isWorker τ ∧ (x.p.g "state" τ = RUNNABLE ∨ ∃ k, linked (x.p.cpu k) τ) := by
  have hinq : a.g "inq" τ ≠ 0 := (hq.j2 τ).2 (Or.inl hon)
  have hw : Scheduler.Loop.isWorker τ := by
    unfold Scheduler.Loop.isWorker
    exact Nat.lt_of_not_le fun hle => hinq (hI.inqIdle _ hle)
  refine ⟨hw, ?_⟩
  by_cases hmL : L.mem τ
  · obtain ⟨j, hj⟩ := (hq.lqc τ hmL).2.2 hon
    have hjp : (x.p.cpu j).pc = 101 ∨ (105 ≤ (x.p.cpu j).pc ∧ (x.p.cpu j).pc ≤ 108) := hj.2
    exact Or.inr ⟨j, hj.1, by omega⟩
  · rcases hI.inqS τ hw hinq with hr | ⟨j, (⟨ht, hpc⟩ | ⟨ht, hpc⟩) | ⟨hpp, hpc⟩⟩
    · exact Or.inl (by rw [← (hq.s τ).2 hmL]; exact hr)
    · have hjp := phi_eq_31 ((hq.e.pc j).symm.trans hpc)
      have hns : ¬ inScan (x.p.cpu j).pc := by unfold inScan; omega
      refine Or.inr ⟨j, ?_, by omega⟩
      rw [(hq.jq.cpu j).etA (by omega), ← hq.e.locOut j hns (by decide)]; exact ht
    · exfalso
      have := phi_ne_53 (x.p.cpu j).pc
      rw [← hq.e.pc j] at this
      rcases hpc with h | ⟨h, -⟩ <;> omega
    · have hjp := phi_eq_106 ((hq.e.pc j).symm.trans hpc)
      have hns : ¬ inScan (x.p.cpu j).pc := by unfold inScan; omega
      refine Or.inr ⟨j, ?_, by omega⟩
      rw [(hq.jq.cpu j).etC (by omega), ← hq.e.locOut j hns (by decide)]; exact hpp

/-- A thread on a FIFO is a worker, and RUNNABLE unless its enqueue
has linked it and not yet stored its state. -/
theorem queued_runnable (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (i τ : Nat) (M : List Nat)
    (hc : Chain (Nx x.p.g) (x.p.g "qhead" i) M) (hm : τ ∈ M) :
    Scheduler.Loop.isWorker τ ∧ (x.p.g "state" τ = RUNNABLE ∨ ∃ k, linked (x.p.cpu k) τ) := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn hq.ra).1
  have e := Chain.unique (R := Nx x.p.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc
    (hq.jq.qs.chain i)
  exact on_fifo hq hI ⟨i, e ▸ hm⟩

/-- A WAKING worker is held by the CPU that won its compare-and-swap
and has not yet enqueued or pushed it, or is on a wake list or a
drainer's chain. -/
theorem waking_held (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (hs : x.p.g "state" τ = WAKING) :
    (∃ k, wakingQ (x.p.cpu k) τ) ∨ (∃ d M, Chain (WSucc x.p) (x.p.g "whead" d) M ∧ τ ∈ M) ∨
    (∃ k M, Chain (WSucc x.p) (droot (x.p.cpu k)) M ∧ τ ∈ M) := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn hq.ra).1
  by_cases hmL : L.mem τ
  · rcases hmL with ⟨d, hd⟩ | ⟨k, hk⟩
    · exact Or.inr (Or.inl ⟨d, L.LH d, hq.jw.chH d, hd⟩)
    · exact Or.inr (Or.inr ⟨k, L.LD k, hq.jw.chD k, hk⟩)
  · have hsa : a.g "state" τ = WAKING := by rw [(hq.s τ).2 hmL]; exact hs
    obtain ⟨k, ht, hpc⟩ := hI.wakO τ hw hsa
    have hlt : (x.p.cpu k).pc < 249 := by
      apply Classical.byContradiction
      intro hge
      have := hq.e.pc k
      rw [phi_big (by omega)] at this
      omega
    have hr := phi_wake _ hlt
    have hns : ¬ inScan (x.p.cpu k).pc := by
      intro hsc
      have h47 := hr.2.2 hsc
      rw [← hq.e.pc k] at h47
      omega
    refine Or.inl ⟨k, (hq.e.locOut k hns (by decide)).symm.trans ht, ?_⟩
    rcases hpc with ⟨h26, hold⟩ | h27
    · have e := hr.1 ((hq.e.pc k).symm.trans h26)
      exact Or.inl ⟨e, (hq.o k e).2 hold⟩
    · rw [hq.e.pc k] at h27
      exact Or.inr (hr.2.1 h27)

/-- A thread on a wake list or a drainer's chain is a WAKING worker. -/
theorem listed_waking (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (τ : Nat)
    (hl : (∃ d M, Chain (WSucc x.p) (x.p.g "whead" d) M ∧ τ ∈ M) ∨
          (∃ k M, Chain (WSucc x.p) (droot (x.p.cpu k)) M ∧ τ ∈ M)) :
    Scheduler.Loop.isWorker τ ∧ x.p.g "state" τ = WAKING := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hmL : L.mem τ := by
    rcases hl with ⟨d, M, hc, hm⟩ | ⟨k, M, hc, hm⟩
    · have e := Chain.unique (R := WSucc x.p) (fun _ _ _ h1 h2 => hq.jw.succ_fun h1 h2) hc
        (hq.jw.chH d)
      exact Or.inl ⟨d, e ▸ hm⟩
    · have e := Chain.unique (R := WSucc x.p) (fun _ _ _ h1 h2 => hq.jw.succ_fun h1 h2) hc
        (hq.jw.chD k)
      exact Or.inr ⟨k, e ▸ hm⟩
  exact ⟨(hq.lqc τ hmL).1, ((hq.s τ).1 hmL).1⟩

/-- No thread is on a FIFO twice, within one or across two. -/
theorem queues_separate (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (i i' : Nat)
    (M M' : List Nat) (hc : Chain (Nx x.p.g) (x.p.g "qhead" i) M)
    (hc' : Chain (Nx x.p.g) (x.p.g "qhead" i') M') :
    M.Nodup ∧ ∀ τ, τ ∈ M → τ ∈ M' → i = i' := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have e := Chain.unique (R := Nx x.p.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc
    (hq.jq.qs.chain i)
  have e' := Chain.unique (R := Nx x.p.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2) hc'
    (hq.jq.qs.chain i')
  subst e; subst e'
  exact ⟨hq.jq.qs.nodup i, fun τ => hq.jq.qs.disj i i' τ⟩

/-- No thread is on a wake list twice, on two lists, or on a list and
a drainer's chain. -/
theorem lists_separate (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (d d' : Nat) (k : Fin n)
    (M M' D : List Nat) (hc : Chain (WSucc x.p) (x.p.g "whead" d) M)
    (hc' : Chain (WSucc x.p) (x.p.g "whead" d') M') (hD : Chain (WSucc x.p) (droot (x.p.cpu k)) D) :
    M.Nodup ∧ (∀ τ, τ ∈ M → τ ∈ M' → d = d') ∧ ∀ τ, τ ∈ M → τ ∉ D := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hW := hq.jw
  have e := Chain.unique (R := WSucc x.p) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hc (hW.chH d)
  have e' := Chain.unique (R := WSucc x.p) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hc' (hW.chH d')
  have eD := Chain.unique (R := WSucc x.p) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hD (hW.chD k)
  subst e; subst e'; subst eD
  exact ⟨hW.nodH d, fun τ => hW.HH d d' τ, fun τ => hW.HD d k τ⟩

/-- Two inside the lock section of one queue are one: two CPUs, a CPU
and an agent (never), two agents. -/
theorem lock_exclusive (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) :
    (∀ k k' : Fin n, inCrit (x.p.cpu k) → inCrit (x.p.cpu k') →
       lq (x.p.cpu k) = lq (x.p.cpu k') → k = k') ∧
    (∀ (k : Fin n) (j : Fin m), inCrit (x.p.cpu k) → RunQueue2.inCrit (x.ag j) →
       lq (x.p.cpu k) ≠ (x.ag j).l "q") ∧
    (∀ j j' : Fin m, RunQueue2.inCrit (x.ag j) → RunQueue2.inCrit (x.ag j') →
       (x.ag j).l "q" = (x.ag j').l "q" → j = j') := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  exact ⟨fun k k' hk hk' e => hq.jq.lock.mutex k k' hk hk' e, fun k j hk hj => hq.excl hk hj,
    fun j j' hj hj' e => hq.aexcl hj hj' e⟩

/-! ## The requeue's own -/

/-- **A requeue that returns 1 has its thread RUNNABLE on the list
asked**, runqueue2_thm.lean's `requeue_moves`, of the agents beside
the loop: at either release that returns 1 (pc 28, already at the
level; pc 59, moved), `t` is on the list of level `p` of queue `q`,
the lock's queue, `qof` and `qlv` say so, and it is RUNNABLE. -/
theorem requeue_moves (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) : RunQueue2.Requeued x.sa := by
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn hq.ra).1
  intro j hp
  have hp' : (x.ag j).pc = 28 ∨ (x.ag j).pc = 59 := hp
  show RunQueue2.onFifo x.sa ((x.ag j).l "q" * NPRIO + (x.ag j).l "p") ((x.ag j).l "t") ∧
    x.p.g "qof" ((x.ag j).l "t") = (x.ag j).l "q" + 1 ∧
    x.p.g "qlv" ((x.ag j).l "t") = (x.ag j).l "p" ∧ x.p.g "state" ((x.ag j).l "t") = RUNNABLE
  have hK := hq.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hpl : (x.ag j).l "p" < NPRIO := hK.pRq (by omega)
  -- on the list asked, its words saying so
  have key : (x.ag j).l "t" ∈ Q ((x.ag j).l "q" * NPRIO + (x.ag j).l "p") ∧
      x.p.g "qof" ((x.ag j).l "t") = (x.ag j).l "q" + 1 ∧
      x.p.g "qlv" ((x.ag j).l "t") = (x.ag j).l "p" := by
    rcases hp' with h28 | h59
    · have hon := hq.ag_on j (Or.inl ⟨by omega, by omega⟩)
      have hsame := hK.same h28
      rw [hsame] at hon
      exact ⟨hon.2, hK.ofRq (by omega), hsame⟩
    · have hl := hK.last (by omega)
      have hm : (x.ag j).l "t" ∈ Q ((x.ag j).l "q" * NPRIO + (x.ag j).l "p") := by
        rw [← hK.iIns (by omega)]; exact mem_of_getLast? hl
      have hnl : ∀ c, ¬ linkX (x.p.cpu c) ((x.ag j).l "t") := by
        intro c hlc
        obtain ⟨hm', hcr0⟩ := hq.jq.linked_mem hlc
        have e := hq.jq.qs.disj _ _ _ hm' hm
        exact hq.no_cr hcr hpl (e ▸ hcr0)
      have hnx : ¬ (exOf x.ag).link ((x.ag j).l "t") := by
        rintro ⟨j', hj'⟩
        have hr' := (hq.rng j').2
        have hpc' := hj'.2
        have hl' := (hq.ag j').last (by omega)
        rw [hj'.1] at hl'
        have e := hq.jq.qs.disj _ _ _ (mem_of_getLast? hl') hm
        rw [(hq.ag j').iIns (by omega)] at e
        have hq' := (idx_inj ((hq.ag j').pRq (by omega)) hpl e).1
        have ej := hq.aexcl (j := j') (j' := j) (by unfold RunQueue2.inCrit; omega) hcr hq'
        subst ej; omega
      obtain ⟨m1, m2⟩ := hq.jd.memOf _ _ _ hpl hm hnl hnx
      exact ⟨hm, m1, m2⟩
  obtain ⟨hm, hof, hlv⟩ := key
  refine ⟨⟨Q _, hq.jq.qs.chain _, hm⟩, hof, hlv, ?_⟩
  rcases (on_fifo hq hI ⟨_, hm⟩).2 with hr | ⟨c, hc1, hc2⟩
  · exact hr
  · exfalso
    have hl := (hq.jq.cpu c).last (by omega)
    rw [hc1] at hl
    have e := hq.jq.qs.disj _ _ _ (mem_of_getLast? hl) hm
    exact hq.no_cr hcr hpl (e ▸ (hq.jq.cpu c).cr_ei (by omega))

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3Q.context_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_running
/-- info: 'Scheduler.Whole3Q.owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_unique
/-- info: 'Scheduler.Whole3Q.current_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms current_running
/-- info: 'Scheduler.Whole3Q.preempt_one_at_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preempt_one_at_switch
/-- info: 'Scheduler.Whole3Q.idle_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idle_honest
/-- info: 'Scheduler.Whole3Q.runnable_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runnable_queued
/-- info: 'Scheduler.Whole3Q.queued_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queued_runnable
/-- info: 'Scheduler.Whole3Q.waking_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waking_held
/-- info: 'Scheduler.Whole3Q.listed_waking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms listed_waking
/-- info: 'Scheduler.Whole3Q.queues_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queues_separate
/-- info: 'Scheduler.Whole3Q.lists_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_separate
/-- info: 'Scheduler.Whole3Q.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive
/-- info: 'Scheduler.Whole3Q.requeue_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms requeue_moves

end Scheduler.Whole3Q
