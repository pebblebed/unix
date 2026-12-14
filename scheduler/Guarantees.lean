-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.root_fair3
import scheduler.whole3_qf
import scheduler.whole3_pass
import scheduler.loop_irq3
import scheduler.loop_step
import scheduler.sleepq_inv
import scheduler.sleepq_count
import scheduler.runqueue2_thm
import scheduler.runqueue2_bound
import scheduler.runqueue3_thm
import scheduler.runqueue3_bound
import scheduler.wakebatch_irq
import scheduler.whole4_thm
import scheduler.whole4_pass
import scheduler.loop_ipi4
import scheduler.loop_mark4
import scheduler.whole4_live_tso
import scheduler.whole4_jz
import scheduler.whole4_jo
import scheduler.whole4_jk
import scheduler.whole4_jh

/-!
# scheduler/Guarantees.lean

The index of scheduler/INVARIANTS.md's Guarantees (PLAN.md, grain X4),
in the form of the root's Guarantees.lean, which says what such an
index is: for each Guarantee in that file's order, its text in a
comment, each theorem cited as backing a part of it restated in full
with the original as its proof, and an entry of the table `index`
with a status, the theorems, the instance, the trusted links and what
is not covered, a sentence each.

It is an index and an audit, not a composition. Every theorem cited is
of a test program of this directory's bodies (the loop of `loop.lean`
alone, the run queues of `runqueue2.lean`, the sleep queues of
`sleepq.lean`, the wake list of `wakebatch.lean`, or `whole3.lean`'s
loop with the real pick, enqueue, push and drain in its calls), with
`choose` standing for the callers, not of the linked kernel. Bounds
count model steps of the CPUs waited on, and where a Guarantee speaks
of an interrupt the theorem has a discipline on the schedules in its
place (`model/Pace.lean`: the tick's clock, the reschedule interrupt's
clock), which the kernel's schedules are read, not proved, to obey.
The cited theorems are headline ones; an omission under-claims.

The build prints the count of each status (`#eval` at the end).
-/

namespace Scheduler.Guarantees

/-- How much of a Guarantee the cited theorems state. -/
inductive Status where
  | backed
  | backedInPart
  | notBacked
  deriving DecidableEq, Repr

/-- One Guarantee's entry, a row of `index`. -/
structure Row where
  guarantee : String
  status : Status
  theorems : List Lean.Name
  «instance» : List String
  trusted : List String
  notCovered : List String

/-- The instance most theorems here are of: `whole3.lean`'s program. -/
def whole3 : String :=
  "whole3.lean's `prog`: the loop of loop.lean with runqueue2.lean's pick and enqueue and wakebatch.lean's push and drain in its calls, on n CPUs with n ≤ NCPU, twelve threads, NPRIO = 4, from `init n`; a test program whose threads' work is arrivals picked by `choose`, not the linked kernel; NOT the running kernel's text since G8p's flip of 2026-11-16: the kernel's enqueue is runqueue3.lean's sched_enqueue_lent (the level read under the queue's lock). The loop with that enqueue is whole4.lean's `prog` (the instance `whole4`), which refines this one (whole4_r.lean, refines); since G8p's L3 (2026-11-28) only Starvation freedom among peers and Wake lists are drained (its takes and its count of passes) cite this instance, with the reason in their rows (PLAN.md, G8p, L3b, cut); since PEB-1099's S7 runqueue.c is the pop and the pick alone: no C is printed from runqueue2.lean's enqueue or requeue"

/-- The loop the kernel runs: `whole4.lean`'s program. -/
def whole4 : String :=
  "whole4.lean's `prog`: whole3.lean's loop with runqueue3.lean's enqueue (sched_enqueue_lent: the exchange of qof, the base read and the lending counts scanned under the queue's lock) at its three sites, 284 instructions, on n CPUs with n ≤ NCPU, twelve threads, NPRIO = 4, from `init n`, lending off (the program writes no lending count, and has no requeue: the kernel lends and requeues beside this loop since the lending switch, PEB-1099, 2026-12-04, which no theorem here has); the text the kernel's loop runs since G8p's flip, as a test program whose threads' work is arrivals picked by `choose`"

/-! ## 1. Liveness

> Liveness. If a thread is runnable on one of a CPU's run queues, then
> within TS + INTR_OFF_MAX + CORE_MAX + 2 * S that CPU has claimed a
> thread that was runnable, to switch to it in the same pass, or the
> queue is empty, each thread that was on it claimed by another CPU's
> pick. [...] The thread claimed is the oldest of the best level of
> the queue it is taken from. This holds regardless of priority.
-/

open Model Scheduler.Whole4 in
/-- root_live4.lean, `claim_bounded`: while CPU `d`'s queue `qOf d pin`
is starved (it holds a thread of a level the thread `d` runs yields
to: its own level or a better one, any level if `d` runs its idle
thread; and `d` has claimed none), the steps of the CPUs `d` awaits
are at most LIVE_MAX n TS, on the tick's schedules (`sched TS`, with
the online-count clause). -/
theorem liveness_claim_bounded {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (pin : Bool) {TS : Nat} {m0 m : Clock n} (hr : PReach prog (sched TS) m0 (init n) m s)
    {σ : Trace n} {c : Nat} (hd : Paced prog (sched TS) m s σ)
    (ha : Awaited prog (Starved d (qOf d pin)) (Aw d) s σ c) : c ≤ LIVE_MAX n TS :=
  Scheduler.Whole4.claim_bounded hn d pin hr hd ha

open Model Scheduler.Whole4 in
/-- root_live4.lean, `claim_in_pass`: a CPU that will claim in this
pass does so within SCHED_MAX n. -/
theorem liveness_claim_in_pass {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (pin : Bool) {TS : Nat} {m0 m : Clock n} (hr : PReach prog (sched TS) m0 (init n) m s)
    (hA : willClaim pin (s.cpu d)) {σ : Trace n} {c : Nat} (hd : Paced prog (sched TS) m s σ)
    (ha : Awaited prog (Starved d (qOf d pin)) (Aw d) s σ c) : c ≤ SCHED_MAX n :=
  Scheduler.Whole4.claim_in_pass hn d pin hr hA hd ha

open Model Scheduler.Whole4 in
/-- root_live4.lean, `pick_best`: at its pop the pick holds the head
of the best level's list that is not empty, the lists read under the
queue's lock. -/
theorem liveness_pick_best {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach prog (init n) s) (d : Fin n) (hp : (s.cpu d).pc = 188) :
    (s.cpu d).l "next" ≠ 0 ∧ (s.cpu d).l "lvl" < 4 ∧
    s.g "qhead" ((s.cpu d).l "q" * 4 + (s.cpu d).l "lvl") = (s.cpu d).l "next" ∧
    ∀ j, j < (s.cpu d).l "lvl" → s.g "qhead" ((s.cpu d).l "q" * 4 + j) = 0 :=
  Scheduler.Whole4.pick_best hn h d hp

/-- The loop with lenders beside it: the instance of the theorems
named `joint_*`. -/
def whole4L : String :=
  "whole4 with lenders (the theorems named joint_*): scheduler/whole4_la.lean's joined system (`Joint n m`): whole4.lean's prog on n ≤ NCPU := 4 CPUs and m lenders, any number, each forever on runqueue3.lean's listing held to the lender's path (it chooses a thread, moves one of its lending counts by an add and calls sched_relevel(t, 0), the requeue sched_requeue_lent with its look), on one store and the same queue locks; NWORK := 8 workers, NPRIO := 4, SC; a step is a CPU's or a lender's (`jact`), and the bounds count the steps of the CPUs and lenders waited on (`JAw`), at n + m parties at a lock, with a lender's tenure (LENDER_TENURE_MAX = 69) for a ticket's and nothing charged for the lock-order checker (`LPLAIN`)"

/-- What the joined system's disciplines and count assume of the
kernel. -/
def readL : String :=
  "of the joined system, read and not proved: that the kernel's schedules are the disciplines' (jtick, jsched with smp_online() ≥ 1, jresched); that a CPU's clock may count a lender's steps, a lender of the model being a party of its own where the kernel's is a CPU inside the lender's bracket (scheduler/lender_prims.h, trusted: masked, one a CPU), so the kernel's instance is m = n; and the count of n + m parties at a lock where the kernel has at most n, an over-count of about twice; and that the kernel's lender is the model's, which makes one add to a lending count and then its call, where the kernel's lock (concurrency/lend.c) makes two adds before one call when a loan replaces a worse one, and calls having made none when the loan in place is as good (Linear PEB-1192)"

open Scheduler.Whole4 in
/-- whole4_jv.lean, `joint_claim_bounded`: root liveness of the loop
with lenders beside it, at most LIVE_MAX_L (n + m) TS steps of those
the CPU waits on. -/
theorem liveness_joint_claim_bounded {n m : Nat} : JointClaimBounded n m := joint_claim_bounded

open Scheduler.Whole4 in
/-- whole4_jv.lean, `joint_claim_in_pass`: from a pass with the
queue's round ahead, SCHED_MAX_L (n + m). -/
theorem liveness_joint_claim_in_pass {n m : Nat} : JointClaimInPass n m := joint_claim_in_pass

open Scheduler.Whole4 in
/-- whole4_ju.lean, `joint_pick_best`: pick_best's conclusion, of the
loop with lenders. -/
theorem liveness_joint_pick_best {n m : Nat} : JointPickBest n m := joint_pick_best

open Scheduler.Whole4 in
/-- whole4_ju.lean, `joint_claimed_running`: a thread just claimed is
RUNNING, of the loop with lenders. -/
theorem liveness_joint_claimed_running {n m : Nat} : JointClaimedRunning n m :=
  joint_claimed_running

open Scheduler.Whole4 in
/-- whole4_jo.lean, `joint_lent_queued`: with lenders, a thread whose
`qof` names a queue stands at its lent level whenever no party is
inside a window of it. -/
theorem liveness_joint_lent_queued {n m : Nat} : JointLentQueued n m := joint_lent_queued

open Scheduler.Whole4 in
/-- whole4_jo.lean, `joint_lent_on_list`: the same of the list a
thread is on. -/
theorem liveness_joint_lent_on_list {n m : Nat} : JointLentOnList n m := joint_lent_on_list

open Scheduler.Whole4 in
/-- whole4_jz.lean, `joint_wake_enter_bounded`: a CPU whose
reschedule clock is running is at its pass's entry within
SCHED_MAX_L (n + m) + IPI + WORK_L (n + m) + 1, with lenders. -/
theorem wakeup_joint_enter_bounded {n m : Nat} : JointWakeEnterBounded n m :=
  joint_wake_enter_bounded

open Scheduler.Whole4 in
/-- whole4_jz.lean, `joint_listed_enter_bounded`: the same of a CPU
with a thread listed or left over, outside its drain. -/
theorem drained_joint_listed_enter_bounded {n m : Nat} : JointListedEnterBounded n m :=
  joint_listed_enter_bounded

open Scheduler.Whole4 in
/-- whole4_jy.lean, `joint_drain_bounded`: from a pass's entry the
drain is over within DRAIN_MAX_L (n + m) steps of those the CPU
waits on, with lenders, on any schedule. -/
theorem wakeup_joint_drain_bounded {n m : Nat} : JointDrainBounded n m := joint_drain_bounded

open Scheduler.Whole4 in
/-- whole4_js.lean, `joint_enter_bounded`: the tick brings a CPU to
its drain within ENTER_MAX_L (n + m) TS, with lenders. -/
theorem tick_joint_enter_bounded {n m : Nat} : JointEnterBounded n m := joint_enter_bounded

open Scheduler.Whole4 in
/-- whole4_js.lean, `joint_arrival_bounded`: from outside schedule,
TS + WORK_L (n + m) + 1. -/
theorem tick_joint_arrival_bounded {n m : Nat} : JointArrivalBounded n m := joint_arrival_bounded

open Model Scheduler.Whole4 in
/-- whole4_limit.lean, `limit_is`: from the limit's end to the
selection's, a pass's limit `lw` is the last level if the CPU runs
its idle thread or the pass was not entered with SCHED_YIELD, and
else the level of the thread the CPU runs, by its base and its
lending counts. Of the loop ALONE. -/
theorem liveness_limit_is {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach prog (init n) s) (d : Fin n)
    (hp : 157 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 206) :
    ((runQ (s.cpu d) = d.val + 1 ∨ (s.cpu d).l "st" ≠ 1) → (s.cpu d).l "lw" = 3) ∧
    ((runQ (s.cpu d) ≠ d.val + 1 ∧ (s.cpu d).l "st" = 1) →
      Scheduler.RunQueue3.Lvl s.g (runQ (s.cpu d)) ((s.cpu d).l "lw")) :=
  Scheduler.Whole4.limit_is hn h d hp

open Model Scheduler.Whole4 in
/-- root_live4.lean, `pick_within`: the list a pick pops is of a level
within its pass's limit. -/
theorem liveness_pick_within {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach prog (init n) s) (d : Fin n) (hp : (s.cpu d).pc = 188) :
    (s.cpu d).l "lvl" ≤ (s.cpu d).l "lw" :=
  Scheduler.Whole4.pick_within hn h d hp

def liveness : Row where
  guarantee := "Liveness"
  status := .backedInPart
  theorems := [``Scheduler.Whole4.claim_bounded, ``Scheduler.Whole4.claim_in_pass,
    ``Scheduler.Whole4.pick_best, ``Scheduler.Whole4.limit_is, ``Scheduler.Whole4.pick_within,
    ``Scheduler.Whole4.pick_none, ``Scheduler.Whole4.joint_claim_bounded,
    ``Scheduler.Whole4.joint_claim_in_pass, ``Scheduler.Whole4.joint_pick_best,
    ``Scheduler.Whole4.joint_pick_within, ``Scheduler.Whole4.joint_pick_none,
    ``Scheduler.Whole4.joint_claimed_running, ``Scheduler.Whole4.joint_lent_queued,
    ``Scheduler.Whole4.joint_lent_on_list]
  «instance» := [whole4, whole4L,
    "on the schedules `sched TS` allows (loop_irq4.lean's tick clock plus smp_online() ≥ 1), counting the steps of the CPUs waited on (`Awaited`, `Paced`)"]
  trusted := ["arch/x86_64/INVARIANTS.md: the Tick and the return from interrupt honouring need-resched, read as the discipline `sched TS` and not proved to be it",
    readL,
    "scheduler/loop_prims.h and runqueue_prims.h: the primitives the emitted loop calls"]
  notCovered := [
    "The bound is LIVE_MAX n TS = 2 * SCHED_MAX n + TS + WORK n + 1 model steps of the CPUs waited on (10 043 + TS at n = 4), with nothing charged for the lock-order checker (the checked pass is its own theorem, The scheduler is bounded); that it is TS + INTR_OFF_MAX + CORE_MAX + 2 * S instructions is read, not proved.",
    "Of the loop the kernel runs since G8p's L3 (2026-11-28): root_live3.lean's three, of the loop before, stand and are no longer cited.",
    "The kernel's schedules being the tick discipline's is read, not proved: a schedule outside it has no bound (lax_runs_on). STRICT PRIORITY is in the proved program since the pick limited by level (Linear PEB-726): a pass entered with SCHED_YIELD by a thread other than the idle thread picks at that thread's level or a better one and at no other (pick_within with limit_is, of the loop alone), so a queued thread of a worse level than its CPU's running thread waits for it, by design, and claim_bounded and whole4_prio's prio_bounded are stated of a queue that holds a thread the running thread yields to (its own level or better; any level under the idle thread). Since 2026-12-02 (PEB-1137) the tick does not ask for a pass that could take nothing; that is trusted C's economy, no longer what keeps a worse level off the CPU.",
    "With lenders beside the loop the liveness goal is by the limit a pass READ, not by the running thread's level (whole4_jt.lean, JStarved; whole4_jp.lean, JPrioDue): the limit is read with no lock and a lender moves the running thread's lending counts, so a pass may read a stricter limit than the thread's level a moment later allows, and the count stops for that pass's selection. What the limit is beside lenders is not a theorem (limit_is is of the loop alone); joint_pick_within and joint_pick_none say what the pick does with whatever limit it read.",
    "\"Runnable on a queue\" is \"one of its four heads is not 0\"; that the linked kernel's queues are this program's is not a theorem.",
    "\"The thread claimed is the oldest of the best level\" is more than pick_best says and, of the kernel since the lending switch (PEB-1099, 2026-12-04), false in two ways. pick_best: the pop holds the head of the best level's list that is not empty, the lists read under the queue's lock. OLDEST: a lender moves a queued thread to the tail of another level's list, so a list's head can be a thread that entered the queue after the one behind it (of the loop alone the head is the list's oldest: whole4_prio.lean, fifo_step). BEST: between a lender's add to a thread's lending count and its relink of the thread, the thread stands on a worse level's list than its lent level, and a pick then takes a head that is not the best thread by lent level. OUTSIDE such windows a queued thread stands on its lent level's list (joint_lent_queued, joint_lent_on_list; whole4_jn.lean names the windows: a lender from its add to its store of qlv, an enqueue from its exchange of qof to its store of qlv; Linear PEB-1176). INSIDE a window nothing is said of the thread; each window ends within the lender's call's, the pass's or an arrival's enqueue's bound (lender_call_bounded, joint_pass_bounded, joint_work_bounded), and how many windows follow one another is not bounded.",
    "With lenders beside the loop (the kernel since the lending switch) the row's three have their twins of the joined system: joint_claim_bounded and joint_claim_in_pass with LIVE_MAX_L (n + m) TS = 2 * SCHED_MAX_L (n + m) + TS + WORK_L (n + m) + 1 and SCHED_MAX_L (n + m) for LIVE_MAX n TS and SCHED_MAX n, joint_pick_best with pick_best's conclusion word for word, and joint_claimed_running (Linear PEB-1179; on the tick's bounds with lenders, PEB-1180). The goal is the same: a queue's only thread in a lender's hands in mid-move leaves no head, and the goal is then not pending, as when another CPU's pick has emptied the queue.",
    "With lenders the bound by level is of one stay of a thread on one list and is under Starvation freedom among peers (joint_prio_bounded; PEB-1181). Not reached with lenders: a bound on a thread's total wait across requeues (PEB-1190); more than four CPUs, the kernel's MAX_CPUS being 8 (PEB-1177); x86-TSO, the joined system being SC (PEB-1182).",
    "Fixed at twelve threads and NPRIO = 4; no theorem is of more threads or levels."]

/-! ## 2. Starvation freedom among peers

> Starvation freedom among peers. A thread on a run queue with p
> threads ahead of it at its level is taken off the queue, to run,
> within (p + 2) * (TS + INTR_OFF_MAX + CORE_MAX + 2 * S), for as long
> as nothing outranks its level on that CPU [...]. A thread leaves a
> queue only by the pop of a pick that then claims it, and a thread is
> added to a level at its tail, so the levels are FIFOs in fact. [...]
> Under requeues (sched_requeue): a requeue moves a thread to the tail
> of another level of its queue, so the bound runs from the last
> instant the thread itself was enqueued or requeued, with p the
> threads ahead of it at its level at that instant; other threads'
> moves into its level land behind it. Proved [...] of the loop with
> requeues beside it, where whoever a CPU waits on is counted, a CPU or
> an agent inside a requeue.
-/

open Model Scheduler.Whole3 in
/-- root_fair3.lean, `peers_bounded`: a thread queued at a level with
p ahead of it waits at most (p + 2) * (LIVE_MAX n TS + 1). -/
theorem peers_bounded {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (pin : Bool) (lvl : Nat) (hlvl : lvl < 4) (τ : Nat) {TS : Nat} {m0 m : Clock n}
    (hr : PReach prog (sched TS) m0 (init n) m s) {Q : Nat → List Nat} (hJ : JQ s Q)
    {σ : Trace n} {c : Nat} (hd : Paced prog (sched TS) m s σ)
    (ha : Awaited prog (Queued d pin lvl τ) (Aw d) s σ c) :
    c ≤ (pos τ (Q (qOf d pin * 4 + lvl)) + 2) * (LIVE_MAX n TS + 1) :=
  Scheduler.Whole3.peers_bounded hn d pin lvl hlvl τ hr hJ hd ha

open Model Scheduler.Whole3 in
/-- root_fair3.lean, `leaves_by_pop`: a thread leaves a level only by
the pop of a pick. -/
theorem peers_leaves_by_pop {n : Nat} {s : Sys n} {Q Q' : Nat → List Nat} {L : Lists n}
    (hG : Good s Q L) (k : Fin n) (v : Nat) (hJ' : JQ (step prog s k v) Q') (i τ : Nat)
    (hτ : τ ∈ Q i) (hτ' : τ ∉ Q' i) :
    (s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = i ∧ (s.cpu k).l "next" = τ :=
  Scheduler.Whole3.leaves_by_pop hG k v hJ' i τ hτ hτ'

open Model Scheduler.Whole3 Scheduler.Whole3Q in
/-- whole3_qf.lean, `peers_bounded`: the same with requeues beside the
loop. On the joined system (whole3_qa.lean: the loop on n CPUs and m
agents each forever calling sched_requeue), a thread on a level with p
ahead of it, for as long as it stays there among peers, waits at most
(p + 2) * (LIVE_MAX (n + m) TS + 1) steps of those its CPU waits on,
CPUs and agents. -/
theorem peers_bounded_requeue {n m : Nat} {x : Joint n m} (hn : n ≤ Scheduler.Loop.NCPU)
    (d : Fin n) (pin : Bool) (lvl : Nat) (hlvl : lvl < 4) (τ : Nat) {TS : Nat} {c0 c : Clock n}
    (hr : Actors.PReach jstep (Scheduler.Whole3Q.sched TS) c0 (jinit n m) c x)
    {Q : Nat → List Nat} (hJ : JQF x.p Q (srcOf x.ag)) {σ : Actors.Trace (Actor n m)} {k : Nat}
    (hd : Actors.Paced jstep (Scheduler.Whole3Q.sched TS) c x σ)
    (ha : Actors.Awaited jstep (QueuedJ d pin lvl τ) (AwJ d) x σ k) :
    k ≤ (pos τ (Q (qOf d pin * 4 + lvl)) + 2) * (LIVE_MAX (n + m) TS + 1) :=
  Scheduler.Whole3Q.peers_bounded hn d pin lvl hlvl τ hr hJ hd ha

open Model Scheduler.Whole3 Scheduler.Whole3Q in
/-- whole3_qf.lean, `leaves_by_pop_or_requeue`: with requeues beside
the loop a thread leaves a level only by the pop of a pick, or by a
step of a requeue of that very thread. -/
theorem peers_leaves_requeue {n m : Nat} {x : Joint n m} {a : Sys n} {Q : Nat → List Nat}
    {L : Lists n} (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L) (hG : Good x.ag x.p Q L)
    (b : Actor n m) (v : Nat) {F' : Src} {Q' : Nat → List Nat}
    (hJ' : JQF (jstep x b v).p Q' F') (i τ : Nat) (hτ : τ ∈ Q i) (hτ' : τ ∉ Q' i) :
    (∃ k, b = .inl k ∧ (x.p.cpu k).pc = 149 ∧ (x.p.cpu k).l "pi" = i ∧
      (x.p.cpu k).l "next" = τ) ∨
    (∃ j, b = .inr j ∧ (x.ag j).l "t" = τ) :=
  Scheduler.Whole3Q.leaves_by_pop_or_requeue hn h hG b v hJ' i τ hτ hτ'

open Model Scheduler.Whole3 Scheduler.Whole3Q in
/-- whole3_qf.lean, `fifo_agent`: a requeue's step leaves a level as
it was, adds a thread at its tail, or takes its own thread out of it:
another thread's move into a level lands behind those on it. -/
theorem peers_requeue_at_tail {n m : Nat} {x : Joint n m} {a : Sys n} {Q : Nat → List Nat}
    {L : Lists n} (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L) (j : Fin m) (v : Nat)
    {F' : Src} {Q' : Nat → List Nat} (hJ' : JQF (jstep x (.inr j) v).p Q' F') :
    ∀ i, Q' i = Q i ∨ (∃ t, Q' i = Q i ++ [t]) ∨
      ∃ l1 l2, Q i = l1 ++ (x.ag j).l "t" :: l2 ∧ Q' i = l1 ++ l2 :=
  Scheduler.Whole3Q.fifo_agent hn h j v hJ'

open Scheduler.Whole4 in
/-- whole4_jk.lean, `joint_prio_bounded`: with lenders beside the
kernel's loop, while a thread stays on one list, those its CPU waits
on take at most PRIO_MAX_L (n + m) TS R A steps, R the count ahead
in the lists as they stand and A the links still to be made into
better lists. -/
theorem peers_joint_prio_bounded {n m : Nat} : JointPrioBounded n m :=
  Scheduler.Whole4.joint_prio_bounded

open Scheduler.Whole4 in
/-- whole4_jk.lean, `joint_prio_bounded_top`: on a CPU's pinned queue
at level 0, with no budget. -/
theorem peers_joint_prio_bounded_top {n m : Nat} : JointPrioBoundedTop n m :=
  Scheduler.Whole4.joint_prio_bounded_top

open Scheduler.Whole4 in
/-- whole4_jk.lean, `joint_prio_fair`: under a fair schedule the
thread has left the list. -/
theorem peers_joint_prio_fair {n m : Nat} : JointPrioFair n m :=
  Scheduler.Whole4.joint_prio_fair

open Scheduler.Whole4 in
/-- whole4_jk.lean, `joint_leaves`: a thread leaves a list only by a
pick's pop of it or by a lender's unlink of it. -/
theorem peers_joint_leaves {n m : Nat} : JointLeaves n m :=
  Scheduler.Whole4.joint_leaves

open Scheduler.Whole4 in
/-- whole4_jk.lean, `joint_move_differs`: a lender goes on to its
unlink only if the level it computed is not the thread's `qlv` at
its test. -/
theorem peers_joint_move_differs {n m : Nat} : JointMoveDiffers n m :=
  Scheduler.Whole4.joint_move_differs

open Scheduler.Whole4 in
/-- whole4_jk.lean, `lent_is_list`: outside the windows a queued
thread is on its lent level's list. -/
theorem peers_lent_is_list {n m : Nat} : LentIsList n m :=
  Scheduler.Whole4.lent_is_list

open Scheduler.Whole4 in
/-- whole4_jk.lean, `move_stable`: from a lender's test of the level
to its store of it nobody rewrites its thread's `qlv`. -/
theorem peers_move_stable {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : MoveStable x :=
  Scheduler.Whole4.move_stable hn hr

open Scheduler.Whole4 in
/-- whole4_jk.lean, `requeue_other_list`: a lender never links a
thread into the list it took it from. -/
theorem peers_requeue_other_list {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : RequeueOtherList x :=
  Scheduler.Whole4.requeue_other_list hn hr

open Scheduler.Whole4 in
/-- whole4_jk.lean, `moved_on_list`: a thread a lender has linked is
on the list of its queue at the level computed, up to the lender's
release of the queue's lock. -/
theorem peers_moved_on_list {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : MovedOnList x :=
  Scheduler.Whole4.moved_on_list hn hr

def starvationFreedom : Row where
  guarantee := "Starvation freedom among peers"
  status := .backedInPart
  theorems := [``Scheduler.Whole3.peers_bounded, ``Scheduler.Whole3.leaves_by_pop,
    ``Scheduler.Whole3Q.peers_bounded, ``Scheduler.Whole3Q.leaves_by_pop_or_requeue,
    ``Scheduler.Whole3Q.fifo_agent, ``Scheduler.Whole4.joint_prio_bounded,
    ``Scheduler.Whole4.joint_prio_bounded_top, ``Scheduler.Whole4.joint_prio_fair,
    ``Scheduler.Whole4.joint_leaves, ``Scheduler.Whole4.joint_move_differs,
    ``Scheduler.Whole4.lent_is_list, ``Scheduler.Whole4.move_stable,
    ``Scheduler.Whole4.requeue_other_list, ``Scheduler.Whole4.moved_on_list]
  «instance» := [whole3 ++ ", without a requeue; the loop BEFORE, with no limit on its pick: since Linear PEB-726 under one more clause of the discipline, that the limit it chooses is the last level (root_live3.lean, sched). Of the kernel's loop the bound by level is whole4_prio.lean's prio_bounded (the loop alone) and the joint_ theorems below",
    "with lenders (the joint_ theorems and lent_is_list): " ++ whole4L ++ "; on the schedules scheduler/whole4_jp.lean's jschedPrio TS allows: the tick's (jsched TS) on which at most A more links are made into lists strictly better than the thread's, by a CPU's enqueue or a lender's requeue; counting the steps of the CPUs and lenders waited on",
    "on the schedules `sched TS` allows, counting the steps of the CPUs waited on",
    "under requeues: whole3_qa.lean's joined system, that program on n CPUs and m agents each forever calling runqueue2.lean's sched_requeue on some thread and some level, on one store and the same queue locks, from `jinit n m`; on the schedules `Whole3Q.sched TS` allows, counting the steps of the CPUs and agents waited on; that function is the previous run queue's model: the kernel has no such function (the second family prints no C), its requeue being runqueue3.lean's sched_requeue_lent"]
  trusted := ["as Liveness: the Tick and need-resched read as `sched TS`",
    "with lenders: what Liveness trusts of the joined system (the tick read as jsched TS; a lender a CPU inside the lender's bracket)",
    "under requeues, also: that a thread inside sched_requeue is run while a CPU spins behind its ticket (an agent's steps are among those counted; the tick's clock counts them) is read, not proved: the requeue's section is entered with preemption off (runqueue2.lean, pc 12), and that this keeps its thread on a CPU is the kernel's, not this model's, where an agent is no CPU's thread"]
  notCovered := [
    "The bound is (p + 2) * (LIVE_MAX n TS + 1) model steps of the CPUs waited on, not the instructions of the text; under requeues (p + 2) * (LIVE_MAX (n + m) TS + 1) steps of the CPUs and agents waited on, an agent one more party at each lock.",
    "Under requeues the bound is of the joined system's schedules with the agents counted; of the CPUs' steps alone there is none (Whole3Q.behind_agent: behind a requeue's ticket a CPU waits on no CPU).",
    "The agents call sched_requeue with any thread and any level; that the lending walk's calls are among these, and adaptive.lean's calls of the walk, is not a theorem (PLAN.md, row B1b, G8). The walk is proved as a model only, and is named here, not cited: concurrency/lend_walk2_epoch.lean, lend_walk2_lends.lean and lend_walk2_exact.lean (Concurrency.LendWalk2.cover_whole, lent_queued, e1_run; E1 as first stated is false of it, PLAN.md, B1's w13). Since the lending switch (PEB-1099, 2026-12-04) the kernel's walk is a lock model's: since the hand-off switch (PEB-1144, 2026-12-09) concurrency/gatelock2.lean's, printed to gatelock2.c, and its calls into the scheduler are runqueue3.lean's sched_requeue_lent, not this sched_requeue: so none of these theorems is of the kernel's lending. Of the loop with lenders calling sched_requeue_lent beside it, scheduler/whole4_jq.lean's family has four bounds (joint_pass_bounded, joint_work_bounded, lender_call_bounded, joint_schedule_fair; Linear PEB-1165); this row's bound by level with those lenders is scheduler/whole4_jk.lean's (PEB-1181), of ONE STAY: the next entry. \"Priority is lent\" (Relies): not stated here; see concurrency/INVARIANTS.md, \"Priority is lent\".",
    "With lenders (sched_requeue_lent beside the kernel's loop) the bound is of ONE STAY of the thread on one list: (R + A + 2) * (LIVE_MAX_L (n + m) TS + 1) steps of the CPUs and lenders waited on, R the threads ahead of it in the lists as they stand (before it on its list, on every better level's list of its queue and, for the stealable queue, on the CPU's pinned queue) and A the links still to be made into those better lists, a hypothesis that nothing bounds (a lender's move of a thread among better lists spends 1 though the count is unchanged); on the pinned queue at level 0 no list is better and no budget is needed (joint_prio_bounded_top). A pop of the thread ends the stay and SO DOES A LENDER'S UNLINK OF IT (joint_leaves): NO BOUND ON THE THREAD'S TOTAL WAIT ACROSS REQUEUES is proved (PEB-1190); lenders, any number, may move it again and again, each time to a tail. A lender goes on to its unlink only if the level it computed is not the thread's qlv at its test (joint_move_differs), and nobody rewrites that qlv before the lender's own store of it (move_stable), so a lender never links a thread into the list it took it from (requeue_other_list; PEB-1190, its first piece). Lists are counted as they stand, not lent levels: outside the windows the two agree (lent_is_list; scheduler/whole4_jo.lean's joint_lent_on_list), and inside a lender's window a thread whose lent level has risen is not ahead until the lender links it, which spends 1 of A. Of a thread in a lender's hands: it is on no list and in no other hand, the lender's call ends (lender_call_bounded), and once linked it is on the list of its queue at the level the lender computed up to the lender's release of the queue's lock (moved_on_list); nothing is said of it after that release, when a pick may pop it or another lender move it. The loop-alone theorem of the running loop (whole4_prio.lean's prio_bounded, not cited here) has the weaker form: it asks the run so far to have spent none of the budget. At most NCPU = 4 CPUs (PEB-1177); sequential consistency (PEB-1182).",
    "That lower-priority starvation is the only starvation is not a theorem.",
    "STILL OF THE PROGRAM BEFORE (whole3, the enqueue the kernel ran until 2026-11-16), and the one row beside the wake list's passes that G8p's L3 did not move: these theorems speak of the ghost queue along a trace, whole4_r.lean's refinement states only that some related whole3 state exists at each reachable state, and a bound in awaited steps does not cross a refinement whose added instructions are steps of an awaited CPU; it needs the simulation step by step and the ranking proved again on whole4 with the ghost read through it (PLAN.md, G8p, L3b, cut: 8 to 11 hours)."]

/-! ## 3. Fairness

> Fairness. Among peers that are continuously runnable or running on
> one CPU, no thread's lag ever exceeds TS in magnitude. [...] Not
> proved, and not provable of the tick's discipline as it stands.
-/

def fairness : Row where
  guarantee := "Fairness"
  status := .notBacked
  theorems := []
  «instance» := []
  trusted := []
  notCovered := [
    "No theorem states a bound on lag; the text says it is false of a thread that yields early or whose slice a tick cuts short."]

/-! ## 4. Wakeup latency

> Wakeup latency. If a thread wakes and some CPU is idle, that thread,
> or another of equal or higher priority, is running within IPI_MAX +
> INTR_OFF_MAX + CORE_MAX + S instructions. [...] Proved in three
> stretches [...]. Owed: the three as one statement [...].
-/

open Model Scheduler.Whole4 in
/-- loop_ipi4.lean, `wake_enter_bounded`: a CPU sent a wake is at its
drain's exchange within SCHED_MAX n + IPI + WORK n + 1, on the
reschedule interrupt's schedules. -/
theorem wakeup_enter_bounded {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    {IPI : Nat} {m0 m : Sent n} (hr : PReach prog (resched IPI) m0 (init n) m s) {t : Nat}
    (ht : m d = some t) {σ : Trace n} {c : Nat} (hd : Paced prog (resched IPI) m s σ)
    (ha : Awaited prog (Out d) (Aw d) s σ c) : c ≤ SCHED_MAX n + IPI + WORK n + 1 :=
  Scheduler.Whole4.wake_enter_bounded hn d hr ht hd ha

open Model Scheduler.Whole4 in
/-- whole4_fair.lean, `drain_bounded`: the drain is over within
DRAIN_MAX n. -/
theorem wakeup_drain_bounded {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 83) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InDrain d) (Aw d) s σ c) : c ≤ DRAIN_MAX n :=
  Scheduler.Whole4.drain_bounded hn d hr hp ha

def wakeupLatency : Row where
  guarantee := "Wakeup latency"
  status := .backedInPart
  theorems := [``Scheduler.Whole4.wake_enter_bounded, ``Scheduler.Whole4.drain_bounded,
    ``Scheduler.Whole4.claim_in_pass, ``Scheduler.Whole4.joint_wake_enter_bounded,
    ``Scheduler.Whole4.joint_drain_bounded, ``Scheduler.Whole4.joint_claim_in_pass]
  «instance» := [whole4, whole4L,
    "the first stretch on the schedules `resched IPI` allows (the reschedule interrupt's clock), the third on those `sched TS` allows: two disciplines, two theorems"]
  trusted := ["arch/x86_64/INVARIANTS.md, the Inter-processor interrupt and the return from interrupt honouring need-resched, read as `resched IPI`",
    readL,
    "sched_stub_wake's choice of need-resched or an IPI, hand-written C read as the discipline"]
  notCovered := [
    "The three stretches are three theorems on two disciplines; no theorem states them as one bound from the wake.",
    "The drain's bound (drain_bounded; joint_drain_bounded with lenders) counts the steps of those the CPU waits on, and while the drain waits on a wake link still PENDING the one waited on is the pusher that has made its exchange and not yet stored the link (Aw, JAw: `linking`), so the pusher's steps are counted and the bound is honest in model steps. What is NOT proved is that the kernel's pusher, which runs with interrupts on between those two steps, takes them within a bound in time: the drain's masked wait on a pending link ends only when it does (wakebatch_irq.lean, spin_awaits; Linear PEB-1174).",
    "With lenders beside the loop the three stretches have their twins of the joined system (joint_wake_enter_bounded: SCHED_MAX_L (n + m) + IPI + WORK_L (n + m) + 1; joint_drain_bounded: DRAIN_MAX_L (n + m), on any schedule; joint_claim_in_pass; Linear PEB-1179, PEB-1183).",
    "The pass entered takes a batch (DRAIN_BATCH) off the remainder or the list: the woken thread is in it when it was woken alone, and otherwise within PASSES_MAX entries (whole3_pass.lean, passes_bounded, of the program before: Wake lists are drained), which the stretches do not count.",
    "\"Some CPU is idle\" and the choice of an idle CPU: policy of the stub wake's callers that no theorem reads.",
    "\"That thread, or another of equal or higher priority, is running\": the theorems end at the claim, not at the thread running after the switch.",
    "Bounds in model steps of the CPUs waited on, not IPI_MAX + INTR_OFF_MAX + CORE_MAX + S instructions."]

/-! ## 5. Idle is honest

> Idle is honest. A CPU runs its idle loop only if its run queue and
> wake list are empty, and it halts only with interrupts unmasked. The
> idle thread never blocks and holds core locks only.
-/

open Model Scheduler.Whole3 Scheduler.Fifo Threads in
/-- whole3_thm.lean, `idle_honest`: past init a CPU's idle thread is
RUNNING and on no run queue and no wake list. -/
theorem idle_honest {n : Nat} {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Scheduler.Whole3.prog (init n) c) (k : Fin n) (hpc : 6 ≤ (c.cpu k).pc) :
    c.g "state" (k.val + 1) = RUNNING ∧
    (∀ i M, Chain (Nx c.g) (c.g "qhead" i) M → k.val + 1 ∉ M) ∧
    (∀ d M, Chain (WSucc c) (c.g "whead" d) M → k.val + 1 ∉ M) :=
  Scheduler.Whole3.idle_honest hn h k hpc

open Model Scheduler.Fifo Threads in
/-- whole4_thm.lean, `idle_honest`: the same of the loop the kernel
runs. -/
theorem idle_honest_running {n : Nat} {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Scheduler.Whole4.prog (init n) c) (k : Fin n) (hpc : 6 ≤ (c.cpu k).pc) :
    c.g "state" (k.val + 1) = RUNNING ∧
    (∀ i M, Chain (Nx c.g) (c.g "qhead" i) M → k.val + 1 ∉ M) ∧
    (∀ d M, Chain (Scheduler.Whole4.WSucc c) (c.g "whead" d) M → k.val + 1 ∉ M) :=
  Scheduler.Whole4.idle_honest hn h k hpc

def idleIsHonest : Row where
  guarantee := "Idle is honest"
  status := .backedInPart
  theorems := [``Scheduler.Whole3.idle_honest, ``Scheduler.Whole4.idle_honest]
  «instance» := [whole3, whole4]
  trusted := ["the idle loop and its halt: hand-written C and asm (scheduler/sched.c, arch/x86_64), read"]
  notCovered := [
    "\"Runs its idle loop only if its run queue and wake list are empty\": the program has no idle loop; no theorem states it.",
    "\"Halts only with interrupts unmasked\": the program has no halt and no interrupt flag.",
    "\"Never blocks and holds core locks only\": not stated; idle_honest states only that the idle thread is RUNNING and on no queue or list."]

/-! ## 6. Stealing is atomic

> Stealing is atomic. An idle CPU, on waking from its tick, may pop a
> runnable thread from another CPU's run queue and run it, holding that
> queue's lock alone [...]; the thread is never on two queues because
> it is on none while running. A runnable thread does not wait on one
> CPU's run queue while another CPU has been idle for longer than
> BALANCE_MAX.
-/

open Model Scheduler.RunQueue3 in
/-- runqueue3_thm.lean, `queues_separate`: run queues have no repeats
and a thread is on at most one. -/
theorem stealing_queues_separate {n : Nat} {s : Sys n}
    (h : Reach Scheduler.RunQueue3.prog (init n) s) : Separate s :=
  Scheduler.RunQueue3.queues_separate h

open Model Scheduler.RunQueue3 in
/-- runqueue3_thm.lean, `claim_wins`: the claim after a pop never
fails. -/
theorem stealing_claim_wins {n : Nat} {s : Sys n}
    (h : Reach Scheduler.RunQueue3.prog (init n) s) : ClaimWins s :=
  Scheduler.RunQueue3.claim_wins h

def stealingIsAtomic : Row where
  guarantee := "Stealing is atomic"
  status := .backedInPart
  theorems := [``Scheduler.RunQueue3.queues_separate, ``Scheduler.RunQueue3.claim_wins]
  «instance» := ["runqueue3.lean's `prog`, the kernel's run queue since G8p's flip of 2026-11-16: sched_enqueue_lent and sched_requeue_lent (the level read under the queue's lock) and sched_pick (any queue; runqueue2's text, runqueue3_gen.lean, pick_same) on any number of CPUs from `init n`, a test program with `choose` for the callers; cited since G8p's L4 (2026-11-28); runqueue2_thm.lean's theorems of the same names, of the enqueue before, stand and are no longer cited"]
  trusted := ["scheduler/runqueue_prims.h: the core lock and the state word's compare-and-swap"]
  notCovered := [
    "BALANCE_MAX: no theorem bounds how long a runnable thread waits while another CPU is idle; the constant has no proof.",
    "\"On waking from its tick\": the pick of another CPU's queue is a `choose` in the program, not tied to the idle loop or the tick."]

/-! ## 7. Switches publish late

> Switches publish late. A thread switched away from is made RUNNABLE
> (enqueued) or BLOCKED only after the switch has completed, by the
> thread switched to, so a thread is never claimable while its stack
> is still in use. [...]
-/

open Model Scheduler.Loop Threads in
/-- loop_step.lean, `context_running`: a thread whose context is on a
CPU is RUNNING. -/
theorem publish_context_running {n : Nat} {s : Sys n} (hn : n ≤ NCPU)
    (h : Reach Scheduler.Loop.prog (init n) s) (c : Fin n) (hpc : 4 ≤ (s.cpu c).pc) :
    s.g "state" (run (s.cpu c)) = RUNNING :=
  Scheduler.Loop.context_running hn h c hpc

open Model Scheduler.Loop in
/-- loop_step.lean, `owner_unique`: a worker has at most one owner. -/
theorem publish_owner_unique {n : Nat} {s : Sys n} (hn : n ≤ NCPU)
    (h : Reach Scheduler.Loop.prog (init n) s) (c c' : Fin n) (τ : Nat) (hw : isWorker τ)
    (h1 : owns s.g (s.cpu c) τ) (h2 : owns s.g (s.cpu c') τ) : c = c' :=
  Scheduler.Loop.owner_unique hn h c c' τ hw h1 h2

open Model Scheduler.Loop Threads in
/-- loop_step.lean, `current_running`: `current` names a RUNNING
thread. -/
theorem publish_current_running {n : Nat} {s : Sys n} (hn : n ≤ NCPU)
    (h : Reach Scheduler.Loop.prog (init n) s) (c : Fin n) (hne : s.g "current" c.val ≠ 0) :
    s.g "state" (s.g "current" c.val) = RUNNING :=
  Scheduler.Loop.current_running hn h c hne

open Model Threads in
/-- whole4_thm.lean, `context_running`: of the loop the kernel runs,
read across whole4_r.lean's refinement. -/
theorem publish_context_running_running {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Scheduler.Whole4.prog (init n) s) (c : Fin n) (hpc : 4 ≤ (s.cpu c).pc) :
    s.g "state" (Scheduler.Whole4.runQ (s.cpu c)) = RUNNING :=
  Scheduler.Whole4.context_running hn h c hpc

open Model in
/-- whole4_thm.lean, `owner_unique`: of the loop the kernel runs. -/
theorem publish_owner_unique_running {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Scheduler.Whole4.prog (init n) s) (c c' : Fin n) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (h1 : Scheduler.Whole4.ownsQ s.g (s.cpu c) τ)
    (h2 : Scheduler.Whole4.ownsQ s.g (s.cpu c') τ) : c = c' :=
  Scheduler.Whole4.owner_unique hn h c c' τ hw h1 h2

open Model in
/-- whole4_r.lean, `refines`: every state the loop the kernel runs
reaches projects onto a state whole3.lean's program reaches. -/
theorem running_refines {n : Nat} {c : Sys n} (hr : Reach Scheduler.Whole4.prog (init n) c) :
    ∃ a, Reach Scheduler.Whole3.prog (init n) a ∧
      Scheduler.Whole4.rm.absS c = Scheduler.Whole4.rm.projS a :=
  Scheduler.Whole4.refines hr

open Model Model.Switch Scheduler.Whole4 in
/-- loop_tso4.lean, `resume_saved`: under x86-TSO with a switch's save
buffered, a CPU of the loop the kernel runs at its switch is not about
to resume a thread whose save is still in another CPU's buffer. -/
theorem switch_resume_saved_tso {n : Nat} {F : SysF n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF prog (initF n) F) (i j : Fin n) (hij : i ≠ j) (hp : (F.cpu j).pc = 231)
    (cx : Ctxt) : Ent.sv ((F.cpu j).l "next") cx ∉ F.buf i :=
  Scheduler.Whole4.resume_saved hn h i j hij hp cx

open Model Model.Switch Scheduler.Whole4 in
open Threads (RUNNING WAKING) in
/-- loop_tso4.lean, `pending_running`: while a thread's save is in a
store buffer, memory holds RUNNING for it (a switch's save) or WAKING
(a prepared context's): the publish of BLOCKED is behind the save. -/
theorem switch_pending_running_tso {n : Nat} {F : SysF n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF prog (initF n) F) (i : Fin n) {τ : Nat} {cx : Ctxt}
    (hm : Ent.sv τ cx ∈ F.buf i) : F.g "state" τ = RUNNING ∨ F.g "state" τ = WAKING :=
  Scheduler.Whole4.pending_running hn h i hm

def switchesPublishLate : Row where
  guarantee := "Switches publish late"
  status := .backedInPart
  theorems := [``Scheduler.Loop.context_running, ``Scheduler.Loop.owner_unique,
    ``Scheduler.Loop.current_running, ``Scheduler.Whole4.refines,
    ``Scheduler.Whole4.context_running, ``Scheduler.Whole4.owner_unique,
    ``Scheduler.Whole4.current_running, ``Scheduler.Whole4.runnable_queued,
    ``Scheduler.Whole4.queued_runnable, ``Scheduler.Whole4.waking_held,
    ``Scheduler.Whole4.listed_waking, ``Scheduler.Whole4.resume_saved,
    ``Scheduler.Whole4.pending_running, ``Scheduler.Whole4.context_running_tso,
    ``Scheduler.Whole4.owner_unique_tso, ``Scheduler.Whole4.current_running_tso]
  «instance» := ["loop.lean's `prog` (the loop with its pick, enqueue and drain as abstract calls), n ≤ NCPU, under sequential consistency", whole4]
  trusted := ["ctx_switch and fpu_sync: asm and trusted C (arch/x86_64/INVARIANTS.md), one instruction of the model"]
  notCovered := [
    "The switch is one model instruction; that ctx_switch saves and restores the context it is said to is the asm's axiom line, not a theorem.",
    "\"Never claimable while its stack is still in use\" is read from the invariants; no theorem names a stack.",
    "Under x86-TSO the two statements of the switch are restated above of the loop the kernel runs (loop_tso4.lean: resume_saved, pending_running; its _tso twins of this row's other theorems are named in the list); the machine is model/Switch.lean's, a switch's save buffered.",
    "The blocker's switch holding a sleep queue's core lock across sched_finish (block_lock) is not composed with the sleep queues' program (Sleep queues: owed)."]

/-! ## 8. Sleep queues

> Sleep queues. Each sleepq lock's list is a chain from its head
> without repeats, the lists are disjoint, and a queued thread's sq_idx
> names its list's lock [...]; every wake's compare-and-swap of a
> queued thread's state finds it BLOCKED; a queued thread whose mark is
> set has a kick in flight for it [...]; and a wait returns its reason,
> never 0 [...]. The two programs composed [...] is owed.
-/

open Model Scheduler.Sleepq in
/-- sleepq_inv.lean, `lists_ok`: the lists are chains without repeats,
disjoint, and a queued thread's index names its list (but for a
requeue's lag). -/
theorem sleepq_lists_ok {n : Nat} {s : Sys n} (hn : n ≤ NTH)
    (h : Reach Scheduler.Sleepq.prog (init n) s) :
    ∃ L : Nat → List Nat,
      (∀ q, 1 ≤ q → q ≤ NQ → Chain (Nxt s.g) (s.g "head" q) (L q) ∧ (L q).Nodup) ∧
      (∀ q q' τ, τ ∈ L q → τ ∈ L q' → q = q') ∧
      (∀ q τ, τ ∈ L q → s.g "sqi" τ = q ∨
        ∃ c, sqiLag (s.cpu c) ∧ (s.cpu c).l "ut" = τ ∧ (s.cpu c).l "j" = q) :=
  Scheduler.Sleepq.lists_ok hn h

open Model Scheduler.Sleepq in
/-- sleepq_inv.lean, `wake_blocked`: every wake's compare-and-swap
finds its thread BLOCKED. -/
theorem sleepq_wake_blocked {n : Nat} {s : Sys n} (hn : n ≤ NTH)
    (h : Reach Scheduler.Sleepq.prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = 141 ∨ (s.cpu c).pc = 218 ∨ (s.cpu c).pc = 276 →
      s.g "state" ((s.cpu c).l "dt") = Scheduler.Sleepq.BLOCKED) ∧
    ((s.cpu c).pc = 352 → s.g "state" ((s.cpu c).l "kt") = Scheduler.Sleepq.BLOCKED) :=
  Scheduler.Sleepq.wake_blocked hn h c

open Model Scheduler.Sleepq in
/-- sleepq_inv.lean, `kick_in_flight`: a queued thread with its mark
set has a kick in flight for it. -/
theorem sleepq_kick_in_flight {n : Nat} {s : Sys n} (hn : n ≤ NTH)
    (h : Reach Scheduler.Sleepq.prog (init n) s) {q τ : Nat} {l : List Nat}
    (hq : 1 ≤ q ∧ q ≤ NQ) (hl : Chain (Nxt s.g) (s.g "head" q) l) (hτ : τ ∈ l)
    (hm : s.g "mark" τ ≠ 0) : ∃ c, kicking (s.cpu c) ∧ (s.cpu c).l "kt" = τ :=
  Scheduler.Sleepq.kick_in_flight hn h hq hl hτ hm

open Model Scheduler.Sleepq in
/-- sleepq_inv.lean, `wait_reason`: a wait returns a reason, never 0. -/
theorem sleepq_wait_reason {n : Nat} {s : Sys n} (hn : n ≤ NTH)
    (h : Reach Scheduler.Sleepq.prog (init n) s) (c : Fin n) (hp : (s.cpu c).pc = 92) :
    (s.cpu c).l "r" ≠ 0 :=
  Scheduler.Sleepq.wait_reason hn h c hp

open Model Scheduler.Sleepq in
/-- sleepq_count.lean, `count_moved`: at the instruction that adds
the count of a requeue to the same channel to its answer (pc 235),
the CPU holds the lock of its channel, and `moved` is the number of
threads on that lock's list whose channel is `c`, capped at `nmove`. -/
theorem sleepq_count_moved {n : Nat} {s : Sys n} (hn : n ≤ NTH)
    (h : Reach Scheduler.Sleepq.prog (init n) s) (c : Fin n) (hp : (s.cpu c).pc = 235)
    {l : List Nat} (hl : Chain (Nxt s.g) (s.g "head" ((s.cpu c).l "i")) l) :
    ownsQ (s.cpu c) ((s.cpu c).l "i") ∧ (s.cpu c).l "i" = (s.cpu c).l "c.a" % 2 + 1 ∧
    (s.cpu c).l "moved" = min ((s.cpu c).l "nmove")
      (l.countP (matchesChannel s.g ((s.cpu c).l "c.a") ((s.cpu c).l "c.b"))) :=
  Scheduler.Sleepq.count_moved hn h c hp hl

open Model Scheduler.Sleepq in
/-- Under x86-TSO, `moved` counts matches in the drained view at pc 235. -/
theorem sleepq_count_moved_tso {n : Nat} {T : SysT n} (hn : n ≤ NTH)
    (h : ReachT Scheduler.Sleepq.prog (initT n) T) (c : Fin n) (hp : (T.cpu c).pc = 235)
    {l : List Nat} (hl : Chain (Nxt T.view.g) (T.view.g "head" ((T.cpu c).l "i")) l) :
    ownsQ (T.cpu c) ((T.cpu c).l "i") ∧ (T.cpu c).l "i" = (T.cpu c).l "c.a" % 2 + 1 ∧
    (T.cpu c).l "moved" = min ((T.cpu c).l "nmove")
      (l.countP (matchesChannel T.view.g ((T.cpu c).l "c.a") ((T.cpu c).l "c.b"))) :=
  Scheduler.Sleepq.count_moved_tso hn h c hp hl

def sleepQueues : Row where
  guarantee := "Sleep queues"
  status := .backedInPart
  theorems := [``Scheduler.Sleepq.lists_ok, ``Scheduler.Sleepq.wake_blocked,
    ``Scheduler.Sleepq.kick_in_flight, ``Scheduler.Sleepq.wait_reason,
    ``Scheduler.Sleepq.count_moved, ``Scheduler.Sleepq.count_moved_tso]
  «instance» := ["sleepq.lean's `prog`: the sleep queues' bodies, each the term sleepq_gen.lean prints (the requeue's with its move share by the channel key: the count to the same channel, the move to another), on n ≤ NTH CPUs and NQ queues, under sequential consistency (sleepq_tso.lean has the TSO twins, not restated here), from `init n`; its block is an exchange and a spin, not the loop's switch",
    "At pc 235, `l` is any chain from the held lock's head. count_moved uses SC memory and count_moved_tso uses the drained view under x86-TSO from `initT n` on the same program and CPUs."]
  trusted := ["scheduler/sleepq_prims.h: the core lock (inlined), the channel hash, sched_wake's exchange",
    "callout_cancel waiting for a running function (Relies), so no timer kick outlives its wait"]
  notCovered := [
    "The queues' wait composed with the loop's switch and sched_finish's serve: owed, as the text says; wake_blocked under TSO is of the queues' own program.",
    "The channel hash being a function into the locks is read, not proved."]

/-! ## 9. Poll wait queue

> Poll wait queue. There is one shared sleep-queue channel every
> pollable object wakes (scheduler/pollwait.c, poll_notify) when its
> readiness may have changed. [...]
-/

def pollWaitQueue : Row where
  guarantee := "Poll wait queue"
  status := .notBacked
  theorems := []
  «instance» := []
  trusted := ["scheduler/pollwait.c: hand-written C, no Lean model"]
  notCovered := [
    "No theorem: the sequence word's protocol against a lost event and the lock's place in LOCKORDER are read, not proved."]

/-! ## 10. Wake lists are drained

> Wake lists are drained. Every entry to the scheduler on a CPU drains
> that CPU's wake list onto its run queues before selecting, a batch
> of DRAIN_BATCH threads a pass: the pass takes the remainder its
> last pass left, or the list when there is none, and leaves what is
> over as the remainder. A waking thread is runnable within
> PASSES_MAX entries of its CPU [...]. And the entry comes: a CPU
> with a thread on its wake list or left as its remainder is at its
> pass's entry within SCHED_MAX n + IPI_MAX + WORK n + 1 steps of the
> CPUs it waits on [...].
-/

open Model Scheduler.Whole4 in
/-- loop_ipi4.lean, `listed_enter_bounded`: a CPU with a thread on its
wake list or left as its remainder, outside its drain, is at its
pass's entry within SCHED_MAX n + IPI + WORK n + 1. -/
theorem drained_listed_enter_bounded {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (d : Fin n) {IPI : Nat} {m : Sent n}
    (hr : PReach prog (resched IPI) (fun _ => none) (init n) m s)
    (hl : s.g "whead" d.val ≠ 0 ∨ s.g "whead" (d.val + 8) ≠ 0) (hc : ¬ covered (s.cpu d))
    {σ : Trace n} {c : Nat} (hd : Paced prog (resched IPI) m s σ)
    (ha : Awaited prog (Out d) (Aw d) s σ c) : c ≤ SCHED_MAX n + IPI + WORK n + 1 :=
  Scheduler.Whole4.listed_enter_bounded hn d hr hl hc hd ha

open Model Scheduler.Whole3 in
/-- whole3_live.lean, `drain_takes_rest` and `drain_takes`: the pass's
first exchange takes the whole remainder, its second the whole
list. -/
theorem drained_drain_takes {n : Nat} {s : Sys n} (L : Lists n) (d : Fin n) :
    ((s.cpu d).pc = 70 → (Lstep s d L).LD d = L.LH ((s.cpu d).id + 8)) ∧
    ((s.cpu d).pc = 72 → (Lstep s d L).LD d = L.LH (s.cpu d).id) :=
  ⟨Scheduler.Whole3.drain_takes_rest L d, Scheduler.Whole3.drain_takes L d⟩

open Model Scheduler.Whole3 in
/-- whole3_pass.lean, `unlisted_runnable`: a thread stops being on its
CPU's list, remainder or chain only by the store that makes it
RUNNABLE, on a FIFO. -/
theorem drained_unlisted_runnable {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d k : Fin n) (v : Nat) {τ : Nat}
    (hτ : Listed L d τ) (hτ' : ¬ Listed (Lstep s k L) d τ) :
    k = d ∧ (s.cpu d).pc = 108 ∧ (step prog s k v).g "state" τ = 2 ∧
      ∃ Q', JQ (step prog s k v) Q' ∧ onQ Q' τ :=
  Scheduler.Whole3.unlisted_runnable hn hG d k v hτ hτ'

open Model Scheduler.Whole3 in
/-- whole3_pass.lean, `passes_bounded`: while a thread stays listed
its CPU enters at most PASSES_MAX passes. -/
theorem drained_passes_bounded {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : Reach prog (init n) s) {L : Lists n} (hW : JW s L) (d : Fin n) {τ : Nat}
    (hτ : Listed L d τ) (σ : List (Fin n × Nat)) (hst : StaysListed d τ s L σ) :
    entries d s σ ≤ PASSES_MAX :=
  Scheduler.Whole3.passes_bounded hn hr hW d hτ σ hst

def wakeListsDrained : Row where
  guarantee := "Wake lists are drained"
  status := .backedInPart
  theorems := [``Scheduler.Whole4.listed_enter_bounded, ``Scheduler.Whole4.joint_listed_enter_bounded,
    ``Scheduler.Whole4.joint_drain_bounded,
    ``Scheduler.Whole3.drain_takes_rest,
    ``Scheduler.Whole3.drain_takes, ``Scheduler.Whole3.unlisted_runnable,
    ``Scheduler.Whole3.passes_bounded, ``Scheduler.Whole4.drain_bounded]
  «instance» := [whole4, whole4L ++ "; of this row joint_listed_enter_bounded and joint_drain_bounded are of it: the takes and the count of passes are of the loop alone (and of the loop before; PEB-1183)", "the takes, the count of passes and unlisted_runnable: " ++ whole3, "the entry bound on the schedules `resched IPI` allows, from no wake outstanding (`fun _ => none`)",
    "the count of passes with the program's batch (2), THREADS_MAX the cap on a list"]
  trusted := [readL, "sched_stub_wake's need-resched or reschedule interrupt, the drain's own reschedule interrupt to its CPU (wakelist_rearm), the Inter-processor interrupt Rely and the return from interrupt honouring need-resched, read as the discipline",
    "DRAIN_BATCH in scheduler/wakelist.h (16) for the program's batch: the bounds in steps are stated in it, the count of passes is of the program's"]
  notCovered := [
    "The drain's bound (drain_bounded; joint_drain_bounded with lenders) counts the steps of those the CPU waits on, and while the drain waits on a wake link still PENDING the one waited on is the pusher that has made its exchange and not yet stored the link (Aw, JAw: `linking`), so the pusher's steps are counted and the bound is honest in model steps. What is NOT proved is that the kernel's pusher, which runs with interrupts on between those two steps, takes them within a bound in time: the drain's masked wait on a pending link ends only when it does (wakebatch_irq.lean, spin_awaits; Linear PEB-1174).",
    "That the kernel's schedules are the reschedule interrupt's discipline is read, not proved.",
    "The entry's bound and the drain's are of the loop the kernel runs since G8p's L3 (loop_ipi4.lean, whole4_fair.lean). STILL OF THE PROGRAM BEFORE: drain_takes_rest, drain_takes, unlisted_runnable and passes_bounded, which speak of the ghost lists along a trace; the refinement does not carry a bound in awaited steps or a ghost along a trace (PLAN.md, G8p, L3b, cut; Starvation freedom among peers has the reason in full).",
    "Bounds in model steps of the CPUs waited on; IPI is the discipline's parameter, not IPI_MAX instructions.",
    "The count of passes, the bound to a pass's entry and the pass's own bound are three theorems; no theorem states them as one bound in steps from the wake."]

/-! ## 11. Preemption is bounded

> Preemption is bounded. When a thread of higher priority than the
> running thread becomes runnable on a CPU, the running thread is
> preempted within INTR_OFF_MAX + CORE_MAX + S instructions. CORE_MAX
> is the longest the running thread can hold preemption off.
-/

def preemptionBounded : Row where
  guarantee := "Preemption is bounded"
  status := .notBacked
  theorems := []
  «instance» := []
  trusted := []
  notCovered := [
    "No theorem: no program has priority-driven preemption of a running thread, and no theorem bounds CORE_MAX over the kernel's preemption-off sections (section_bounded is the run-queue class's only).",
    "The slice's end keeps the level (PEB-1137, 2026-12-02): trusted C, sched_tick's look at its CPU's queues (arch/x86_64/INVARIANTS.md, STUB_MAX's line); the stub with it is bounded (arch/x86_64/hal/timer_stub.lean, timer_stub_bounded); measured by user/t_slice_c.c in the boot test. No theorem of the loop: the pass still picks before the thread it takes the CPU from is queued, and a pass a wake enters may pick a worse level, mended within T (pull by level, PEB-726).",
    "INTR_OFF_MAX is bound by no theorem."]

/-! ## 12. Conservation

> Conservation. The scheduler never duplicates or drops a thread: a
> thread is on at most one run queue, is running on at most one CPU,
> and is never both. Proved in runqueue3_thm.lean [...]; the pop is of
> the oldest thread at the highest non-empty level (take_is_best;
> since Linear PEB-726 among the levels within the pick's limit) and
> its claim never fails (claim_wins). The lock sections of the rq
> class are bounded by SECTION_MAX model steps (section_bounded) [...].
-/

open Model Scheduler.RunQueue3 in
/-- runqueue3_thm.lean, `runnable_iff`: RUNNABLE is exactly on a list
(no enqueue mid-way), just popped, or being requeued. -/
theorem conservation_runnable_iff {n : Nat} {s : Sys n}
    (h : Reach Scheduler.RunQueue3.prog (init n) s) : RunnableIff s :=
  Scheduler.RunQueue3.runnable_iff h

open Model Scheduler.RunQueue3 in
/-- runqueue3_thm.lean, `active_owned`: a WAKING or RUNNING thread is
owned by exactly one CPU. -/
theorem conservation_active_owned {n : Nat} {s : Sys n}
    (h : Reach Scheduler.RunQueue3.prog (init n) s) : ActiveOwned s :=
  Scheduler.RunQueue3.active_owned h

open Model Scheduler.RunQueue3 in
/-- runqueue3_thm.lean, `owned_off_fifo`: an owned thread is on no
run queue. -/
theorem conservation_owned_off_fifo {n : Nat} {s : Sys n}
    (h : Reach Scheduler.RunQueue3.prog (init n) s) : OwnedOffFifo s :=
  Scheduler.RunQueue3.owned_off_fifo h

open Model Scheduler.RunQueue3 in
/-- runqueue3_thm.lean, `take_is_best`: the pop is of the head of the
best non-empty level. -/
theorem conservation_take_is_best {n : Nat} {s : Sys n}
    (h : Reach Scheduler.RunQueue3.prog (init n) s) : TakeIsBest s :=
  Scheduler.RunQueue3.take_is_best h

open Model Scheduler.RunQueue3 in
/-- runqueue3_bound.lean, `section_bounded`: a CPU in a lock section
leaves it within SECTION_MAX of its own steps. -/
theorem conservation_section_bounded {n : Nat} {s : Sys n}
    (h : Reach Scheduler.RunQueue3.prog (init n) s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : inCrit ((runK k s vs).cpu k)) : vs.length ≤ SECTION_MAX :=
  Scheduler.RunQueue3.section_bounded h k vs hin hend

def conservation : Row where
  guarantee := "Conservation"
  status := .backedInPart
  theorems := [``Scheduler.RunQueue3.queues_separate, ``Scheduler.RunQueue3.runnable_iff,
    ``Scheduler.RunQueue3.active_owned, ``Scheduler.RunQueue3.owned_off_fifo,
    ``Scheduler.RunQueue3.take_is_best, ``Scheduler.RunQueue3.claim_wins,
    ``Scheduler.RunQueue3.section_bounded]
  «instance» := ["runqueue3.lean's `prog`, the kernel's run queue since G8p's flip, on any number of CPUs from `init n`, a test program with `choose` for the callers; queues_separate and claim_wins are restated under Stealing is atomic; SECTION_MAX = 30 + 10 * NPRIO of this program (the pick's section; the enqueue's and the requeue's are ENQUEUE_SECTION_MAX and REQUEUE_SECTION_MAX, runqueue3_bound.lean); cited since G8p's L4 (2026-11-28), runqueue2's of the same names no longer"]
  trusted := ["scheduler/runqueue_prims.h: the core lock and the state word's compare-and-swap"]
  notCovered := [
    "\"Running on at most one CPU\" is active_owned's ownership of the run queues' program, which has no switch; the loop's owner_unique (Switches publish late) is another program.",
    "SECTION_MAX is in model steps of the CPU itself; that the rq class's sections are its CORE_MAX in instructions is read."]

/-! ## 13. Stub wake is safe and bounded

> Stub wake is safe and bounded. The stub wake operation may be called
> with interrupts masked, from a stub, on any CPU; it completes within
> a bounded number of steps, takes no lock, and leaves the woken thread
> on the target CPU's wake list [...]. a pusher interrupted at its link
> store waits only for the stub over it, a straight-line wake of at
> most STUB_WAKE_MAX steps (wakebatch_irq.lean, `spin_awaits`) [...].
-/

open Model Scheduler.WakeBatch in
/-- wakebatch_irq.lean, `spin_awaits`: a drainer spinning on a pending
link awaits one linker, who either may step or is under a stub of at
most STUB_WAKE_MAX ranked steps. -/
theorem stubwake_spin_awaits {n : Nat} {s : Sys (n + n)} (h : IReach masked s)
    (d : Fin (n + n)) (hq : 25 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 28)
    (hpend : s.g "next" ((s.cpu d).l "cur") = PENDING) :
    ∃ i : Fin (n + n), linking (s.cpu i) ((s.cpu d).l "cur") ∧
      (∀ v, (Model.step Scheduler.WakeBatch.prog s i v).g "next" ((s.cpu d).l "cur") ≠ PENDING) ∧
      ((∀ v, Allowed masked s i v) ∨
       ∃ c : Fin n, i = thr c ∧ (s.cpu (stub c)).pc ≠ 0 ∧ Allowed masked s (stub c) 1 ∧
         StubAt (s.cpu (stub c)) ∧ 0 < wakeRank (s.cpu (stub c)).pc ∧
         wakeRank (s.cpu (stub c)).pc ≤ STUB_WAKE_MAX) :=
  Scheduler.WakeBatch.spin_awaits h d hq hpend

def stubWake : Row where
  guarantee := "Stub wake is safe and bounded"
  status := .backedInPart
  theorems := [``Scheduler.WakeBatch.spin_awaits]
  «instance» := ["wakebatch_irq.lean's program: wakebatch.lean's push and drain on n thread-level agents, each with a stub agent over it (n + n agents), under `IReach masked` (the drain masked, a stub's run only while its thread is outside `masked`)"]
  trusted := ["scheduler/wakelist_prims.h and the stub's entry and exit (arch/x86_64/INVARIANTS.md, \"Stubs\")"]
  notCovered := [
    "\"Takes no lock\" and \"completes within a bounded number of steps\" of sched_stub_wake as a whole are read; the theorem bounds the wake's ranked steps under one link wait.",
    "Need-resched being set when the thread outranks what runs is hand-written C (sched_stub_wake), not proved.",
    "Interrupts are a discipline on schedules (`IReach`), not a hardware flag."]

/-! ## 14. The scheduler is bounded

> The scheduler is bounded. A pass through schedule and sched_finish,
> from the wake-list drain to the return, takes a bounded number of
> steps, and so does each part of it that waits on another CPU. [...]
-/

open Model Scheduler.Whole4 in
/-- whole4_fair.lean, `tenure_bounded`: a ticket of the loop the kernel
runs is released within n * CORE (CORE = 53, the loop's own steps of a
tenure; whole3_live's bound for the loop before was (n + 1) * CORE). -/
theorem bounded_tenure {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (Holding d) (Aw d) s σ c) : c ≤ n * Scheduler.Whole3.CORE :=
  Scheduler.Whole4.tenure_bounded hn d hr ha

open Model Scheduler.Whole4 in
/-- whole4_fair.lean, `drain_bounded`: the drain is over within
DRAIN_MAX n. -/
theorem bounded_drain {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 83) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InDrain d) (Aw d) s σ c) : c ≤ DRAIN_MAX n :=
  Scheduler.Whole4.drain_bounded hn d hr hp ha

open Model Scheduler.Whole4 in
/-- whole4_fair.lean, `schedule_fair`: under a scheduler that moves
every CPU in every F steps the pass is over within F * SCHED_MAX n
steps of all CPUs. -/
theorem bounded_schedule_fair {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    {F : Nat} (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 83) {σ : Trace n}
    (hF : Fair F σ) (hlen : F * SCHED_MAX n ≤ σ.length) :
    ∃ τ r, σ = τ ++ r ∧ ¬ InSched d (runTrace prog s τ) :=
  Scheduler.Whole4.schedule_fair hn d hr hp hF hlen

open Model in
/-- whole4_live.lean, `schedule_bounded`: a pass of the loop the kernel
runs is over within its SCHED_MAX n, in the model's steps. -/
theorem bounded_schedule_running {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (d : Fin n) (hr : Reach Scheduler.Whole4.prog (init n) s) (hp : (s.cpu d).pc = 83)
    {σ : Trace n} {c : Nat}
    (ha : Awaited Scheduler.Whole4.prog (Scheduler.Whole4.InSched d) (Scheduler.Whole4.Aw d) s σ c) :
    c ≤ Scheduler.Whole4.SCHED_MAX n :=
  Scheduler.Whole4.schedule_bounded hn d hr hp ha

open Model in
/-- whole4_pass.lean, `checked_pass_bounded`: the same pass with the
default build's lock-order checker charged. Nothing is assumed of
what the CPU holds at its acquires: the checker panics where it is
more than one core lock (lockorder.c, RQ_UNDER). -/
theorem bounded_pass_checked {n : Nat} {s : Sys n}
    (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach Scheduler.Whole4.prog (init n) s) (hp : (s.cpu d).pc = 83) {σ : Trace n}
    {base extra : Nat} (h : Scheduler.Whole4.CheckedPass d s σ base extra) :
    base + extra ≤ Scheduler.Whole4.SCHED_MAX_C n :=
  Scheduler.Whole4.checked_pass_bounded hn d hr hp h

open Scheduler.Whole4 in
/-- whole4_jh.lean, `joint_checked_pass_bounded` (whole4_jl.lean's
`joint_pass_bounded` at the kernel's costs): the checked pass with
`m` lenders beside the loop's `n` CPUs, a lender that holds the
ticket being served among those waited on, at most SCHED_MAX_CL n m
= SCHED_MAX_OF CHECKED_L (n + m). -/
theorem bounded_pass_checked_lenders {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    {x : Joint n m} (hr : JReach x) (hp : (x.p.cpu d).pc = 83)
    {σ : List ((Fin n ⊕ Fin m) × Nat)} {base extra : Nat}
    (h : JChecked (fun y => inSched (y.p.cpu d).pc) (JAw d) x σ base extra) :
    base + extra ≤ SCHED_MAX_CL n m :=
  joint_checked_pass_bounded hn d hr hp h

open Scheduler.Whole4 in
/-- whole4_jh.lean, `joint_checked_work_bounded`: one checked enqueue
outside a pass, with lenders, at most WORK_CL n m. -/
theorem bounded_work_checked_lenders {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    {x : Joint n m} (hr : JReach x) (hp : (x.p.cpu d).pc = 34)
    {σ : List ((Fin n ⊕ Fin m) × Nat)} {base extra : Nat}
    (h : JChecked (fun y => inWork (y.p.cpu d).pc) (JAwW d) x σ base extra) :
    base + extra ≤ WORK_CL n m :=
  joint_checked_work_bounded hn d hr hp h

open Scheduler.Whole4 in
/-- whole4_jh.lean, `lender_checked_call_bounded`: a lender's checked
call, entry to return, at most LEND_CALL_MAX_C n m. -/
theorem bounded_lender_call_checked {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) (j : Fin m)
    {x : Joint n m} (hr : JReach x) (hp : (x.ag j).pc = 3)
    {σ : List ((Fin n ⊕ Fin m) × Nat)} {base extra : Nat}
    (h : JChecked (fun y => inCall (y.ag j)) (LAw j) x σ base extra) :
    base + extra ≤ LEND_CALL_MAX_C n m :=
  lender_checked_call_bounded hn j hr hp h

/-- whole4_jy.lean, `joint_schedule_fair`: under a schedule that
moves every CPU and every lender in every F steps, a pass is over
within F * SCHED_MAX_L (n + m) steps of all parties. -/
theorem bounded_schedule_fair_lenders {n m : Nat} : Scheduler.Whole4.JointScheduleFair n m :=
  Scheduler.Whole4.joint_schedule_fair

def schedulerBounded : Row where
  guarantee := "The scheduler is bounded"
  status := .backedInPart
  theorems := [``Scheduler.Whole4.tenure_bounded, ``Scheduler.Whole4.drain_bounded,
    ``Scheduler.Whole4.schedule_fair, ``Scheduler.Whole4.pass_bounded,
    ``Scheduler.Whole4.schedule_bounded, ``Scheduler.Whole4.checked_pass_bounded,
    ``Scheduler.Whole4.work_bounded, ``Scheduler.Whole4.sched_max_c_four,
    ``Scheduler.Whole4.joint_pass_bounded, ``Scheduler.Whole4.joint_work_bounded,
    ``Scheduler.Whole4.lender_call_bounded, ``Scheduler.Whole4.joint_schedule_fair,
    ``Scheduler.Whole4.joint_checked_pass_bounded,
    ``Scheduler.Whole4.joint_checked_work_bounded,
    ``Scheduler.Whole4.lender_checked_call_bounded, ``Scheduler.Whole4.sched_max_cl_44]
  «instance» := [whole4, "on every schedule, counting the steps of the CPU waited on",
    "the checked pass: a `CheckedPass` trace of whole4's prog, each awaited step counted once and with the checker's work at it by a `PassExtra` witness (concurrency/lockorder_cost.lean's counts of the returning C paths); SCHED_MAX_C 4 = 9616 (SCHED_MAX 4 = 4908 in model steps alone); of a kernel that has not panicked: that a run-queue-class lock is taken over at most one core lock, and that the lock served at a finish is the one held, are the checker's own assertions (concurrency/lockorder.c, RQ_UNDER and __wrap_corelock_serve), and a returning path's witness carries the test passed",
    "the kernel's figures, with lenders beside the loop (whole4_jh.lean; Linear PEB-1165, committed 2026-12-14): whole4_la.lean's joined system on n ≤ NCPU CPUs and m lenders, a `JChecked` trace, a CPU's witnesses as above and a lender's by `LenderExtra` (a lent admission at its fetch, the record at the poll that finds its ticket served, a drop at a release); costs CHECKED_L, a tenure's core the lender's LENDER_TENURE_MAX = 69 where the loop's is 53; SCHED_MAX_CL n m = SCHED_MAX_OF CHECKED_L (n + m) = DRAIN_BATCH * (44 + 109 N) + 376 + 654 N at N = n + m parties, SCHED_MAX_CL 4 4 = 20264; an enqueue outside a pass WORK_CL 4 4 = 906; a lender's own call, its admission the lent one's (ADMISSION_MAX), LEND_CALL_MAX_C 4 4 = 1126"]
  trusted := ["scheduler/loop_prims.h, runqueue_prims.h, wakelist_prims.h: the primitives the emitted C calls",
    "with lenders: that a lender's witness is the wrapper's work at that pc (placed by the listing's pc, read from scheduler/runqueue3.c's sched_requeue_lent: one corelock_acquire, three corelock_release), and that the kernel is the joined system at m = n (a CPU is in its pass or lending, never both; by reading)"]
  notCovered := [
    "Steps are model steps of the CPU waited on at the time; the all-CPU form (schedule_fair) needs F, which no theorem bounds of the hardware.",
    "sched_finish's serve of a blocker's sleep-queue lock is one `prim` step of the program; its checker's drop is charged (`serve`) and the real serve's effect on the sleep queue's lock is not modelled.",
    "Every theorem of this row is of the loop the kernel runs since G8p's L3 (2026-11-28); whole3_live.lean's schedule_bounded, tenure_bounded and drain_bounded, of the loop before, stand and are no longer cited. The tenure and the drain are in the model's own steps (nothing charged for the checker); the checked pass has them inside it.",
    "The kernel lends (PEB-1099, 2026-12-04), so its pass is the joined system's and its figure SCHED_MAX_CL, not SCHED_MAX_C: the loop alone's theorems stand and bound a kernel that does not lend. SCHED_MAX_CL counts every lender as one more party at every lock; read at m = n it counts each CPU twice, once in its pass and once lending, though it is never both: sound, and about twice what a system with one party a CPU would give, which is not built (PEB-1188; the owner took the two-fold count, 2026-12-14). Of the growth from 9616 to 20264 only the tenure's 53 to 69 is real."]

/-! ## 15. The tick brings a CPU to the scheduler

> The tick brings a CPU to the scheduler. A CPU in its thread's own
> code is at its drain's exchange within TS + WORK n + 1 steps, and a
> CPU anywhere within ENTER_MAX n TS [...]. Read, not proved: that the
> kernel's schedules are the discipline's [...].
-/

open Model Scheduler.Whole4 in
/-- loop_irq4.lean, `enter_bounded`: a CPU anywhere is at its drain's
exchange within ENTER_MAX n TS, on the tick's schedules. -/
theorem tick_enter_bounded {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    {TS : Nat} {m0 m : Clock n} (hr : PReach prog (tick TS) m0 (init n) m s) {σ : Trace n}
    {c : Nat} (hd : Paced prog (tick TS) m s σ) (ha : Awaited prog (Out d) (Aw d) s σ c) :
    c ≤ ENTER_MAX n TS :=
  Scheduler.Whole4.enter_bounded hn d hr hd ha

open Model Scheduler.Whole4 in
/-- loop_irq4.lean, `arrival_bounded` (loop_irq3's `work_bounded`): from its thread's own code, within
TS + WORK n + 1. -/
theorem tick_work_bounded {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    {TS : Nat} {m0 m : Clock n} (hr : PReach prog (tick TS) m0 (init n) m s)
    (hS : ¬ inSched (s.cpu d).pc) {σ : Trace n} {c : Nat} (hd : Paced prog (tick TS) m s σ)
    (ha : Awaited prog (Out d) (Aw d) s σ c) : c ≤ TS + WORK n + 1 :=
  Scheduler.Whole4.arrival_bounded hn d hr hS hd ha

def tickBringsCpu : Row where
  guarantee := "The tick brings a CPU to the scheduler"
  status := .backedInPart
  theorems := [``Scheduler.Whole4.enter_bounded, ``Scheduler.Whole4.arrival_bounded,
    ``Scheduler.Whole4.joint_enter_bounded, ``Scheduler.Whole4.joint_arrival_bounded]
  «instance» := [whole4, whole4L ++ "; on the schedules `jtick TS` allows, ENTER_MAX_L (n + m) TS = SCHED_MAX_L (n + m) + TS + WORK_L (n + m) + 1 (Linear PEB-1180)", "on the schedules `tick TS` allows: a per-CPU clock of the steps of the CPU waited on, reset by schedule's stores of SLICE_TICKS"]
  trusted := ["arch/x86_64/INVARIANTS.md, the Tick and the return from interrupt honouring need-resched; sched_tick's count of SLICE_TICKS (hand-written C)",
    readL]
  notCovered := [
    "That the kernel's schedules are the tick discipline's is read, not proved, as the text says; since 2026-12-02 (PEB-1137) they are only where a thread of the running thread's level or better is queued on the CPU: with only worse levels queued the kernel's tick does not enter the pass at the slice's end, by design, and the bound is not given of the kernel there.",
    "That a period T is at most so many model steps of the CPUs waited on, and that no masked stretch outlasts T, are read, not proved (INTR_OFF_MAX's chain is a theorem of its links' bounds since G8p's L2, some of them by reading: the root's Guarantees.lean).",
    "Of the loop the kernel runs since G8p's L3; ENTER_MAX n TS = SCHED_MAX n + TS + WORK n + 1, 5 110 + TS at n = 4, in the model's own steps."]

/-! ## 16. Interrupt threads preempt

> Interrupt threads preempt. Because interrupt threads outrank user
> threads and the stub wake marks need-resched, a device's interrupt
> thread is running within INTR_OFF_MAX + CORE_MAX + S instructions of
> its stub completing, if it outranks everything runnable on its CPU.
-/

def interruptThreadsPreempt : Row where
  guarantee := "Interrupt threads preempt"
  status := .notBacked
  theorems := []
  «instance» := []
  trusted := []
  notCovered := [
    "No theorem: it is Preemption is bounded applied to the stub wake, and that has none."]

/-! ## The table -/

def index : List Row :=
  [liveness, starvationFreedom, fairness, wakeupLatency, idleIsHonest, stealingIsAtomic,
   switchesPublishLate, sleepQueues, pollWaitQueue, wakeListsDrained, preemptionBounded,
   conservation, stubWake, schedulerBounded, tickBringsCpu, interruptThreadsPreempt]

def count (st : Status) : Nat := (index.filter (·.status == st)).length

#eval IO.println s!"scheduler guarantees: {index.length}; backed {count .backed}, backed in part {count .backedInPart}, not backed {count .notBacked}"

/-! ## Axioms of the restated theorems -/

/-- info: 'Scheduler.Guarantees.liveness_claim_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_claim_bounded
/-- info: 'Scheduler.Guarantees.liveness_claim_in_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_claim_in_pass
/-- info: 'Scheduler.Guarantees.liveness_pick_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_pick_best

/-- info: 'Scheduler.Guarantees.liveness_limit_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_limit_is

/-- info: 'Scheduler.Guarantees.liveness_pick_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_pick_within
/-- info: 'Scheduler.Guarantees.peers_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peers_bounded
/-- info: 'Scheduler.Guarantees.peers_leaves_by_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peers_leaves_by_pop
/-- info: 'Scheduler.Guarantees.peers_bounded_requeue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peers_bounded_requeue
/-- info: 'Scheduler.Guarantees.peers_leaves_requeue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peers_leaves_requeue
/-- info: 'Scheduler.Guarantees.peers_requeue_at_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peers_requeue_at_tail
/-- info: 'Scheduler.Guarantees.liveness_joint_claim_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_joint_claim_bounded
/-- info: 'Scheduler.Guarantees.liveness_joint_claim_in_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_joint_claim_in_pass
/-- info: 'Scheduler.Guarantees.liveness_joint_pick_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_joint_pick_best
/-- info: 'Scheduler.Guarantees.liveness_joint_claimed_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_joint_claimed_running
/-- info: 'Scheduler.Guarantees.liveness_joint_lent_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_joint_lent_queued
/-- info: 'Scheduler.Guarantees.liveness_joint_lent_on_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveness_joint_lent_on_list
/-- info: 'Scheduler.Guarantees.wakeup_joint_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakeup_joint_enter_bounded
/-- info: 'Scheduler.Guarantees.drained_joint_listed_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drained_joint_listed_enter_bounded
/-- info: 'Scheduler.Guarantees.wakeup_joint_drain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakeup_joint_drain_bounded
/-- info: 'Scheduler.Guarantees.tick_joint_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tick_joint_enter_bounded
/-- info: 'Scheduler.Guarantees.tick_joint_arrival_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tick_joint_arrival_bounded
/-- info: 'Scheduler.Guarantees.wakeup_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakeup_enter_bounded
/-- info: 'Scheduler.Guarantees.wakeup_drain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakeup_drain_bounded
/-- info: 'Scheduler.Guarantees.idle_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idle_honest
/-- info: 'Scheduler.Guarantees.stealing_queues_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stealing_queues_separate
/-- info: 'Scheduler.Guarantees.stealing_claim_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stealing_claim_wins
/-- info: 'Scheduler.Guarantees.publish_context_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms publish_context_running
/-- info: 'Scheduler.Guarantees.publish_owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms publish_owner_unique
/-- info: 'Scheduler.Guarantees.publish_current_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms publish_current_running
/-- info: 'Scheduler.Guarantees.sleepq_lists_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleepq_lists_ok
/-- info: 'Scheduler.Guarantees.sleepq_wake_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleepq_wake_blocked
/-- info: 'Scheduler.Guarantees.sleepq_kick_in_flight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleepq_kick_in_flight
/-- info: 'Scheduler.Guarantees.sleepq_wait_reason' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleepq_wait_reason
/-- info: 'Scheduler.Guarantees.sleepq_count_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleepq_count_moved
/-- info: 'Scheduler.Guarantees.sleepq_count_moved_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleepq_count_moved_tso
/-- info: 'Scheduler.Guarantees.drained_listed_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drained_listed_enter_bounded
/-- info: 'Scheduler.Guarantees.drained_drain_takes' depends on axioms: [propext] -/
#guard_msgs in #print axioms drained_drain_takes
/-- info: 'Scheduler.Guarantees.drained_unlisted_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drained_unlisted_runnable
/-- info: 'Scheduler.Guarantees.drained_passes_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drained_passes_bounded
/-- info: 'Scheduler.Guarantees.conservation_runnable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conservation_runnable_iff
/-- info: 'Scheduler.Guarantees.conservation_active_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conservation_active_owned
/-- info: 'Scheduler.Guarantees.conservation_owned_off_fifo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conservation_owned_off_fifo
/-- info: 'Scheduler.Guarantees.conservation_take_is_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conservation_take_is_best
/-- info: 'Scheduler.Guarantees.conservation_section_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conservation_section_bounded
/-- info: 'Scheduler.Guarantees.stubwake_spin_awaits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stubwake_spin_awaits
/-- info: 'Scheduler.Guarantees.bounded_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounded_drain
/-- info: 'Scheduler.Guarantees.bounded_schedule_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounded_schedule_fair
/-- info: 'Scheduler.Guarantees.switch_resume_saved_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms switch_resume_saved_tso
/-- info: 'Scheduler.Guarantees.switch_pending_running_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms switch_pending_running_tso
/-- info: 'Scheduler.Guarantees.bounded_tenure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounded_tenure
/-- info: 'Scheduler.Guarantees.tick_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tick_enter_bounded
/-- info: 'Scheduler.Guarantees.tick_work_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tick_work_bounded

end Scheduler.Guarantees
