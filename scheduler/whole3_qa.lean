-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_rf
import scheduler.whole3_df

/-!
# scheduler/whole3_qa.lean

The third family's twin of scheduler/whole2_qa.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

The requeue beside the loop, as one transition system (PLAN.md,
"Lending", (d); row B1b, G5): its states, its steps, and the invariant
scheduler/whole3_qp.lean (a step of the loop's program) and
whole3_qs.lean (a step of a requeue) keep. scheduler/whole3_q.lean
has the theorems.

`Joint n m` is a state of scheduler/whole3.lean's program on `n` CPUs
and `m` agents, each forever calling `sched_requeue(t, p)` of
scheduler/runqueue2.lean on some thread and some level: the body is
that module's, pcs 3 to 62 of its listing (3 to 5 choose the
arguments, 62 is the return), on the same store and the same queue
locks. An agent stands for a thread in its own code calling the
requeue, as the lending walk will: no CPU of the loop is in schedule
on its behalf, and it holds nothing of the loop's but the queue lock
it takes. A step (`JStep`) is a step of a CPU of the loop's program,
a step of an agent's requeue, or an agent's next call.

The invariant `QI` is, of the loop's half, scheduler/whole3_rf.lean's
relation to scheduler/loop.lean's program and whole3_df.lean's list
facts, the source and the excuses read off the agents (`srcOf`,
`exOf`: runqueue2_inv.lean's roles at an agent's pc); of an agent,
runqueue2_inv.lean's own clauses of one CPU (`CpuOK`, which at pcs 3
to 62 is what a requeue knows of its thread and its list) and its
ticket against the lock's words (`AgLock`); and two facts of the
loop's CPUs that the requeue's second read of `qof` rests on and no
earlier module states (`JP`): a thread a pick has popped names the
pick's queue until the pick clears the word, and a thread an enqueue
has linked names none until the enqueue writes it. Without them a
requeue that reads `qof[t] = q + 1` under lock `q` could not tell `t`
on a list of `q` from `t` in a CPU's hands.

scheduler/whole3_rq_sim.py checks every clause after every step of
its runs; it was run first.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.RunQueue2 (DL Ex NPRIO setQ setQ_ne setQ_same CpuOK)

/-! ## The system -/

/-- A state of the loop's program and the agents beside it. The store
is the program's. -/
structure Joint (n m : Nat) where
  p  : Sys n
  ag : Fin m → Cpu

variable {n m : Nat}

/-- The agents as a system of runqueue2's program on the shared
store. -/
def Joint.sa (x : Joint n m) : Sys m := { g := x.p.g, cpu := x.ag, ctx := x.p.ctx }

/-- An agent's instruction. -/
def astep (x : Joint n m) (j : Fin m) (v : Nat) : Joint n m :=
  { p := { x.p with g := (step RunQueue2.prog x.sa j v).g },
    ag := (step RunQueue2.prog x.sa j v).cpu }

/-- An agent that has returned calls again. -/
def acall (x : Joint n m) (j : Fin m) : Joint n m :=
  { x with ag := upd x.ag j { x.ag j with pc := 3 } }

/-- A step of the joined system. -/
inductive JStep (x : Joint n m) : Joint n m → Prop
  | prog (k : Fin n) (v : Nat) : JStep x { x with p := step prog x.p k v }
  | agent (j : Fin m) (v : Nat) : (x.ag j).pc ≠ 62 → JStep x (astep x j v)
  | call (j : Fin m) : (x.ag j).pc = 62 → JStep x (acall x j)

/-- Initially: the program's initial state, every agent about to
choose its first call's arguments. -/
def jinit (n m : Nat) : Joint n m :=
  { p := init n, ag := fun j => { pc := 3, id := n + j.val, l := fun _ => 0 } }

/-- The states the joined system reaches. -/
inductive JReach : Joint n m → Prop
  | init : JReach (jinit n m)
  | step {x y : Joint n m} : JReach x → JStep x y → JReach y

/-! ## The source and the excuses, read off the agents -/

/-- What the agents hold of the run queues: runqueue2_inv.lean's
`stale`, its tickets, and its `moving`. -/
def srcOf (ag : Fin m → Cpu) : Src where
  stale := fun i => ∃ j, RunQueue2.stale (ag j) i
  held := fun q t => ∃ j, RunQueue2.holding (ag j) ∧ (ag j).l "q" = q ∧ (ag j).l "tk" = t
  moving := fun τ => ∃ j, RunQueue2.moving (ag j) τ

/-- The list facts' excuses: runqueue2_inv.lean's `prevStale`,
`linking` and `unlinked`. -/
def exOf (ag : Fin m → Cpu) : Ex where
  stale := fun i => ∃ j, RunQueue2.stale (ag j) i
  prev := fun b => ∃ j, RunQueue2.prevStale (ag j) b
  link := fun τ => ∃ j, RunQueue2.linking (ag j) τ
  unl := fun τ => ∃ j, RunQueue2.unlinked (ag j) τ

/-! ## The invariant -/

/-- The agents' tickets against the locks' words, and against each
other. -/
def AgLock (g : Store) (ag : Fin m → Cpu) : Prop :=
  (∀ j, RunQueue2.LockCpu (g "lk_owner" ((ag j).l "q")) (g "lk_next" ((ag j).l "q")) (ag j)) ∧
  (∀ j j', j ≠ j' → RunQueue2.holding (ag j) → RunQueue2.holding (ag j') →
     (ag j).l "q" = (ag j').l "q" → (ag j).l "tk" ≠ (ag j').l "tk")

/-- A pick popped `τ` and has not yet cleared its `qof`. -/
def unlPop (c : Cpu) (τ : Nat) : Prop := c.l "next" = τ ∧ τ ≠ 0 ∧ 150 ≤ c.pc ∧ c.pc ≤ 153

/-- What `qof` says of a thread in a CPU's hands: a popped thread
names the pick's queue until the pick clears the word; a linked
thread names none until its enqueue writes it. -/
structure JP (s : Sys n) : Prop where
  pop : ∀ c τ, unlPop (s.cpu c) τ → s.g "qof" τ = (s.cpu c).l "q" + 1
  lnk : ∀ c τ, linkX (s.cpu c) τ → s.g "qof" τ = 0

/-- The invariant of the joined system, against a state of
scheduler/loop.lean's program and the witnesses of the FIFOs and the
wake lists. -/
structure QI (x : Joint n m) (a : Sys n) (Q : Nat → List Nat) (L : Lists n) : Prop where
  ra  : Reach Scheduler.Loop.prog (init n) a
  e   : E x.p a
  o   : O x.p a
  jq  : JQF x.p Q (srcOf x.ag)
  jw  : JW x.p L
  s   : S x.p a L
  j2  : J2F x.p a Q L (srcOf x.ag)
  lqc : LQ x.p Q L
  mv  : MV x.p Q L (srcOf x.ag)
  jd  : JDF x.p Q (exOf x.ag)
  jp  : JP x.p
  ag  : ∀ j, CpuOK x.p.g Q (x.ag j)
  rng : ∀ j, 3 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 62
  alk : AgLock x.p.g x.ag
  mvU : ∀ j j' τ, RunQueue2.moving (x.ag j) τ → RunQueue2.moving (x.ag j') τ → j = j'

variable {x : Joint n m} {a : Sys n} {Q : Nat → List Nat} {L : Lists n}

/-- `RelF` of the loop's half. -/
theorem QI.rel (h : QI x a Q L) : RelF x.p a (srcOf x.ag) :=
  ⟨h.e, h.o, Q, L, h.jq, h.jw, h.s, h.j2, h.lqc, h.mv⟩

/-! ## The locks between a CPU and an agent -/

theorem ag_holding_of_inCrit {c : Cpu} (h : RunQueue2.inCrit c) : RunQueue2.holding c := by
  unfold RunQueue2.inCrit at h; unfold RunQueue2.holding; omega

/-- A CPU and an agent inside lock sections are at different queues. -/
theorem QI.excl (h : QI x a Q L) {k : Fin n} {j : Fin m} (hk : inCrit (x.p.cpu k))
    (hj : RunQueue2.inCrit (x.ag j)) : lq (x.p.cpu k) ≠ (x.ag j).l "q" := by
  intro e
  have h1 : ltk (x.p.cpu k) = x.p.g "lk_owner" (lq (x.p.cpu k)) := (h.jq.lock.2.1 k).2.2 hk
  have h2 : (x.ag j).l "tk" = x.p.g "lk_owner" ((x.ag j).l "q") := (h.alk.1 j).2.2 hj
  exact h.jq.fl.1 k (holding_of_inCrit hk)
    ⟨j, ag_holding_of_inCrit hj, e.symm, by rw [h2, h1, e]⟩

/-- Two agents inside lock sections of one queue are one agent. -/
theorem QI.aexcl (h : QI x a Q L) {j j' : Fin m} (hj : RunQueue2.inCrit (x.ag j))
    (hj' : RunQueue2.inCrit (x.ag j')) (e : (x.ag j).l "q" = (x.ag j').l "q") : j = j' := by
  apply Classical.byContradiction
  intro hne
  have h1 : (x.ag j).l "tk" = x.p.g "lk_owner" ((x.ag j).l "q") := (h.alk.1 j).2.2 hj
  have h2 : (x.ag j').l "tk" = x.p.g "lk_owner" ((x.ag j').l "q") := (h.alk.1 j').2.2 hj'
  exact h.alk.2 j j' hne (ag_holding_of_inCrit hj) (ag_holding_of_inCrit hj') e (by rw [h1, h2, e])

/-- No CPU is inside the section of a list of an agent's queue while
the agent is inside. -/
theorem QI.no_cr (h : QI x a Q L) {k : Fin n} {j : Fin m} (hj : RunQueue2.inCrit (x.ag j))
    {p' : Nat} (hp : p' < NPRIO) : ¬ crIdx (x.p.cpu k) ((x.ag j).l "q" * NPRIO + p') := by
  rintro ⟨hk, j', hj', e⟩
  exact h.excl hk hj (idx_inj hj' hp e.symm).1

end Scheduler.Whole3
