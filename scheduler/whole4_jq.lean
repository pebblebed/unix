-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jf
import model.Actors

/-!
# scheduler/whole4_jq.lean

THE PASS'S BOUND WITH LENDERS BESIDE THE LOOP: WHAT IS TO BE PROVED
(Linear PEB-1165, piece D4). STATEMENTS ONLY, as
scheduler/whole4_lq.lean's are: the count, whom a CPU or a lender
waits on, the measure, and four statements, with a fifth, the
drain alone (J5; Linear PEB-1183), at the end. NOTHING IN THIS FILE
IS A THEOREM. J1 and J2 are scheduler/whole4_jl.lean's
`joint_pass_bounded` and `joint_work_bounded`; J3 is
scheduler/whole4_jw.lean's `lender_call_bounded`; J4 is
scheduler/whole4_jy.lean's `joint_schedule_fair`. The system is
scheduler/whole4_la.lean's: n CPUs of the loop, m lenders on the
requeue's path, one store.

## The count

A step of the joined system is a CPU's or a lender's (`jact`; a
lender whose call has returned calls again). `JCharged K P A x σ c`
is scheduler/whole4_live.lean's `Charged` with lenders among the
actors: along σ from x, while P is pending, the steps of whoever
is awaited (A) and the lock-order checker's charges on them come
to c. A lender's step is charged as a CPU's is at the same point
of the lock (`lcharge`): the admission at its fetch-add, the record
at the test that finds its ticket served, the drop at its release.
These are the kernel's charges, read in the C: the kernel's lender
takes the queue's lock through the checked primitive
(scheduler/runqueue3.c, sched_requeue_lent: corelock_acquire at
line 102, corelock_release at 105, 113 and 125: one acquire, three
releases, as the listing has them).

## Whom a CPU waits on

`JAw d`: as scheduler/whole4_live.lean's `Aw`, and, while `d`
holds a ticket not yet served, also the LENDER that holds the
ticket being served.

## Where a lender's rank enters, and why 69

`jwait` is what the tenures ahead of a waiting CPU cost it: the
loop's `wait` over the CPUs, and over the lenders `lcostAhead`. A
lender ahead whose ticket is not yet served costs a whole tenure,
K.tenure = K.core + K.record + K.drop, as a CPU ahead does. A
lender ahead whose ticket IS being served costs `lcost`: its rank
`lrank` (scheduler/whole4_lt.lean), the record if it has not yet
left its spin, the drop. For the measure not to rise when the
ticket ahead comes to be served, `lcost` must be at most K.tenure,
so `lrank` at most K.core. `lrank` is at most LENDER_TENURE_MAX =
6 + REQUEUE_SECTION_MAX = 69 (the spin's exit, then the requeue's
section: a scan of the lending counts, an unlink, a link, the count
of loans taken back) and can be that much; the loop's own longest
tenure, CORE, is 53 (the pick's). So the statements ask
LENDER_TENURE_MAX ≤ K.core, where the loop alone asks CORE ≤
K.core (`Costs.OK`), and a build's `core` must be at least 69.
scheduler/whole4_jf.lean's `lender_work` is what makes `lcost`
fall at each step of the served lender: it is where the run
queues' list proof (PEB-1171) enters.

## The measure

`jmu K x d` is scheduler/whole4_live.lean's `mu` with `jwait` for
`wait` and every constant taken at n + m parties:

    rest K (n + m) (cpu d)  +  pn  +  jlockPart

## The over-count

The bound is SCHED_MAX_OF K (n + m): every lender is one more
party at every lock. The kernel's CPU is in its pass or lending
and never both, so read at m = n the bound counts each CPU twice,
and is about twice what a system with one party a CPU would give.
That system is a different joined system and is not built.

## Under a schedule (J4)

`JointScheduleFair`: if every party takes a step in every F
consecutive steps of the joined system, a CPU that has entered its
pass has left it within F * SCHED_MAX_L (n + m) steps of all
parties. Its costs are `LPLAIN`: a tenure of LENDER_TENURE_MAX
(69), nothing charged, because a schedule's fairness counts steps
and the checker's charges have no meaning for a schedule. The loop
alone's `schedule_fair` and SCHED_MAX are not changed.

How a run of the kernel is read as one of these. `Actors.Fair F`
asks that every LENDER take a step in every F consecutive steps; in
the kernel a CPU that is not lending is no lender doing anything.
The model's lender returns and calls again at once, and a call
whose thread is on no queue goes out without the lock
(runqueue3's 75 to 76). Such a thread always exists, an idle
thread: its qof is 0 at every reachable state
(scheduler/whole4_lz.lean, `workers_listed`). So a run of the
kernel in which nobody lends is a run of the model with the
lenders' idle calls interleaved, and F is counted over n + m
parties, the idle calls' steps included. One difference: every
call of the model's lender, an idle one too, first moves one of its
thread's lending counts (runqueue3's `bump`); for an idle call that
is a count of an idle thread, which the kernel's idle CPU does not
write and no statement proved here reads for a thread on no queue.
It is the same over-count as the n + m in the constant, said in the
same terms: sound, about twice, and a model with one party a CPU is
a different joined system and is not built.

This paragraph is a READING of the model against the kernel, in
prose. It is not a theorem relating a run of the kernel to a run
of the model. And it rests on the lent layer's statements (what a
thread's lending counts say of its level; Linear PEB-1176) not
being among what is proved of the joined system: whoever carries
them to the loop with lenders must look at the idle call's count
again.

## What these do not say

Nothing of more than NCPU = 4 CPUs (Linear PEB-1177), of x86-TSO
(PEB-1182), of the tick's schedules (PEB-1180) or of what a queued
thread waits (PEB-1179, PEB-1181). A lender's call is bounded
(`LenderCallBounded`) in steps of the lender and of those it waits
on; that some schedule gives it those steps is not said.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The count -/

/-- A step of the joined system by a CPU of the loop or by a lender;
a lender whose call has returned calls again. -/
def jact (x : Joint n m) : Fin n ⊕ Fin m → Nat → Joint n m
  | .inl k, v => { x with p := step prog x.p k v }
  | .inr j, v => if (x.ag j).pc = LRET then lcall x j else lstep x j v

/-- The checker's steps attached to a lender's next step: as a CPU's
at the same point of the lock. -/
def lcharge (K : Costs) (c : Cpu) : Nat :=
  if c.pc = 81 then K.adm
  else if c.pc = 89 ∨ c.pc = 108 ∨ c.pc = 143 then K.drop
  else if c.pc = 83 ∧ c.l "sv" = c.l "tk" then K.record
  else 0

/-- The charge on an actor's next step. -/
def jcharge (K : Costs) (x : Joint n m) : Fin n ⊕ Fin m → Nat
  | .inl k => charge K (x.p.cpu k)
  | .inr j => lcharge K (x.ag j)

/-- `Charged`, of the joined system. -/
inductive JCharged (K : Costs) (P : Joint n m → Prop) (A : Joint n m → Fin n ⊕ Fin m → Prop) :
    Joint n m → List ((Fin n ⊕ Fin m) × Nat) → Nat → Prop
  | nil (x : Joint n m) : JCharged K P A x [] 0
  | hit {x : Joint n m} {a : Fin n ⊕ Fin m} {v : Nat} {σ : List ((Fin n ⊕ Fin m) × Nat)}
      {c : Nat} : P x → A x a → JCharged K P A (jact x a v) σ c →
      JCharged K P A x ((a, v) :: σ) (c + 1 + jcharge K x a)
  | miss {x : Joint n m} {a : Fin n ⊕ Fin m} {v : Nat} {σ : List ((Fin n ⊕ Fin m) × Nat)}
      {c : Nat} : P x → ¬ A x a → JCharged K P A (jact x a v) σ c →
      JCharged K P A x ((a, v) :: σ) c

/-! ## Whom a CPU waits on -/

/-- The actor CPU `d` is waiting on: a CPU as in the loop alone; a
lender, when it holds the ticket being served at the lock `d` holds
an unserved ticket of. -/
def JAw (d : Fin n) (x : Joint n m) : Fin n ⊕ Fin m → Prop
  | .inl k => Aw d x.p k
  | .inr j => inTenure (x.p.cpu d).pc ∧
      x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d) ∧
      lholds (x.ag j) (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d)))

/-- The same for an enqueue outside a pass. -/
def JAwW (d : Fin n) (x : Joint n m) : Fin n ⊕ Fin m → Prop
  | .inl k => AwW d x.p k
  | .inr j => inTenure (x.p.cpu d).pc ∧
      x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d) ∧
      lholds (x.ag j) (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d)))

/-! ## The measure -/

/-- A served lender's cost to those behind it: its steps to its
release, the record if it has not yet left its spin, the drop. -/
def lcost (K : Costs) (c : Cpu) : Nat :=
  lrank c + (if lph c.pc = 46 then 0 else K.record) + K.drop

/-- What a lender costs a CPU waiting with ticket `tk` at lock `q`
whose owner word reads `o`. -/
def lcostAhead (K : Costs) (o q tk : Nat) (c : Cpu) : Nat :=
  if lph c.pc ≠ 0 ∧ c.l "q" = q ∧ c.l "tk" < tk then
    (if c.l "tk" = o then lcost K c else K.tenure)
  else 0

/-- The tenures ahead of `c` at its lock: the CPUs' and the
lenders'. -/
def jwait (K : Costs) (x : Joint n m) (c : Cpu) : Nat :=
  wait K x.p c + cpuSum x.ag (lcostAhead K (x.p.g "lk_owner" (lq c)) (lq c) (ltk c))

/-- A ticket's tenure for its holder, lenders among those ahead. -/
def jlockPart (K : Costs) (x : Joint n m) (c : Cpu) : Nat :=
  if inTenure c.pc then
    (if x.p.g "lk_owner" (lq c) = ltk c then ownerCost K c
     else SECM c + 6 + K.record + K.drop + jwait K x c)
  else 0

/-- **The measure of a pass, with lenders.** -/
def jmu (K : Costs) (x : Joint n m) (d : Fin n) : Nat :=
  rest K (n + m) (x.p.cpu d) + pn x.p.g (x.p.cpu d) + jlockPart K x (x.p.cpu d)

/-- The measure of an enqueue outside a pass, with lenders. -/
def jmuW (K : Costs) (x : Joint n m) (d : Fin n) : Nat :=
  restW K (n + m) (x.p.cpu d) + jlockPart K x (x.p.cpu d)

/-! ## A lender's call -/

/-- A lender's own steps from its call's entry to its ticket's
fetch-add, at most; and from its release to its return. -/
def LHEAD : Nat := 16
def LTAIL : Nat := 6

/-- **A lender's call's bound**: its steps to the lock, its
admission, the tenures ahead (every other party's), its own tenure
(its rank's ceiling, the record, the drop), its steps to return. -/
def LEND_CALL_MAX_OF (K : Costs) (N : Nat) : Nat :=
  LHEAD + 1 + K.adm + (N - 1) * K.tenure +
    (LENDER_TENURE_MAX + K.record + K.drop) + LTAIL

/-- A lender is inside a call. -/
def inCall (c : Cpu) : Prop := c.pc ≠ LRET

/-- Whom lender `j` waits on: while it holds a ticket not yet served,
the CPU or the lender that holds the ticket being served; otherwise
itself. -/
def LAw (j : Fin m) (x : Joint n m) : Fin n ⊕ Fin m → Prop :=
  fun a =>
    if lph (x.ag j).pc ≠ 0 ∧ x.p.g "lk_owner" ((x.ag j).l "q") ≠ (x.ag j).l "tk" then
      (match a with
       | .inl k => HoldsTicket (x.p.cpu k) ((x.ag j).l "q") (x.p.g "lk_owner" ((x.ag j).l "q"))
       | .inr j' => lholds (x.ag j') ((x.ag j).l "q") (x.p.g "lk_owner" ((x.ag j).l "q")))
    else a = .inr j

/-! ## The statements -/

/-- J1. THE PASS IS BOUNDED, WITH LENDERS. For a build's charges K
whose `core` is at least a lender's tenure, at no more than NCPU
CPUs and any number m of lenders: from a pass's entry (83) in a
state the joined system reaches, the steps of those CPU `d` waits
on, CPUs and lenders, with their charges, come to at most
SCHED_MAX_OF K (n + m). -/
def JointPassBounded (n m : Nat) : Prop :=
  ∀ (K : Costs), K.OK → LENDER_TENURE_MAX ≤ K.core → n ≤ Scheduler.Loop.NCPU →
    ∀ (d : Fin n) (x : Joint n m), JReach x → (x.p.cpu d).pc = 83 →
      ∀ (σ : List ((Fin n ⊕ Fin m) × Nat)) (c : Nat),
        JCharged K (fun y => inSched (y.p.cpu d).pc) (JAw d) x σ c → c ≤ SCHED_MAX_OF K (n + m)

/-- J2. ONE ENQUEUE OUTSIDE A PASS IS BOUNDED, WITH LENDERS: from
the thread's assignment (34), at most WORK_OF K (n + m). -/
def JointWorkBounded (n m : Nat) : Prop :=
  ∀ (K : Costs), K.OK → LENDER_TENURE_MAX ≤ K.core → n ≤ Scheduler.Loop.NCPU →
    ∀ (d : Fin n) (x : Joint n m), JReach x → (x.p.cpu d).pc = 34 →
      ∀ (σ : List ((Fin n ⊕ Fin m) × Nat)) (c : Nat),
        JCharged K (fun y => inWork (y.p.cpu d).pc) (JAwW d) x σ c → c ≤ WORK_OF K (n + m)

/-- J3. A LENDER'S CALL IS BOUNDED: from its entry (runqueue3's 3,
the choice of a thread) to its return, the steps of those lender
`j` waits on (itself; the holder of the ticket being served while
its own is not), with their charges, come to at most
LEND_CALL_MAX_OF K (n + m). -/
def LenderCallBounded (n m : Nat) : Prop :=
  ∀ (K : Costs), K.OK → LENDER_TENURE_MAX ≤ K.core → n ≤ Scheduler.Loop.NCPU →
    ∀ (j : Fin m) (x : Joint n m), JReach x → (x.ag j).pc = 3 →
      ∀ (σ : List ((Fin n ⊕ Fin m) × Nat)) (c : Nat),
        JCharged K (fun y => inCall (y.ag j)) (LAw j) x σ c → c ≤ LEND_CALL_MAX_OF K (n + m)

/-! ## Under a schedule -/

/-- A build's costs with a lender's tenure and nothing charged. -/
def LPLAIN : Costs := { core := LENDER_TENURE_MAX, adm := 0, record := 0, drop := 0, serve := 0 }

/-- The plain bound with lenders, in the model's steps. -/
def SCHED_MAX_L (N : Nat) : Nat := SCHED_MAX_OF LPLAIN N

/-- J4. A PASS ENDS UNDER A FAIR SCHEDULE, WITH LENDERS: if every CPU
and every lender takes a step in every F consecutive steps, a CPU
that has entered its pass (83) in a state the joined system reaches
has left it within F * SCHED_MAX_L (n + m) steps. -/
def JointScheduleFair (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (x : Joint n m), JReach x → (x.p.cpu d).pc = 83 →
    ∀ (F : Nat) (σ : Actors.Trace (Fin n ⊕ Fin m)), Actors.Fair F σ →
      F * SCHED_MAX_L (n + m) ≤ σ.length →
      ∃ τ r, σ = τ ++ r ∧ ¬ inSched ((Actors.runTrace jact x τ).p.cpu d).pc

/-! ## The drain alone -/

/-- In the drain (scheduler/whole4_fair.lean's `InDrain`, of the
loop's half of the state). -/
def JInDrain (d : Fin n) (x : Joint n m) : Prop := 83 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 141

/-- The drain's bound with lenders: whole4_fair.lean's `DRAIN_MAX`
with the plain lock and a lender's tenure, at `N` parties. -/
def DRAIN_MAX_L (N : Nat) : Nat := DB * TB LPLAIN N + 11

/-- J5. THE DRAIN IS BOUNDED BY ITS BATCH, WITH LENDERS: from a
pass's entry (83) in a state the joined system reaches, those the
CPU waits on, CPUs and lenders, take at most `DRAIN_MAX_L (n + m)`
steps before the drain is over, whatever is on the list and on any
schedule. Proved: scheduler/whole4_jy.lean's `joint_drain_bounded`
(Linear PEB-1183). -/
def JointDrainBounded (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (x : Joint n m), JReach x → (x.p.cpu d).pc = 83 →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat),
      Actors.Awaited jact (JInDrain d) (JAw d) x σ k → k ≤ DRAIN_MAX_L (n + m)

end Scheduler.Whole4
