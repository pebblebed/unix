-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jq
import scheduler.whole4_ln

/-!
# scheduler/whole4_jn.lean

QUEUED AT THE LEVEL LENT, WITH LENDERS BESIDE THE LOOP: WHAT IS TO BE
PROVED (Linear PEB-1176). STATEMENTS ONLY, but for three facts of
pcs that say the window ends; the three statements are proved in
scheduler/whole4_jo.lean. scheduler/runqueue3_lent.lean has
these of runqueue3's own program (`lent_queued`, `lent_on_list`);
here they are of scheduler/whole4_la.lean's joined system (`Joint n
m`: the loop on n CPUs, m lenders, one store).

## The level and the window

`RunQueue3.Lvl g τ r` (scheduler/runqueue3_lent.lean): `r` is the
effective level of thread `τ` in memory `g`: at most its base, its
two lending counts equal at every level below `r`, and different at
`r` unless `r` is the base.

`jinside x τ`: some party has `τ` in hand in a WINDOW in which the
list `τ` stands on need not be its level's:

* a lender, from its add to one of `τ`'s lending counts to its
  store of `qlv` after the relink (runqueue3's `inside`: pcs 68,
  70, 71 in the lender's mode, then 74 to 136);
* an enqueue of the loop, from its exchange of `qof` to its store
  of `qlv`, at its three sites (48 to 71, 108 to 131, 260 to 283:
  runqueue3's 161 to 184 through the seats of
  scheduler/whole4_lr.lean).

## The statements

* `JointLentQueued`: a thread whose `qof` names a queue, with no
  party inside a window of it, has `qlv` its level.
* `JointStaleHasParty`: the same read the other way, the form the
  bound by level will use: a queued thread whose `qlv` is not its
  level has a lender past its add, or an enqueue past its
  exchange, with that thread in hand.
* `JointLentOnList`: the same of the list a thread is on, for any
  witness `Q` of the lists: its index is its queue's at its level.
  Not vacuous: scheduler/whole4_lh.lean's `queues_sound` gives such
  a `Q` of every reachable state.

## What these do NOT say

NOTHING of `τ` while `jinside x τ` holds. Between a lender's add to
one of `τ`'s counts and that lender's store of `qlv`, `τ` may stand
on a worse or a better list than its level; a pick in that window
takes the head of the best LIST (scheduler/whole4_jt.lean,
`JointPickBest`), not the best thread by lent level. The
statements say the window is the ONLY time.

THE WINDOW ENDS, by what is proved elsewhere and three facts of pcs
here: a lender inside a window is inside its call
(`lender_window_in_call`), which scheduler/whole4_jw.lean's
`lender_call_bounded` bounds; an enqueue's window at the drain's
and the yield's site is inside `schedule`
(`enqueue_window_in_pass`), bounded by scheduler/whole4_jl.lean's
`joint_pass_bounded`; and the arrival's is NOT inside `schedule`:
it is inside an enqueue outside a pass (`arrival_window_in_work`),
bounded by `joint_work_bounded`. How MANY windows a thread can be
in one after another is not bounded: any number of lenders may add
to its counts.

## Of the model, not of the kernel

* In the joined system a thread's lending counts are moved by the
  LENDER'S OWN add (runqueue3's pcs 63 to 70, the test's stand-in
  for concurrency/lend.c's writers), then the call. That the
  kernel's writers of the counts are these adds is the join to the
  lock (Linear PEB-1142), not this.
* `sched_relevel`'s own-thread arm (a store to `need_resched`) is
  a party of no model (scheduler/whole4_la.lean).
* A lender is a party of its own in the model and a CPU inside the
  lender's bracket in the kernel, so the kernel's instance is
  `m = n` (scheduler/Guarantees.lean, `readL`).

At most NCPU = 4 CPUs (Linear PEB-1177), SC (PEB-1182).
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The window -/

/-- An enqueue of the loop has `τ` between its exchange of `qof` and
its store of `qlv`. -/
def enqWindow (c : Cpu) (τ : Nat) : Prop :=
  c.l "et" = τ ∧ ((48 ≤ c.pc ∧ c.pc ≤ 71) ∨ (108 ≤ c.pc ∧ c.pc ≤ 131) ∨ (260 ≤ c.pc ∧ c.pc ≤ 283))

/-- Some party has `τ` in hand in a window. -/
def jinside (x : Joint n m) (τ : Nat) : Prop :=
  (∃ j, RunQueue3.inside (x.ag j) τ) ∨ ∃ k, enqWindow (x.p.cpu k) τ

/-! ## The window ends: three facts of pcs -/

/-- A lender inside a window is inside its call. -/
theorem lender_window_in_call {c : Cpu} {τ : Nat} (h : RunQueue3.inside c τ) : inCall c := by
  unfold RunQueue3.inside at h
  unfold inCall LRET
  omega

/-- The drain's and the yield's enqueue's windows are inside
`schedule`. -/
theorem enqueue_window_in_pass {c : Cpu} {τ : Nat} (h : enqWindow c τ) (hp : 83 ≤ c.pc) :
    inSched c.pc := by
  unfold enqWindow at h
  unfold inSched
  omega

/-- The arrival's enqueue's window is inside an enqueue outside a
pass. -/
theorem arrival_window_in_work {c : Cpu} {τ : Nat} (h : enqWindow c τ) (hp : c.pc < 83) :
    inWork c.pc := by
  unfold enqWindow at h
  unfold inWork
  omega

/-! ## The statements -/

/-- Q1. QUEUED AT THE LEVEL LENT: a thread whose `qof` names a queue
stands at its level whenever no party is inside a window of it. -/
def JointLentQueued (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (x : Joint n m), JReach x → ∀ τ, x.p.g "qof" τ ≠ 0 →
    ¬ jinside x τ → RunQueue3.Lvl x.p.g τ (x.p.g "qlv" τ)

/-- Q2. WHAT IS STALE HAS A PARTY: the contrapositive. -/
def JointStaleHasParty (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (x : Joint n m), JReach x → ∀ τ, x.p.g "qof" τ ≠ 0 →
    ¬ RunQueue3.Lvl x.p.g τ (x.p.g "qlv" τ) → jinside x τ

/-- Q3. THE LIST IS THE LEVEL'S: a thread on list `i` of a witness
of the lists, with no party inside a window of it, names the
list's queue and has the list's level for its own. -/
def JointLentOnList (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (x : Joint n m), JReach x → ∀ Q : Nat → List Nat, ListsOK x Q →
    ∀ i τ, τ ∈ Q i → ¬ jinside x τ →
      x.p.g "qof" τ = i / 4 + 1 ∧ RunQueue3.Lvl x.p.g τ (i % 4)

end Scheduler.Whole4
