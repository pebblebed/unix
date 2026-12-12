-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jt
import scheduler.whole4_jn
import scheduler.whole4_prio

/-!
# scheduler/whole4_jp.lean

THE BOUND BY LEVEL, WITH LENDERS BESIDE THE LOOP: WHAT IS TO BE
PROVED (Linear PEB-1181). STATEMENTS ONLY, as
scheduler/whole4_jt.lean's are: the lists, the goal, the discipline
with its budget, the bound's constant and nine statements. NOTHING
IN THIS FILE IS A THEOREM; the nine are proved in
scheduler/whole4_jk.lean. The system is scheduler/whole4_la.lean's
(`Joint n m`); the count is scheduler/whole4_jq.lean's (`jact`).

scheduler/whole4_prio.lean has the bound of the loop ALONE
(`prio_bounded`, `prio_bounded_top`, `prio_fair`, `leaves_by_pop`).
`ahead`, `pos`, `higherIdx` and `isHigherEnq` are its definitions,
unchanged, read here on the joined system's lists.

## What a lender changes

A lender's requeue unlinks a queued thread from anywhere in a list
and links it at the TAIL of another list of the same queue; between
the two the thread is on no list. So, beside the loop's own moves:

  * a thread can ARRIVE on a better list with no enqueue;
  * a thread can LEAVE a list with no pop;
  * the thread the bound is of can itself be unlinked: it leaves
    its list unpopped and comes back at a tail.

A pick still takes the head of the best list that is not empty, as
the lists stand under the queue's lock (scheduler/whole4_ju.lean,
`joint_pick_best`).

## The goal is a STAY

`JPrioQueued d pin lvl τ`: τ is on the list (qOf d pin, lvl). A
pop of τ ends it, and SO DOES A LENDER'S UNLINK OF τ. B1 to B3 are
of one stay on one list, from any state of it: from the last
enqueue or requeue that put τ there, or from later.

Since the pick is limited by level (Linear PEB-726) the goal pending
in B1 to B3 is `JPrioDue`: the stay, AND that no selection of `d`
under way excludes the level: while `d` is between its pass's limit
and its selection's end, `lvl` is within the limit that pass read.
A pass whose limit is better than `lvl` (its CPU's running thread
was read as strictly better and stays runnable) does not serve τ,
and the count stops for it; scheduler/whole4_jt.lean says why the
goal is by the limit read and not by the running thread's level. At
`lvl` 0 the clause is empty: B2 is of the stay alone.

## The statements

* `LentIsList` (L0): a queued thread in no window, popped by no
  pick, whose lent level is `lvl`, is on the list (its queue,
  `lvl`). With scheduler/whole4_jo.lean's `joint_lent_on_list` the
  other way: outside the windows a thread's list IS its lent
  level's, and "better lists" are better lent levels.
* `JointPrioBounded` (B1): while τ stays on (qOf d pin, lvl),
  those `d` waits on, CPUs and lenders, take at most
  `PRIO_MAX_L (n + m) TS R A` steps, `R` being `ahead` at the
  state and `A` the budget left.
* `JointPrioBoundedTop` (B2): on d's pinned queue at level 0 no
  list is better, and the bound needs no budget:
  `(pos + 2) * (LIVE_MAX_L (n + m) TS + 1)`. UNCONDITIONAL IN THE
  BUDGET ONLY: a lender's unlink of τ itself still ends the stay.
* `JointPrioFair` (B3): `F` times the bound in steps of all, where
  every CPU and every lender moves in every `F`: τ has left the
  list.
* `JointLeaves` (B4): a thread leaves a list only by a pick's pop
  of it or by a lender's unlink of it.
* `JointMoveDiffers` (B5): a lender goes on to its unlink only
  from its test of the level, the level it computed not being the
  thread's `qlv` in that state.
* `MoveStable` (B6): from that test to the lender's store of the
  level nobody rewrites the thread's `qlv`.
* `RequeueOtherList` (B7): a lender never links a thread into the
  list it took it from.
* `MovedOnList` (B8): a thread a lender has linked is on the list
  of its queue at the level computed, up to the lender's release.

## What "ahead" counts

LISTS AS THEY STAND, not lent levels: the threads before τ on its
list, every thread on a better level's list of its queue, and,
for the stealable queue, every thread on d's pinned queue. A
thread whose lent level is better than `lvl` but which still
stands on a worse list (inside its lender's window) is NOT ahead;
the lender's link of it into the better list is an arrival. A
thread on a better list whose lent level has fallen is ahead until
its lender unlinks it.

## The budget

`A` counts links into a strictly better list (`higherIdx`) by ANY
party: a wake's or a yield's enqueue (`isHigherEnq`, as for the
loop alone) or a lender's requeue (its stores at runqueue3's 130
and 134). Arrivals at `lvl` and worse, and every unlink, are free.
COARSE IN ONE WAY: a lender that moves a thread from one better
list to another spends 1, though its unlink gave 1 back.

`A` is a hypothesis. Nothing here bounds how many boosts lenders
make.

## A thread in a lender's hands

What is proved of a thread a lender has unlinked: it is
`lenderMoving` (the lender at runqueue3's 119 to 134 with it in
hand); it is on no list, in no enqueue's or pick's hand and moved
by no second lender (scheduler/whole4_lq.lean's S6); the lender is
inside its call, and the call ends within
scheduler/whole4_jw.lean's `lender_call_bounded`.

Once linked it is on the list of its queue at the level the
lender computed, up to the lender's release of the queue's lock:
B8 (`MovedOnList`), proved in scheduler/whole4_jk.lean.

NOT SAID: the thread's fate after that release. The lock is free
then; a pick may pop the thread, or another lender move it, before
this lender's call returns.

## When a lender unlinks

By reading runqueue3.lean's requeue, under the thread's queue's
lock: 94 to 105 compute a level `p` from the lender's reads; 106
reads `qlv`; 107 tests the two. Equal: the lender releases and
returns, and writes no list word. Different: 113 reads `qlv`
again, the unlink is from that level's list (118 or 120) and the
link is at the tail of level `p`'s (130 or 134).

B5 is the test. That `p` is still not the thread's `qlv` at the
unlink and at the link is B6 (`MoveStable`): nobody rewrites `qlv`
of a thread between a lender's test and its store, because the
lender holds the thread's queue's lock and the only stores of
`qlv` are under it. So a lender never links a thread into the list
it took it from: B7 (`RequeueOtherList`). Both are proved in
scheduler/whole4_jk.lean (Linear PEB-1190, its first piece).

"The level it computed" is exact. What a lender's scan read may
not be what memory says by the time it tests (another lender's
add lands meanwhile), so `p` need not be the thread's lent level
then; scheduler/whole4_jo.lean's `joint_stale_has_party` says a
thread left off its level has a party that will look again.

## What these do NOT say

NO BOUND ON τ'S TOTAL WAIT ACROSS REQUEUES. Lenders, any number,
may unlink τ again and again; each stay is bounded and the number
of stays is not. A bound across `M` requeues of τ is statable on
B7, and is not here (Linear PEB-1190).

Nothing of τ while a lender has it in hand but what the section
above lists.

Nothing bounds `A`.

Nothing of more than NCPU = 4 CPUs (Linear PEB-1177) or of x86-TSO
(PEB-1182). Not which CPU pops τ, nor the switch.

## What is read of the kernel, not proved

What scheduler/whole4_jt.lean's header lists.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The lists, the goal and the budget -/

/-- `L` is list `i` of the joined system's state: the chain from
its head by the link word. The state determines it (`JNxt` is a
function). scheduler/whole4_lq.lean's S1 says every state the
joined system reaches has one for every `i`. -/
def JQAt (x : Joint n m) (i : Nat) (L : List Nat) : Prop :=
  Chain (JNxt x) (x.p.g "qhead" i) L

/-- The goal pending: τ is on the list (qOf d pin, lvl). -/
def JPrioQueued (d : Fin n) (pin : Bool) (lvl τ : Nat) (x : Joint n m) : Prop :=
  ∃ Q : Nat → List Nat, (∀ i, JQAt x i (Q i)) ∧ τ ∈ Q (qOf d pin * 4 + lvl)

/-- The goal pending since the pick is limited by level: the stay,
and no selection of `d` under way excludes level `lvl` (while `d`
is between its pass's limit and its selection's end, `lvl` is
within the limit the pass read). -/
def JPrioDue (d : Fin n) (pin : Bool) (lvl τ : Nat) (x : Joint n m) : Prop :=
  JPrioQueued d pin lvl τ x ∧
    ((157 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 206) → lvl ≤ (x.p.cpu d).l "lw")

/-- A lender's link of its thread into list `i`: the store of the
head of an empty list (runqueue3's 130) or of the last thread's
link (134). -/
def lenderLinkP (p : Nat) : Prop := p = 130 ∨ p = 134

/-- The party's next step links a thread into a list strictly
better than (qOf d pin, lvl): a CPU's enqueue, or a lender's
requeue. A lender's `i` is the list it links INTO at 130 and 134:
the requeue reassigns it to its queue's list at the level it
computed (runqueue3's 125, `i := q * 4 + p`) after the unlink,
where `i` was the list unlinked FROM (114; B4 reads it there). -/
def jHigherLink (d : Fin n) (pin : Bool) (lvl : Nat) (x : Joint n m) : Fin n ⊕ Fin m → Prop
  | .inl k => isHigherEnq d pin lvl x.p k
  | .inr j => lenderLinkP (x.ag j).pc ∧ higherIdx d pin lvl ((x.ag j).l "i")

/-- scheduler/whole4_jt.lean's `jsched TS` with a budget: every link
into a strictly better list spends 1 of it, and none is made with
the budget at 0. Links at `lvl` and worse, and unlinks, spend
nothing. -/
def jschedPrio (TS : Nat) (d : Fin n) (pin : Bool) (lvl : Nat) :
    Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n × Nat) where
  ok c x b v := (jsched TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).ok c.1 x b v ∧
    (jHigherLink d pin lvl x b → 0 < c.2)
  next c x b v c' :=
    (jsched TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).next c.1 x b v c'.1 ∧
    (jHigherLink d pin lvl x b → c'.2 + 1 = c.2) ∧ (¬ jHigherLink d pin lvl x b → c'.2 = c.2)

/-- The bound: `R` threads ahead, `A` arrivals on better lists, and
for each a pass that claims; with lenders. -/
def PRIO_MAX_L (N TS R A : Nat) : Nat := (R + A + 2) * (LIVE_MAX_L N TS + 1)

/-! ## The statements -/

/-- L0. A QUEUED THREAD OUTSIDE THE WINDOWS IS ON ITS LENT LEVEL'S
LIST: a thread that names queue `q`, with no party inside a window
of it (scheduler/whole4_jn.lean's `jinside`) and popped by no pick,
whose lent level is `lvl`, is on list (q, lvl). The third
hypothesis is needed: a thread a pick has popped keeps `qof` until
the pick clears it (the loop's 189 to 192), is in no window, and
is on no list. -/
def LentIsList (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (x : Joint n m), JReach x →
    ∀ Q : Nat → List Nat, (∀ i, JQAt x i (Q i)) → ∀ τ q lvl,
      x.p.g "qof" τ = q + 1 → ¬ jinside x τ → (∀ k, ¬ popHand (x.p.cpu k) τ) →
      RunQueue3.Lvl x.p.g τ lvl → τ ∈ Q (q * 4 + lvl)

/-- B1. THE BOUND BY LEVEL, WITH LENDERS: on every schedule the tick
allows on which at most `A` more links are made into lists strictly
better than (qOf d pin, lvl), while τ stays on that list, those `d`
waits on, CPUs and lenders, take at most
`PRIO_MAX_L (n + m) TS R A` steps between them, `R` being the
count ahead of τ in the lists as they stand.

The state is reached from a budget `A0` to `A`, any `A0`: `A` is
the budget LEFT. This is stronger than
scheduler/whole4_prio.lean's `prio_bounded` in its form, not only
different: that theorem asks the run so far to have spent none of
the budget, which no state after an arrival on a better list
meets. -/
def JointPrioBounded (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (pin : Bool) (lvl τ : Nat), lvl < 4 →
    ∀ (TS A0 A : Nat) (c0 c : Clock n) (x : Joint n m),
    Actors.PReach jact (jschedPrio TS d pin lvl) (c0, A0) (jinit n m) (c, A) x →
    ∀ Q : Nat → List Nat, (∀ i, JQAt x i (Q i)) →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat),
      Actors.Paced jact (jschedPrio TS d pin lvl) (c, A) x σ →
      Actors.Awaited jact (JPrioDue d pin lvl τ) (JAw d) x σ k →
      k ≤ PRIO_MAX_L (n + m) TS (ahead Q d pin lvl τ) A

/-- B2. AT THE TOP, NO BUDGET: on d's pinned queue at level 0 no
list is better, and on every schedule `jsched TS` allows the steps
are at most `(pos + 2) * (LIVE_MAX_L (n + m) TS + 1)`, `pos` being
the threads before τ on its list. Unconditional in the budget only:
a lender's unlink of τ ends the stay as a pop does. -/
def JointPrioBoundedTop (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (τ : Nat) (TS : Nat) (c0 c : Clock n) (x : Joint n m),
    Actors.PReach jact (jsched TS) c0 (jinit n m) c x →
    ∀ Q : Nat → List Nat, (∀ i, JQAt x i (Q i)) →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat), Actors.Paced jact (jsched TS) c x σ →
      Actors.Awaited jact (JPrioDue d true 0 τ) (JAw d) x σ k →
      k ≤ (pos τ (Q ((d.val + 8) * 4)) + 2) * (LIVE_MAX_L (n + m) TS + 1)

/-- B3. UNDER A SCHEDULER: if every CPU and every lender moves in
every `F` consecutive steps of such a schedule, then within `F`
times B1's bound τ has left the list, or a selection of `d` is under
way whose limit excludes its level. -/
def JointPrioFair (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (pin : Bool) (lvl τ : Nat), lvl < 4 →
    ∀ (TS A0 A F : Nat) (c0 c : Clock n) (x : Joint n m),
    Actors.PReach jact (jschedPrio TS d pin lvl) (c0, A0) (jinit n m) (c, A) x →
    ∀ Q : Nat → List Nat, (∀ i, JQAt x i (Q i)) → τ ∈ Q (qOf d pin * 4 + lvl) →
    ((157 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 206) → lvl ≤ (x.p.cpu d).l "lw") →
    ∀ σ : Actors.Trace (Fin n ⊕ Fin m),
      Actors.Paced jact (jschedPrio TS d pin lvl) (c, A) x σ → Actors.Fair F σ →
      F * PRIO_MAX_L (n + m) TS (ahead Q d pin lvl τ) A ≤ σ.length →
      ∃ ρ r, σ = ρ ++ r ∧ ¬ JPrioDue d pin lvl τ (Actors.runTrace jact x ρ)

/-- B4. A THREAD LEAVES A LIST ONLY BY A PICK'S POP OF IT OR BY A
LENDER'S UNLINK OF IT: the pick at its pop of that list (pc 188),
the thread in hand; or the lender at one of its unlink's two stores
(runqueue3's 118, 120), that list its index and the thread its
own. -/
def JointLeaves (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (x : Joint n m), JReach x → ∀ (b : Fin n ⊕ Fin m) (v : Nat)
    (Q Q' : Nat → List Nat), (∀ i, JQAt x i (Q i)) → (∀ i, JQAt (jact x b v) i (Q' i)) →
    ∀ i τ, τ ∈ Q i → τ ∉ Q' i →
      (∃ k, b = .inl k ∧ (x.p.cpu k).pc = 188 ∧ (x.p.cpu k).l "pi" = i ∧
        (x.p.cpu k).l "next" = τ) ∨
      (∃ j, b = .inr j ∧ ((x.ag j).pc = 118 ∨ (x.ag j).pc = 120) ∧ (x.ag j).l "i" = i ∧
        (x.ag j).l "t" = τ)

/-- B5. A LENDER GOES ON TO ITS UNLINK ONLY IF THE LEVEL IT COMPUTED
IS NOT THE THREAD'S `qlv`: at its test of the two (runqueue3's
107), a step that lands on the move's first instruction (113) is
from a state in which `qlv` of its thread is not `p`. -/
def JointMoveDiffers (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (x : Joint n m), JReach x → ∀ (j : Fin m) (v : Nat),
    (x.ag j).pc = 107 → ((lstep x j v).ag j).pc = 113 →
    x.p.g "qlv" ((x.ag j).l "t") ≠ (x.ag j).l "p"

/-- B6. BETWEEN A LENDER'S TEST AND ITS STORE OF THE LEVEL, NOBODY
REWRITES ITS THREAD'S `qlv` (Linear PEB-1190, its first piece). The
range is the lender's own pcs of the move, runqueue3's 113 to 135:
from the move's first instruction to the one before its store of
`qlv` (136). Through it the thread's `qlv` is not the level `p` the
lender computed, and from the second read on (114) it is the
lender's `lv`.

The lender holds the thread's queue's lock throughout: it is in its
section there (scheduler/whole4_lt.lean's `lenderIn`), and the
thread names that queue (runqueue3's invariant, `ofRq`). The stores
of `qlv` are four in all, decided over the two listings: the
requeue's own at 136, and the enqueue's, the loop's 71, 131 and
283, each of the storing party's own thread and inside a section of
that thread's queue; the lock excludes a second party there
(runqueue3's `LockInv.mutex`, read across the relation; the same
exclusion as whole4_lt.lean's `lenders_exclude` and
`lender_excludes`). -/
def MoveStable (x : Joint n m) : Prop :=
  ∀ j, (113 ≤ (x.ag j).pc → (x.ag j).pc ≤ 135 →
      x.p.g "qlv" ((x.ag j).l "t") ≠ (x.ag j).l "p") ∧
    (114 ≤ (x.ag j).pc → (x.ag j).pc ≤ 135 →
      (x.ag j).l "lv" = x.p.g "qlv" ((x.ag j).l "t"))

/-- B7. A LENDER NEVER LINKS A THREAD INTO THE LIST IT TOOK IT FROM
(Linear PEB-1190, its first piece). At its unlink (runqueue3's 118,
120) the lender's list is its queue's at `lv`; at its link (130,
134) it is its queue's at `p`; and `lv` is not `p` at either.

What joins the two halves is the listing: `lv` is assigned at 106
and 113 and nowhere from 114 to the link, and `q` at 79 only; so
the list of the unlink, `q * 4 + lv`, and the list of the link,
`q * 4 + p`, are of one `q` and differ. -/
def RequeueOtherList (x : Joint n m) : Prop :=
  ∀ j, (((x.ag j).pc = 118 ∨ (x.ag j).pc = 120) →
      (x.ag j).l "i" = (x.ag j).l "q" * 4 + (x.ag j).l "lv" ∧
      (x.ag j).l "lv" ≠ (x.ag j).l "p") ∧
    (((x.ag j).pc = 130 ∨ (x.ag j).pc = 134) →
      (x.ag j).l "i" = (x.ag j).l "q" * 4 + (x.ag j).l "p" ∧
      (x.ag j).l "lv" ≠ (x.ag j).l "p")

/-- B8. A THREAD A LENDER HAS LINKED IS ON THE LIST OF ITS QUEUE AT
THE LEVEL COMPUTED, UP TO THE LENDER'S RELEASE (Linear PEB-1190).
From the link made to the store of the level (runqueue3's 131, 135,
136) the thread is on list `q * 4 + p`; from that store to the
release of the queue's lock (137 to 143) its `qlv` is `p` and it is
on that list.

The link is one store on each arm: 130 onto an empty list, after
which the lender is at 131; 134 after the last thread, after which
it is at 135. On the second arm 132, 133 and 134 are before the
link (the read of the tail, the thread's back link, the link
itself) and nothing is claimed there. 137 to 143 is reached only
through 136: the arm that does not move releases at 108. 143 is the
release's own pc, the add to the lock's owner word; past it the
lock is free, a pick may pop the thread, and nothing is claimed. -/
def MovedOnList (x : Joint n m) : Prop :=
  ∀ Q : Nat → List Nat, (∀ i, JQAt x i (Q i)) → ∀ j,
    (((x.ag j).pc = 131 ∨ (x.ag j).pc = 135 ∨ (x.ag j).pc = 136) →
      (x.ag j).l "t" ∈ Q ((x.ag j).l "q" * 4 + (x.ag j).l "p")) ∧
    (137 ≤ (x.ag j).pc → (x.ag j).pc ≤ 143 →
      x.p.g "qlv" ((x.ag j).l "t") = (x.ag j).l "p" ∧
      (x.ag j).l "t" ∈ Q ((x.ag j).l "q" * 4 + (x.ag j).l "p"))

end Scheduler.Whole4
