-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_inv
import concurrency.lendlock_place
import model.Pace

/-!
# concurrency/gatelock2_ws.lean

THE WAITER THAT HAS LOST, AND THE LOANS TAKEN BACK: WHAT IS TO BE
PROVED of concurrency/gatelock2.lean's lock (Linear PEB-1144).
STATEMENTS ONLY. NOTHING IN THIS FILE IS A THEOREM OF THE LOCK'S
REACHABLE STATES; what is decided here is of the listing's text
alone (`waive_pcs`, `call_pcs`), so that two definitions can be
read. The proofs come in this family's later files, each ending
`: X n` for the `X` here. PROVED SO FAR: `WaiterHanded`,
`WaiterWakes`, `WaiterExit` (concurrency/gatelock2_handed.lean:
`waiter_handed`, `waiter_wakes`, `waiter_exit`), `WaiterPassed`
(gatelock2_passed.lean: `waiter_passed`), `WaiterBounded` and
`LostBounded` at the one instance below (gatelock2_bounded.lean:
`waiter_bounded`; gatelock2_lost.lean: `lost_bounded`),
`BacksOnce` (gatelock2_waive.lean: `backs_once`), `BacksAcquire`
(gatelock2_wacq.lean: `backs_acquire`), `LendsBounded`
(gatelock2_lends.lean: `lends_bounded`). `pushing`, read by
`GoodOp`, is concurrency/gatelock2_inv.lean's.

Pcs are gatelock2.lean's (598 instructions). The ones named:

    33, 252     `lo = 1`: the thread has LOST (it spun out; it was
                woken and goes round again)
    54          the store of `lost[self]` from `lo`, chain held
    56          the enrolment, `on[self] = l`
    94          the link's last store; from 95 the thread is on its
                level's list
    246..250    the sleep loop
    254         the compare-and-swap of the owner word; 255 after it
    153, 372    the walk's waive, in the enroller's walk and in the
                losing release's
    484         the pop's clear of `on[t]`
    543         the hand of the gate to the thread popped
    547         the wake

## The statements

* `WaiterHanded` (W1): a sleeper that has lost and is off the queue
  has the gate, or the release that popped it holds the gate and
  has it in hand. No hypothesis.
* `WaiterWakes` (W2): it leaves its sleep only holding the gate.
* `WaiterExit` (W3): its wait ends only by its own taking of the
  lock.
* `WaiterPassed` (W4): while it waits on the queue, OTHERS TAKE THE
  LOCK at most `R + A + 2` times. Takings, not attempts.
* `WaiterBounded` (W5): from the queue, those awaited take at most
  `WAITER_MAX` steps between them.
* `LostBounded` (W5'): the same with the clock started AT THE LOSS,
  the step that sets `lo`: `LOSS_OWN + SLOW` more for the thread's
  way to the queue.
* `BacksOnce` (C1), `BacksAcquire` (C2): at most one loan is taken
  back from a thread by others while it takes no step; and in one
  acquire. WHO LOSES A LOAN under this lock, on every run seen: a
  thread popped WITHOUT the gate (asleep for the first time, not
  lost) that is still on its way when another takes the gate past
  it; the next enroller finds the record lending to it.
* `LendsBounded` (C3): adds to a thread's `lent` counts by others
  while it takes no step are at most `NCLASS * NPRIO`, BY THE
  MODEL'S THREE LOCKS (the statement's comment).

## The budget of arrivals, in W4, W5 and W5'

`A` is a hypothesis in each: the number of threads still to be
linked ahead of the waiter. The lock serves the best level first
(strict priority is the kernel's liveness promise), so a thread
that enrols at a better level than the waiter's goes ahead of it,
and the lock does not bound how many do. `lockPrio` charges 1 for
each link into a level strictly better than the waiter's own at the
time; and, in W5' only, while the waiter is not yet on the queue,
1 for each link into the lock's queue at any level, since the
waiter's level is not fixed before its own link. That stretch is
short, `LOSS_OWN` of the waiter's own steps and one chain lock's
wait and section, so the extra charge is of arrivals in it alone;
and `R` there is the queue as it stands at the loss, every level,
which a caller can count at the loss. A CALLER HAS THE
BUDGET BY SHOWING that at most `A` such links are made on the
schedule it speaks of: with every thread of the lock at one level,
or the waiter at level 0, `A = 0` once it is linked.

## The constants are PROVISIONAL in one place

`WAITER_MAX`'s count of rounds is `R + A + 2`. The landed
`woken_within` (concurrency/gatelock_wake.lean) has `+ n` where a
release in flight is counted a CPU; with every pop made by the
gate's holder one release is in flight at a time, which is what
`+ 2` supposes. If the proof needs `+ n` the statement is changed
before the proof lands, and said. On the simulator
(concurrency/gatelock2_sim.py, `w4`) the most takings seen over
`R + A`, at any state of any wait, is 1.

## Three statements were FALSE as first landed, and are mended

The first two were found by running each on the simulator word for
word, before any proof; the third by reading, before its proof, and
then run. The lock was at fault in none.

* W4 (and with it W5, W5'), as landed in f76fb83. `AheadLe` spoke
  only of a waiter on a level's list. A walker that moves the
  waiter to a better level unlinks it and then links it again (223
  to 236, and 442 to 455), and between the two it is on no list:
  `AheadLe` then held of `R = 0`, and W4 claimed at most `A + 2`
  takings from that state. The run: 8 CPUs, seed 9012, step 181556
  (`w4lit thin`, the simulator's scheduler as it was before
  2026-12-07; 57,000,000 steps under the corrected one have not
  found another): a waiter moved from level 3 to level 1 behind
  four threads, which then took the lock. MENDED: `AheadLe` now asks,
  of a waiter enrolled on the lock and on no list, the whole
  queue's length. And `arrives` no longer counts the waiter's own
  relink as an arrival ahead of it, which had charged the caller
  one of `A` for every such move.
* W1, as landed in f76fb83. `inHand` read the thread popped from
  the release's `t` throughout. From 496 to 503 the release hands
  the lock's turnstile on to the next sleeper, with that sleeper
  in `t` and the thread popped in `wk`; there `inHand` was false of
  the thread popped and W1 with it (`wslit`, on every plain run).
  MENDED: `inHand` reads `wk` on that stretch.
* W5' WAS FALSE AS FIRST WRITTEN (to 7b3c3bf). `WAw'` counted the
  thread itself awaited all the way from its loss to its link:
  `m = w ∨ LAw w s m`. On that way it waits for its lock's chain
  lock, spinning (43 to 46: test, pause, reload, jump back), and
  while the chain's holder is not scheduled each spin step is its
  own, was counted, and nothing bounds them: after the four steps
  the whole state is as before them (`sched=lossspin` with
  `w5plit`: a cycle of counted steps). MENDED: the clause is
  `LAw w s m` alone, the chain ranking's awaited set, which names
  the thread itself wherever it does not wait unserved and the
  chain's holder (or whom that holder awaits) where it does.
  THE CORRECTED FORM DOES NOT COUNT THE WAITER'S OWN SPIN STEPS
  WHILE IT WAITS UNSERVED FOR ITS CHAIN LOCK. `LostBounded`'s own
  text, `LOSS_OWN`, `lossPrio` and `AheadLe'` are as they were.

W2 and W3 hold word for word on the same runs (`ws`), and each of
W1, W2, W3 fails on the release that frees the gate where it
should hand it (`nohand`). Read again for a hypothesis true of
nothing, or an `R`, `A` or `c` left free: none found beyond the two
above. `A0` in W4 to W5' is free on purpose (the budget the run
started with); `Handed` in W3 is asked of every lock, and no path
takes a gate and lets it go without taking the lock.

## What these do NOT say

Nothing of a thread that has NOT lost: asleep for the first time it
is woken once without the gate, by design, and may be passed.

W4 and W5 start on the queue. W5' starts at the loss; from the
acquire's entry to the loss (at most ADAPTIVE_SPIN_MAX failed tries
while the gate's holder runs, or one sleep) nothing is said.

W5' IS OF AWAITED STEPS AND SAYS NOTHING OF HOW OFTEN THE LOCK IS
TAKEN PAST A THREAD BETWEEN ITS LOSS AND ITS LINK. On that stretch
only its chain ranking's CPU is awaited; threads that find the gate
free take and release the lock without queueing, any number of
times, and none of those takings is counted or bounded. The count
of takings (W4) starts at the link, from the queue as it then
stands.

W5 and W5' are under `GoodOp` and `NoNest` throughout the wait:
that a holder releases, and that the lock's holder is not itself
blocked in an acquire of another lock. A holder so blocked has a
bound of its own only once it has lost; composing the two over the
lock classes is not here.

## The parameters of W5 and W5', and their one instance

`Aw` and `ACQ` in W5 and W5', and `LAw`, `SLOW` in W5', are
ARGUMENTS of the definitions: none is bound by an exists or chosen
inside one. They are arguments because the family's files that
define them were not yet ported to this listing when this was
written, and two of the four changed with it. ONE INSTANCE IS
PROVED AND NOTHING IS PROMISED OF ANY OTHER:

    waiter_bounded : WaiterBounded n AAw (ACQ_OWED_MAX n)
    lost_bounded : LostBounded n LAw AAw
      (LEND_WAIT n 1 + LEND_SECTION_MAX n 1) (ACQ_OWED_MAX n)

`AAw S D l` is whom the taking of a wanted lock awaits
(gatelock2_progress.lean) and `LAw` whom a thread at a chain lock
awaits (gatelock2_bound.lean: `wait_bounded`, `tenure_bounded`).
`ACQ_OWED_MAX n S D` is the bound of one taking while no release of
the lock leaves at an empty turnstile (`acquire_noempty_bounded`),
which holds through the whole wait of a thread that has lost
(gatelock2_bounded.lean, `waits_no_empty`); it is the smaller of
the two bounds. THE INSTANCE AT `ACQ_MAX n`, the bound of a taking
with no such premise, IS NOT PROVED AS A THEOREM; it would follow
from `ACQ_OWED_MAX n S D ≤ ACQ_MAX n S D`. A page that cites these
cites the instance and not the scheme.

C1 to C3 are of a stretch in which the thread takes NO STEP; a
thread off its CPU, or preempted anywhere, is that. They do not
say what the thread's own steps return, that a loan taken back
lowers the thread's level, or anything of the requeue.

A LOAN REPLACED BY A BETTER ONE IS NOT A LOAN TAKEN BACK. When a
walk finds the record lending to the same thread at a worse level
it adds to `lent` at the new level and to `back` at the old (the
`back` adds are 142 and 171; 361 and 390 in the losing release's
walk; 535 in the wake's loan). That add is not counted by C1 or C2,
and `takesBack` is the waive alone (`waive_pcs`): the thread is
lent to by that lock before and after, its level does not fall,
and the requeue a taking-back can cost it is not owed. Its `lent`
add IS counted by C3.

THE COUNTS ARE OF ADDS AND NOT OF CALLS: `lend_changed` is called
after one add, after two (a loan replaced by a better: `lent` at the new
level, `back` at the old) and after none (the loan found already
as good); `call_pcs` lists the calls. The calls on one thread in
such a stretch are NOT bounded by the lock: every enroller's walk
that reaches a lock the thread holds makes one. Nothing is said
here of what a call with no add does.

Sequential consistency; at most MAX_CPUS = 8 CPUs.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS)
open Concurrency.Turnstile2 (Placed better waiters)

variable {n : Nat}

/-- The kernel's CPUs (scheduler/ccb.h, `MAX_CPUS`). -/
def WS_MAX_CPUS : Nat := 8

/-! ## The waiter -/

/-- Lock `l`'s gate names thread `w`, which has not yet taken `l`,
and nobody owns `l`: `w` was handed the gate asleep, or has won it.
concurrency/gatelock_waiter.lean's `Handed`. -/
def Handed (s : Sys n) (l : Nat) (w : Fin n) : Prop :=
  s.g "owner" l = 0 ∧ s.g "gate" l = w.val + 1 ∧ (s.cpu w).pc ≤ 254

/-- Thread `w` sleeps on `l` having lost: linked on `l`'s queue, or
popped from it and not yet out of its sleep loop, its `lost` word
set. -/
def LostAsleep (s : Sys n) (l : Nat) (w : Fin n) : Prop :=
  (s.cpu w).l "l" = l ∧ 95 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 250 ∧
    s.g "lost" (w.val + 1) ≠ 0

/-- A release has popped thread `τ` of `l` and has not yet written
the gate. The thread popped is in the release's `t`, but for the
stretch where the release hands the lock's turnstile on to the next
sleeper (496 to 503): there `t` is that sleeper and the thread
popped is kept in `wk`. That the thread so read IS the thread the
release popped at 484 (gatelock2_sleep.lean's `pT`):
gatelock2_handed.lean, `inHand_popped`. -/
def inHand (c : Cpu) (τ l : Nat) : Prop :=
  484 < c.pc ∧ c.pc ≤ 543 ∧ c.l "l" = l ∧
    (((496 ≤ c.pc ∧ c.pc ≤ 503) ∧ c.l "wk" = τ) ∨
      (¬ (496 ≤ c.pc ∧ c.pc ≤ 503) ∧ c.l "t" = τ))

/-- W1. A SLEEPER THAT HAS LOST AND IS OFF THE QUEUE HAS THE GATE,
OR THE RELEASE THAT POPPED IT HOLDS THE GATE AND HAS IT IN HAND. No
hypothesis but that the state is reached.
NOT SAID: anything of a sleeper whose `lost` word is clear; how
long it sleeps. -/
def WaiterHanded (n : Nat) : Prop :=
  n ≤ WS_MAX_CPUS → ∀ s : Sys n, Reach prog (init n) s →
    ∀ (w : Fin n) (l : Nat), LostAsleep s l w → s.g "on" (w.val + 1) = 0 →
      Handed s l w ∨ ∃ r : Fin n, inHand (s.cpu r) (w.val + 1) l ∧
        s.g "gate" l = r.val + 1 ∧ s.g "owner" l = 0

/-- W2. IT LEAVES ITS SLEEP ONLY HOLDING THE GATE: a step after
which `w` no longer sleeps on `l` having lost leaves it handed.
NOT SAID: that it leaves. -/
def WaiterWakes (n : Nat) : Prop :=
  n ≤ WS_MAX_CPUS → ∀ s : Sys n, Reach prog (init n) s →
    ∀ (w : Fin n) (l : Nat) (k : Fin n) (v : Nat), LostAsleep s l w →
      ¬ LostAsleep (step prog s k v) l w → Handed (step prog s k v) l w

/-- The wait: asleep having lost, or handed and not yet the owner. -/
def WaitsLost (s : Sys n) (l : Nat) (w : Fin n) : Prop :=
  LostAsleep s l w ∨ Handed s l w

/-- W3. THE WAIT ENDS ONLY BY THE WAITER'S OWN TAKING OF THE LOCK:
a step that ends it is `w`'s compare-and-swap of the owner word,
and it wins. -/
def WaiterExit (n : Nat) : Prop :=
  n ≤ WS_MAX_CPUS → ∀ s : Sys n, Reach prog (init n) s →
    ∀ (w : Fin n) (l : Nat) (k : Fin n) (v : Nat), WaitsLost s l w →
      ¬ WaitsLost (step prog s k v) l w →
        k = w ∧ (s.cpu w).pc = 254 ∧ (step prog s k v).g "owner" l = w.val + 1

/-! ## What is ahead of it, and the budget -/

/-- At most `R` threads will be popped before `w`, as the queue of
`l` stands: those before it on its level and all on better levels;
and, while `w` is enrolled on `l` and on no level's list (a walker
has unlinked it to move it and has not yet linked it again, or its
own link or its pop is half made), every thread on the queue.
Of a `w` not enrolled on `l` it says nothing: popped, it is handed.
The second clause was NOT in this definition as first landed, and
W4 was false without it (the head). -/
def AheadLe (s : Sys n) (l : Nat) (w : Fin n) (R : Nat) : Prop :=
  (∀ q p, Placed s l q (w.val + 1) p → p + better s l q ≤ R) ∧
  (s.g "on" (w.val + 1) = l → (∀ q p, ¬ Placed s l q (w.val + 1) p) →
    (waiters s l).length ≤ R)

/-- CPU `k`'s next step links a thread into a level of lock `l`
better than `q`: the block's link (91, 93) or a walk's move of a
sleeper (234, 236; in the losing release's walk 453, 455) OTHER
THAN THREAD `τ`: the walker's `o` is the thread it moves, and a move
of the waiter itself is no arrival ahead of it.
concurrency/gatelock_fifo.lean's `arrives`, with the second walk and
that exception. -/
def arrives (l q τ : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ((((s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93) ∧ (s.cpu k).l "l" = l) ∨
    (((s.cpu k).pc = 234 ∨ (s.cpu k).pc = 236 ∨ (s.cpu k).pc = 453 ∨ (s.cpu k).pc = 455) ∧
      (s.cpu k).l "l2" = l ∧ (s.cpu k).l "o" ≠ τ)) ∧ (s.cpu k).l "p" < q

/-- THE BUDGET OF ARRIVALS AHEAD OF `w` ON `l`. Each link into a
level strictly better than `w`'s own at the time spends 1, and none
is made with the budget at 0. Links at `w`'s level and worse go
behind it and are free. (`tpri` is the level `w` is linked at; a
walker that moves `w` to a better level rewrites it.) -/
def lockPrio (l : Nat) (w : Fin n) : Pace n Nat where
  ok A s k _ := arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k → 0 < A
  next A s k _ A' :=
    (arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k → A' + 1 = A) ∧
    (¬ arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k → A' = A)

/-- A CPU that holds a lock chooses "release" at the test's two
choice points: the client's promise that a holder's section ends.
concurrency/gatelock_progress.lean's `GoodOp` at this listing's
pcs. -/
def GoodOp (s : Sys n) : Prop :=
  ∀ c : Fin n, ((s.cpu c).pc = 7 ∨ (s.cpu c).pc = 266) →
    (s.cpu c).l "top" ≠ 0 → (s.cpu c).l "op" = 1

/-- The holder of `l` is not blocked inside an acquire of another
lock. concurrency/gatelock_progress.lean's `NoNest`. -/
def NoNest (s : Sys n) (l : Nat) : Prop :=
  ∀ c : Fin n, s.g "owner" l = c.val + 1 →
    ¬ (8 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 258 ∧ ¬ pushing (s.cpu c))

/-! ## W4: the waiter is passed a counted number of times -/

/-- CPU `k`'s next step TAKES lock `l`, and `k` is not `w`: before
it the owner word does not name `k`'s thread, after it it does. A
taking, not a try. (A compare-and-swap reads no choice, so the step
is the same for every `v`: concurrency/gatelock2_passed.lean's
`owner_step_any_choice`, for every `v` the owner word of `l` after
`k`'s step with `v` is its owner word after `k`'s step with 0.) -/
def takesOf (l : Nat) (w : Fin n) (s : Sys n) (k : Fin n) : Prop :=
  k ≠ w ∧ s.g "owner" l ≠ k.val + 1 ∧ (step prog s k 0).g "owner" l = k.val + 1

/-- W4. WHILE IT WAITS ON THE QUEUE HAVING LOST, OTHERS TAKE THE
LOCK AT MOST `R + A + 2` TIMES: `R` the threads ahead of it as the
queue stands, `A` the budget of arrivals ahead LEFT at the state.
Needs `GoodOp` of nobody: it counts takings, and bounds no time.
NOT SAID: a bound in steps (W5); anything before the link. -/
def WaiterPassed (n : Nat) : Prop :=
  n ≤ WS_MAX_CPUS → ∀ (l : Nat) (w : Fin n) (A0 A R : Nat) (s : Sys n),
    PReach prog (lockPrio l w) A0 (init n) A s → AheadLe s l w R →
    ∀ (σ : Trace n) (c : Nat), Paced prog (lockPrio l w) A s σ →
      Awaited prog (fun s => WaitsLost s l w) (takesOf l w) s σ c →
      c ≤ R + A + 2

/-! ## W5: the waiter's bound, from the queue -/

/-- Awaited for the waiter: whom the taking of `l` awaits (`Aw`, a
parameter: this family's `AAw S D l`), and the taker for its one
step past its compare-and-swap. -/
def WAw (Aw : Sys n → Fin n → Prop) (l : Nat) (s : Sys n) (m : Fin n) : Prop :=
  Aw s m ∨ ((s.cpu m).pc = 255 ∧ (s.cpu m).l "l" = l)

/-- PROVISIONAL in its `+ 2` (the head). `B` is the bound on one
taking of a wanted lock (this family's `ACQ_MAX n S D`); the hand's
own bound is in it. -/
def WAITER_MAX (B R A : Nat) : Nat := (R + A + 2) * (B + 1)

/-- W5. THE WAITER'S BOUND, FROM THE QUEUE: while `w` waits on `l`
having lost, `GoodOp` and `NoNest` holding, those awaited take at
most `WAITER_MAX (ACQ S D) R A` steps between them, on every
schedule on which at most `A` more threads are linked ahead of it.
`Aw` and `ACQ` are parameters (the head).
NOT SAID: see the head. -/
def WaiterBounded (n : Nat) (Aw : Nat → Nat → Nat → Sys n → Fin n → Prop)
    (ACQ : Nat → Nat → Nat) : Prop :=
  n ≤ WS_MAX_CPUS → ∀ (S D : Nat), 0 < S → 0 < D →
    ∀ (l : Nat) (w : Fin n) (A0 A R : Nat) (s : Sys n),
    PReach prog (lockPrio l w) A0 (init n) A s → AheadLe s l w R →
    ∀ (σ : Trace n) (c : Nat), Paced prog (lockPrio l w) A s σ →
      Awaited prog (fun s => WaitsLost s l w ∧ GoodOp s ∧ NoNest s l)
        (WAw (Aw S D l) l) s σ c →
      c ≤ WAITER_MAX (ACQ S D) R A

/-! ## W5': the clock started at the loss -/

/-- Thread `w` has lost at `l` and is on its way to the queue: `lo`
is set and it stands between the step that set it (33, 252) and its
link's last store (94). On this way it may still win the gate (22,
48); then it is `Handed`. -/
def LostWalking (s : Sys n) (l : Nat) (w : Fin n) : Prop :=
  (s.cpu w).l "l" = l ∧ (s.cpu w).l "lo" ≠ 0 ∧
    ((21 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 94) ∨ (s.cpu w).pc = 253)

/-- The wait from the loss. -/
def WaitsFromLoss (s : Sys n) (l : Nat) (w : Fin n) : Prop :=
  LostWalking s l w ∨ WaitsLost s l w

/-- Before `w` is linked every thread on `l`'s queue may be ahead of
it; once linked, `AheadLe`. -/
def AheadLe' (s : Sys n) (l : Nat) (w : Fin n) (R : Nat) : Prop :=
  (LostWalking s l w → (waiters s l).length ≤ R) ∧ AheadLe s l w R

/-- CPU `k`'s next step links a thread into `l`'s queue, at any
level. -/
def arrivesAny (l : Nat) (w : Fin n) (s : Sys n) (k : Fin n) : Prop :=
  arrives l NPRIO (w.val + 1) s k

/-- The budget from the loss: until `w` is linked, every link into
`l`'s queue by another spends 1; after, `lockPrio`'s. -/
def lossPrio (l : Nat) (w : Fin n) : Pace n Nat where
  ok A s k _ :=
    (LostWalking s l w → k ≠ w → arrivesAny l w s k → 0 < A) ∧
    (¬ LostWalking s l w → arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k → 0 < A)
  next A s k _ A' :=
    let ch := (LostWalking s l w ∧ k ≠ w ∧ arrivesAny l w s k) ∨
      (¬ LostWalking s l w ∧ arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k)
    (ch → A' + 1 = A) ∧ (¬ ch → A' = A)

/-- Awaited from the loss: on its way to the queue, whom its chain
ranking awaits (`LAw w`, a parameter: this family's ranking of a
thread at a chain, which names the thread itself unless it waits
unserved for a chain lock, and then that chain's holder); then
W5's. AS FIRST WRITTEN the thread itself was awaited throughout,
also while it spins unserved, which nothing bounds (the head). -/
def WAw' (LAw : Fin n → Sys n → Fin n → Prop) (Aw : Sys n → Fin n → Prop)
    (l : Nat) (w : Fin n) (s : Sys n) (m : Fin n) : Prop :=
  (LostWalking s l w ∧ ¬ Handed s l w ∧ LAw w s m) ∨
  ((¬ LostWalking s l w ∨ Handed s l w) ∧ WAw Aw l s m)

/-- The thread's own steps from its loss to its link, the chain
lock's wait and section apart: 253, 21 to 33 and the jumps between,
generously. -/
def LOSS_OWN : Nat := 24

/-- W5'. THE BOUND FOR A THREAD THAT HAS LOST ONCE, FROM THE LOSS:
from the step that sets `lo` to its taking of the lock, those
awaited take at most `LOSS_OWN + SLOW + WAITER_MAX (ACQ S D) R A`
steps. `SLOW` is the bound of a thread's wait for its lock's chain
and its section under it (a parameter: this family's `LEND_WAIT n 1
+ LEND_SECTION_MAX n 1`, by `wait_bounded` and `tenure_bounded`);
the rest is W5 composed. `R` at the loss is every thread on the
queue; `A` counts every link by others until `w` is linked.
NOT SAID: anything from the acquire's entry to the loss. -/
def LostBounded (n : Nat) (LAw : Fin n → Sys n → Fin n → Prop)
    (Aw : Nat → Nat → Nat → Sys n → Fin n → Prop) (SLOW : Nat)
    (ACQ : Nat → Nat → Nat) : Prop :=
  n ≤ WS_MAX_CPUS → ∀ (S D : Nat), 0 < S → 0 < D →
    ∀ (l : Nat) (w : Fin n) (A0 A R : Nat) (s : Sys n),
    PReach prog (lossPrio l w) A0 (init n) A s → AheadLe' s l w R →
    ∀ (σ : Trace n) (c : Nat), Paced prog (lossPrio l w) A s σ →
      Awaited prog (fun s => WaitsFromLoss s l w ∧ GoodOp s ∧ NoNest s l)
        (WAw' LAw (Aw S D l) l w) s σ c →
      c ≤ LOSS_OWN + SLOW + WAITER_MAX (ACQ S D) R A

/-! ## The loans taken back -/

/-- The walk's waive: the add to `back` of the thread `i` that the
lock's record named, which is not the thread the walk lends to. -/
def waiveI : Instr :=
  .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1)

/-- Decided over the listing: the waive stands at two pcs, one in
each copy of the walk. -/
theorem waive_pcs :
    (List.range 598).filter (fun p => prog[p]? == some waiveI) = [153, 372] := by
  decide +kernel

/-- Decided over the listing: the calls of `lend_changed`. After
the block's return of the loan (67, one add); in the enroller's
walk after a loan made (144: one add, two when a better level
replaces the loan, none when the loan is as good already), after
the waive (155, one) and after the loan made again (173, as 144);
after the release's return (305, one); in the losing release's walk
the same three (363, 374, 392); and after the wake's loan to the
thread popped (537, as 144). -/
theorem call_pcs :
    (List.range 598).filter (fun p => prog[p]? == some (Instr.prim "lend_changed")) =
      [67, 144, 155, 173, 305, 363, 374, 392, 537] := by
  decide +kernel

/-- Another thread takes a loan back from thread `τ`: CPU `k`'s
next step is a waive of `τ`'s loan. -/
def takesBack (τ : Nat) (s : Sys n) (k : Fin n) : Prop :=
  prog[(s.cpu k).pc]? = some waiveI ∧ (s.cpu k).l "i" = τ

/-- CPU `k`'s next step adds to a `lent` count of thread `τ`. -/
def lendsTo (τ : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ∃ p, p < NPRIO ∧
    (step prog s k 0).g "lent" (τ * NPRIO + p) = s.g "lent" (τ * NPRIO + p) + 1

/-- C1. AT MOST ONE LOAN IS TAKEN BACK FROM A THREAD BY OTHERS
WHILE IT TAKES NO STEP, on every schedule, locks dying and records
recycled among the others' steps.
NOT SAID: the thread's own returns; adds to `lent` (C3); calls. -/
def BacksOnce (n : Nat) : Prop :=
  n ≤ WS_MAX_CPUS → ∀ s : Sys n, Reach prog (init n) s →
    ∀ (w : Fin n) (σ : Trace n) (c : Nat), (∀ e ∈ σ, e.1 ≠ w) →
      Awaited prog (fun _ => True) (takesBack (w.val + 1)) s σ c → c ≤ 1

/-- CPU `c` is inside `adaptive_acquire(l)` and has not taken it. -/
def wants (c : Cpu) (l : Nat) : Prop := c.l "l" = l ∧ 15 ≤ c.pc ∧ c.pc ≤ 254

/-- C2. AND AT MOST ONE IN ONE ACQUIRE, whatever steps the thread
takes in it. -/
def BacksAcquire (n : Nat) : Prop :=
  n ≤ WS_MAX_CPUS → ∀ s : Sys n, Reach prog (init n) s →
    ∀ (w : Fin n) (l : Nat) (σ : Trace n) (c : Nat),
      Awaited prog (fun s => wants (s.cpu w) l) (takesBack (w.val + 1)) s σ c →
      c ≤ 1

/-- C3. ADDS TO A THREAD'S `lent` COUNTS WHILE IT TAKES NO STEP ARE
AT MOST `NCLASS * NPRIO`. PROVED (gatelock2_lends.lean,
`lends_bounded`) as a room of `NPRIO` at each lock: one lock's loan
to a thread is made once and then only bettered, and where another
has taken it back the thread is lent nothing more there.
THE BOUND IS BY THE MODEL'S THREE LOCKS, NCLASS STANDING FOR NLOCKS,
AND THAT A THREAD IS LENT TO THROUGH AT MOST NCLASS LOCKS IN A
KERNEL WITH MORE LOCKS THAN CLASSES IS NOT PROVED (it would need the
lock order to bound the gates held). OF ADDS, NOT OF CALLS (the
head). -/
def LendsBounded (n : Nat) : Prop :=
  n ≤ WS_MAX_CPUS → ∀ s : Sys n, Reach prog (init n) s →
    ∀ (w : Fin n) (σ : Trace n) (c : Nat), (∀ e ∈ σ, e.1 ≠ w) →
      Awaited prog (fun _ => True) (lendsTo (w.val + 1)) s σ c →
      c ≤ NCLASS * NPRIO

end Concurrency.GateLock2
