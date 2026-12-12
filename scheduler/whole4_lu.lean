-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lq
import scheduler.whole4_w

/-!
# scheduler/whole4_lu.lean

NO THREAD IN TWO PLACES, BEYOND THE QUEUES, AND A WAKING OR RUNNING
THREAD IN ONE, A BLOCKED THREAD IN NONE (Linear PEB-1171): what is said of a thread a CPU is
running, a thread in a waker's or a drain's hand and a thread the
wake lists hold, with lenders beside the loop. STATEMENTS ONLY, as
scheduler/whole4_lq.lean's are; the theorems are
scheduler/whole4_lm.lean's `one_place_all` and `placed_all`. Each is a
predicate of a state of scheduler/whole4_la.lean's joined system,
written with the loop's pcs, locals and words and the wake words'
witness, and with nothing a proof introduces to reach it (no seat,
no related state). NOTHING IN THIS FILE IS A THEOREM.

scheduler/whole4_lq.lean's S6 says "one place" of the three hands
at the queues (an enqueue's, a pick's, a lender's) and of the
queues' lists. Its header leaves the rest to "the wake lists'
half". These are the rest.

## The places named here

    held by a CPU      `cpuHolds`: the thread the CPU is running or
                       has claimed to run, read from the word or
                       local that names it at the CPU's pc:
                         `current[k]`  up to the switch, and from
                                       the store of `current` on
                         `prev[k]`     from the switch to the
                                       block's store or the yield's
                                       enqueue's entry: the thread
                                       switched from
                         `next[k]`     from the switch to the store
                                       of `current`: the thread
                                       switched to
                         local `next`  from the pick's release to
                                       the switch: the thread picked
                       and neither NONE nor the CPU's own idle
                       thread, which is in no place.
    in a wake's hand   `wakeHand`: a CPU from its compare-and-swap
                       won to its enqueue's entry or its push's
                       exchange (thread in `t`), and a drain from
                       its link's test passed to its enqueue's
                       entry (in `wc`, then `et`)
    on the wake lists  `onWake`: on the wake words' witness
                       (scheduler/whole4_w.lean: a CPU's list, a
                       remainder, a drainer's chain) and not the
                       thread a drain is at (`drainAt`)

## The windows

`current[k]` is not the thread a CPU holds from the switch (232) to
its store of `current` (242, 245, 290): there the word still names
the thread switched from, which `prev[k]` names too, and the thread
switched to is in `next[k]`. So `cpuHolds` reads `current[k]` only
outside 232..242, 244, 245 and 288..290, and reads `prev[k]` and
`next[k]` inside. Between the block's two stores (288, 289)
`current[k]` is NONE. From 246 to 251 the CPU holds two threads:
the one it now runs (`current[k]`) and the one it is about to
enqueue (`prev[k]`), which from 247 is also in an enqueue's hand
(`enqHand`, its `et`): the one place where two of this file's and
whole4_lq's hands are the same hand, and P3 says so.

The wake words' witness holds a thread until its enqueue's RUNNABLE
store (132), by when a drain has linked it into a run queue's list
(126 on). `onWake` leaves the drain's own thread out from 94, so
"on the wake lists" and "on a run queue's list" do not overlap.

A waker's hand and an enqueue's hand overlap on ONE CPU, at 35..39
and 95..99 (the thread is chosen for the enqueue, the enqueue not
entered): P2 says the two are that CPU's.

## At least one place

P1 to P4 and scheduler/whole4_lq.lean's S6 are AT MOST ONE PLACE:
no thread is in two. P5 (`Somewhere`) is AT LEAST ONE, of a thread
that is not an idle thread and whose state word is WAKING or
RUNNING:

    WAKING    in some CPU's wake hand, or on the wake lists, or in
              some CPU's enqueue's hand
    RUNNING   held by some CPU, or in some CPU's pick's hand with
              its claim made (196, 197), or in some CPU's enqueue's
              hand (a yield's), or one of the two below

scheduler/whole4_lq.lean's S5 says it of a RUNNABLE thread (on a
list, in a pick's hand or a lender's). So with P5 every thread
that is not idle and not BLOCKED is in at least one place, and by
P1 to P3 and S6 in no two, but for the overlaps those name: one
CPU's wake hand and its enqueue's hand at 35..39 and 95..99; one
CPU's held thread and its enqueue's hand at 247..251; and an
enqueue's hand with the list it has linked the thread into, from
the link to the RUNNABLE store.

P5's RUNNING has two places the machine does not use: a wake's hand
past the base's store (32..39, 76..78, 94..99) and the wake lists.
A thread there is WAKING in the machine. The proof cannot say so:
the invariant it reads (runqueue3's, of a related state) says of a
thread about to be enqueued only that it is WAKING or RUNNING, a
woken thread and a yielded one alike. "A thread in a wake's hand or
on the wake lists is WAKING" is a statement of its own:
scheduler/whole4_jc.lean's P8, proved by its own induction in
scheduler/whole4_je.lean (`wake_waking`; Linear PEB-1178). With it
the two places go: whole4_jc.lean's `SomewhereTight`, which gives
P5 as it stands here.

## What this does not say

Nothing of a thread that is somewhere and is never served: that a
thread on a wake list is drained, one on a run queue's list picked,
is liveness (Linear PEB-1183, PEB-1179), not this file's.

Nothing of idle threads (ids 1 to NCPU) but P4: P5 leaves them out,
and an idle thread is in no place when its CPU runs it.

Nothing of more than NCPU = 4 CPUs (Linear PEB-1177).

Of the state word and the place, what is and is not said:

    RUNNABLE  <=>  on a list, popped or moved (S5, both ways, with
                   its excuse)
    WAKING    ==>  hand, wake lists or enqueue (P5)
    RUNNING   ==>  five places, two of them slack (P5)
    BLOCKED   ==>  no place (P6)
    held      ==>  RUNNING (P7)
    SAID IN scheduler/whole4_jc.lean, proved in whole4_je.lean
    (Linear PEB-1178): a thread in a wake's hand or on the wake
    lists is WAKING (P8); a thread in an enqueue's hand is WAKING
    or RUNNING by whose enqueue it is (P9); so the two slack
    places go (`SomewhereTight`); and a booted CPU's idle thread
    is RUNNING (P10).

Nor that a held thread is in one of `current`, `prev`, `next`
only.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model Scheduler.Whole4W

variable {n m : Nat}

/-! ## Where a thread is, beyond the queues -/

/-- A drain is at `τ`: from its link's test passed to its enqueue's
RUNNABLE store. -/
def drainAt (c : Cpu) (τ : Nat) : Prop := 94 ≤ c.pc ∧ c.pc ≤ 132 ∧ c.l "wc" = τ

/-- The wake lists hold `τ`. -/
def onWake (x : Joint n m) (L : Lists n) (τ : Nat) : Prop :=
  L.mem τ ∧ ∀ k, ¬ drainAt (x.p.cpu k) τ

/-- A CPU has `τ` in a wake's hand. -/
def wakeHand (c : Cpu) (τ : Nat) : Prop :=
  (26 ≤ c.pc ∧ c.pc ≤ 39 ∧ c.l "t" = τ ∧ (c.pc = 26 → c.l "old" = 0)) ∨
  (76 ≤ c.pc ∧ c.pc ≤ 78 ∧ c.l "t" = τ) ∨
  (c.pc = 94 ∧ c.l "wc" = τ) ∨ (95 ≤ c.pc ∧ c.pc ≤ 99 ∧ c.l "et" = τ)

/-- `τ` is in one of the four words or locals that name, at the
CPU's pc, a thread the CPU runs or has claimed to run. -/
def inSlot (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  (g "current" c.id = τ ∧
      (c.pc ≤ 231 ∨ c.pc = 243 ∨ (246 ≤ c.pc ∧ c.pc ≤ 287) ∨ 291 ≤ c.pc)) ∨
  (g "prev" c.id = τ ∧
      ((232 ≤ c.pc ∧ c.pc ≤ 242) ∨ (244 ≤ c.pc ∧ c.pc ≤ 251) ∨ c.pc = 288 ∨ c.pc = 289)) ∨
  (g "next" c.id = τ ∧
      ((232 ≤ c.pc ∧ c.pc ≤ 242) ∨ c.pc = 244 ∨ c.pc = 245 ∨ (288 ≤ c.pc ∧ c.pc ≤ 290))) ∨
  (c.l "next" = τ ∧ ((163 ≤ c.pc ∧ c.pc ≤ 167) ∨ (198 ≤ c.pc ∧ c.pc ≤ 231)))

/-- A CPU holds `τ` as a thread it runs or has claimed to run: in
one of its slots, and neither NONE nor its own idle thread. -/
def cpuHolds (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  τ ≠ 0 ∧ τ ≠ c.id + 1 ∧ inSlot g c τ

/-! ## The statements -/

/-- P1. A THREAD THE WAKE LISTS HOLD IS NOWHERE ELSE: on no run
queue's list, in no enqueue's, pick's or wake's hand, held by no
CPU, moved by no lender. -/
def WakeApart (x : Joint n m) (Q : Nat → List Nat) (L : Lists n) : Prop :=
  ∀ τ, onWake x L τ →
    (∀ i, τ ∉ Q i) ∧
    (∀ k, ¬ enqHand (x.p.cpu k) τ ∧ ¬ popHand (x.p.cpu k) τ ∧ ¬ wakeHand (x.p.cpu k) τ ∧
      ¬ cpuHolds x.p.g (x.p.cpu k) τ) ∧
    ∀ j, ¬ lenderMoving (x.ag j) τ

/-- P2. A THREAD IN A WAKE'S HAND IS IN THAT HAND ALONE: on no run
queue's list and not held by the wake lists; in no other CPU's
wake hand; in no pick's hand, held by no CPU, moved by no lender;
and in an enqueue's hand only of the same CPU (the thread chosen
for the enqueue it has not entered). -/
def HandApart (x : Joint n m) (Q : Nat → List Nat) (L : Lists n) : Prop :=
  ∀ k τ, wakeHand (x.p.cpu k) τ →
    (∀ i, τ ∉ Q i) ∧ ¬ onWake x L τ ∧
    (∀ k', wakeHand (x.p.cpu k') τ → k' = k) ∧
    (∀ k', ¬ popHand (x.p.cpu k') τ ∧ ¬ cpuHolds x.p.g (x.p.cpu k') τ) ∧
    (∀ k', enqHand (x.p.cpu k') τ → k' = k) ∧
    ∀ j, ¬ lenderMoving (x.ag j) τ

/-- P3. A THREAD A CPU HOLDS IS HELD BY THAT CPU ALONE: on no run
queue's list and not held by the wake lists; held by no other CPU;
in no pick's or wake's hand, moved by no lender; and in an
enqueue's hand only of the same CPU, between its yield's choice of
the thread and that enqueue's entry (247 to 251). -/
def HeldApart (x : Joint n m) (Q : Nat → List Nat) (L : Lists n) : Prop :=
  ∀ k τ, cpuHolds x.p.g (x.p.cpu k) τ →
    (∀ i, τ ∉ Q i) ∧ ¬ onWake x L τ ∧
    (∀ k', cpuHolds x.p.g (x.p.cpu k') τ → k' = k) ∧
    (∀ k', ¬ popHand (x.p.cpu k') τ ∧ ¬ wakeHand (x.p.cpu k') τ) ∧
    (∀ k', enqHand (x.p.cpu k') τ →
      k' = k ∧ 247 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 251) ∧
    ∀ j, ¬ lenderMoving (x.ag j) τ

/-- P4. AN IDLE THREAD IN A CPU'S SLOT IS THAT CPU'S OWN: no CPU
runs, has switched from, is switching to or has picked another
CPU's idle thread. (Idle threads' ids are 1 to NCPU, CPU `c`'s is
`c + 1`.) With P3 this is "no two CPUs on one thread" for every
thread, idle ones too. -/
def IdleOwn (x : Joint n m) : Prop :=
  ∀ k τ, inSlot x.p.g (x.p.cpu k) τ → 1 ≤ τ → τ ≤ Scheduler.Loop.NCPU →
    τ = (x.p.cpu k).id + 1

/-- **The statement**: with the lists' witness and the wake words'
witness, scheduler/whole4_lq.lean's six and these four. A lender's
moving thread is in each of the first three as its last clause.
Not proved in this file; of every state the joined system reaches
at no more than NCPU CPUs it is scheduler/whole4_lm.lean's
`one_place_all`. -/
def OnePlaceAll (x : Joint n m) : Prop :=
  ∃ (Q : Nat → List Nat) (L : Lists n),
    (ListsOK x Q ∧ WordsOK x Q ∧ LenderFinds x Q ∧ EnqueueFresh x Q ∧ RunnableOK x Q ∧
      OnePlace x Q) ∧
    JW x.p L ∧ WakeApart x Q L ∧ HandApart x Q L ∧ HeldApart x Q L ∧ IdleOwn x

/-- P5. A WAKING OR RUNNING THREAD THAT IS NOT AN IDLE THREAD IS
SOMEWHERE. WAKING: in some CPU's wake hand, on the wake lists or in
some CPU's enqueue's hand. RUNNING: held by some CPU, in some CPU's
pick's hand with its claim made, or in some CPU's enqueue's hand,
or one of two more.

FOR A RUNNING THREAD THE LAST TWO DISJUNCTS (a wake's hand past the
base's store; the wake lists) ARE PLACES THE MACHINE NEVER USES FOR
IT. They stand here as the statement was first proved, before "a
thread in a wake's hand or on the wake lists is WAKING" was
(Linear PEB-1178). scheduler/whole4_jc.lean's `SomewhereTight` is
this statement without them, proved in scheduler/whole4_je.lean,
and gives this one. -/
def Somewhere (x : Joint n m) (L : Lists n) : Prop :=
  ∀ τ, Scheduler.Loop.NCPU < τ →
    (x.p.g "state" τ = Threads.WAKING →
      (∃ k, wakeHand (x.p.cpu k) τ) ∨ onWake x L τ ∨ ∃ k, enqHand (x.p.cpu k) τ) ∧
    (x.p.g "state" τ = Threads.RUNNING →
      (∃ k, cpuHolds x.p.g (x.p.cpu k) τ) ∨
      (∃ k, popHand (x.p.cpu k) τ ∧ 196 ≤ (x.p.cpu k).pc) ∨
      (∃ k, enqHand (x.p.cpu k) τ) ∨
      (∃ k, wakeHand (x.p.cpu k) τ ∧ 32 ≤ (x.p.cpu k).pc) ∨ onWake x L τ)

/-- P6. A BLOCKED THREAD THAT IS NOT AN IDLE THREAD IS IN NO PLACE:
on no run queue's list, not held by the wake lists, in no wake's,
enqueue's or pick's hand, held by no CPU, moved by no lender. This
is what a wake's compare-and-swap that wins finds. (A thread never
created reads BLOCKED too, and is in no place.) -/
def BlockedNowhere (x : Joint n m) (Q : Nat → List Nat) (L : Lists n) : Prop :=
  ∀ τ, Scheduler.Loop.NCPU < τ → x.p.g "state" τ = Threads.BLOCKED →
    (∀ i, τ ∉ Q i) ∧ ¬ onWake x L τ ∧
    (∀ k, ¬ wakeHand (x.p.cpu k) τ ∧ ¬ enqHand (x.p.cpu k) τ ∧ ¬ popHand (x.p.cpu k) τ ∧
      ¬ cpuHolds x.p.g (x.p.cpu k) τ) ∧
    ∀ j, ¬ lenderMoving (x.ag j) τ

/-- P7. A THREAD A CPU HOLDS IS RUNNING: a thread in one of the
slots that name what a CPU runs or has claimed to run (`cpuHolds`:
not NONE, not the CPU's own idle thread) has the state word
RUNNING. The converse of P5's first disjunct for a RUNNING thread;
half of Linear PEB-1178. Not proved in this file; of every state
the joined system reaches at no more than NCPU CPUs it is
scheduler/whole4_lm.lean's `held_running`. -/
def HeldRunning (x : Joint n m) : Prop :=
  ∀ k τ, cpuHolds x.p.g (x.p.cpu k) τ → x.p.g "state" τ = Threads.RUNNING

/-- **The statement, with "at least"**: `OnePlaceAll`'s ten, P5 and
P6, of the same two witnesses. Not proved in this file; of every state
the joined system reaches at no more than NCPU CPUs it is
scheduler/whole4_lm.lean's `placed_all`. -/
def PlacedAll (x : Joint n m) : Prop :=
  ∃ (Q : Nat → List Nat) (L : Lists n),
    (ListsOK x Q ∧ WordsOK x Q ∧ LenderFinds x Q ∧ EnqueueFresh x Q ∧ RunnableOK x Q ∧
      OnePlace x Q) ∧
    JW x.p L ∧ WakeApart x Q L ∧ HandApart x Q L ∧ HeldApart x Q L ∧ IdleOwn x ∧
    Somewhere x L ∧ BlockedNowhere x Q L

end Scheduler.Whole4
