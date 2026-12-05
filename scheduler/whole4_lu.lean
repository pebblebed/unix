-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lq
import scheduler.whole4_w

/-!
# scheduler/whole4_lu.lean

NO THREAD IN TWO PLACES, BEYOND THE QUEUES (Linear PEB-1171): what
is said of a thread a CPU is running, a thread in a waker's or a
drain's hand and a thread the wake lists hold, with lenders beside
the loop. STATEMENTS ONLY, as scheduler/whole4_lq.lean's are; the
theorem is scheduler/whole4_lm.lean's `one_place_all`. Each is a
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

`current[k]` is not the thread a CPU holds from the switch (217) to
its store of `current` (227, 230, 275): there the word still names
the thread switched from, which `prev[k]` names too, and the thread
switched to is in `next[k]`. So `cpuHolds` reads `current[k]` only
outside 217..227, 229, 230 and 273..275, and reads `prev[k]` and
`next[k]` inside. Between the block's two stores (273, 274)
`current[k]` is NONE. From 231 to 236 the CPU holds two threads:
the one it now runs (`current[k]`) and the one it is about to
enqueue (`prev[k]`), which from 232 is also in an enqueue's hand
(`enqHand`, its `et`): the one place where two of this file's and
whole4_lq's hands are the same hand, and P3 says so.

The wake words' witness holds a thread until its enqueue's RUNNABLE
store (132), by when a drain has linked it into a run queue's list
(126 on). `onWake` leaves the drain's own thread out from 94, so
"on the wake lists" and "on a run queue's list" do not overlap.

A waker's hand and an enqueue's hand overlap on ONE CPU, at 35..39
and 95..99 (the thread is chosen for the enqueue, the enqueue not
entered): P2 says the two are that CPU's.

## What this does not say

These statements, and scheduler/whole4_lq.lean's S6, are AT MOST
ONE PLACE: no thread is in two. They do not say AT LEAST ONE: that
a WAKING thread is in some wake's hand, on a wake list or in an
enqueue, or that a RUNNING worker is held by some CPU. Of the
places named, only S5 says "at least" (a RUNNABLE thread is on a
list, popped or being moved). A thread whose state word says it is
somewhere and that is nowhere is not excluded by this file.

Nor do they say that a running worker's state word is RUNNING, or
that a held thread is in one of `current`, `prev`, `next` only.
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
      (c.pc ≤ 216 ∨ c.pc = 228 ∨ (231 ≤ c.pc ∧ c.pc ≤ 272) ∨ 276 ≤ c.pc)) ∨
  (g "prev" c.id = τ ∧
      ((217 ≤ c.pc ∧ c.pc ≤ 227) ∨ (229 ≤ c.pc ∧ c.pc ≤ 236) ∨ c.pc = 273 ∨ c.pc = 274)) ∨
  (g "next" c.id = τ ∧
      ((217 ≤ c.pc ∧ c.pc ≤ 227) ∨ c.pc = 229 ∨ c.pc = 230 ∨ (273 ≤ c.pc ∧ c.pc ≤ 275))) ∨
  (c.l "next" = τ ∧ ((148 ≤ c.pc ∧ c.pc ≤ 152) ∨ (183 ≤ c.pc ∧ c.pc ≤ 216)))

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
the thread and that enqueue's entry (232 to 236). -/
def HeldApart (x : Joint n m) (Q : Nat → List Nat) (L : Lists n) : Prop :=
  ∀ k τ, cpuHolds x.p.g (x.p.cpu k) τ →
    (∀ i, τ ∉ Q i) ∧ ¬ onWake x L τ ∧
    (∀ k', cpuHolds x.p.g (x.p.cpu k') τ → k' = k) ∧
    (∀ k', ¬ popHand (x.p.cpu k') τ ∧ ¬ wakeHand (x.p.cpu k') τ) ∧
    (∀ k', enqHand (x.p.cpu k') τ →
      k' = k ∧ 232 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 236) ∧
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

end Scheduler.Whole4
