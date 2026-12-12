-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lu

/-!
# scheduler/whole4_jc.lean

THE STATE WORD OF A THREAD IN A WAKE'S HAND, ON THE WAKE LISTS OR
IN AN ENQUEUE'S HAND, WITH LENDERS BESIDE THE LOOP: WHAT IS TO BE
PROVED (Linear PEB-1178). STATEMENTS ONLY, as
scheduler/whole4_lu.lean's are: two statements, a third they give,
one of an idle thread and what it gives with P7, one of a pick's
hand past its claim; and two lemmas,
that the enqueue's two sites are all of its hand's pcs and that
the third gives whole4_lu.lean's P5. NOTHING ELSE IN THIS FILE IS
A THEOREM; the theorems are scheduler/whole4_je.lean's. The system
is scheduler/whole4_la.lean's (`Joint n m`); the places are
whole4_lu.lean's and scheduler/whole4_lq.lean's (`wakeHand`,
`onWake`, `enqHand`, `cpuHolds`, `inSlot`, `popHand`).

whole4_lu.lean's P5 says where a WAKING thread is and where a
RUNNING one is, and for a RUNNING thread it names two places the
machine never uses, kept because the converse was not proved. P7
there is one converse (a held thread is RUNNING). These are the
others.

## The statements

* `WakeWaking` (P8): a thread in a wake's hand or on the wake
  lists is WAKING.
* `EnqState` (P9): a thread in an enqueue's hand is WAKING if the
  enqueue is a woken thread's, RUNNING if it is a yielded
  thread's.
* `SomewhereTight`: P5 without the two places, and with the
  enqueue's hand split by whose enqueue it is.
* `IdleRunning` (P10): a booted CPU's idle thread is RUNNING.
* `PopRunning` (P11): a thread in a pick's hand past its claim is
  RUNNING.
* `SlotRunning`: P7 and P10 together. Every thread in a booted
  CPU's slot is RUNNING, the idle thread too.

## The enqueue's three sites

`enqHand` is `et` at one of three ranges of pcs, the program's
three copies of the enqueue, each from the choice of `et` to that
copy's store of RUNNABLE, the store's own pc included:

    35 ..  72   an arrival's: the thread a wake has just made
                WAKING (the wake that does not push)
    95 .. 132   a drain's: a thread taken from the wake lists
   247 .. 284   a yield's: the thread the CPU was running

At 72, 132 and 284 the store has not yet run; past it the CPU is
at no pc of `enqHand`. So no pc of `enqHand` has the thread
RUNNABLE and still in the hand, and `enqWoken` (the first two) and
`enqYield` (the third) between them are all of `enqHand`'s pcs
(`enq_sites`, proved here).

## With P5, P6, P7 and S5

    RUNNABLE  <=>  on a list, popped or moved (S5, with its excuse)
    WAKING    <=>  a wake's hand, the wake lists, or a woken
                   thread's enqueue (P5 tightened; P8, P9)
    RUNNING   <=>  held by a CPU, in a pick's hand past its claim,
                   or a yielded thread's enqueue (P5 tightened;
                   P7, P11, P9)
    BLOCKED   ==>  no place (P6)
    idle           a booted CPU's is RUNNING (P10), its CPU
                   running it or a worker

## The idle thread's guard

P10 is of a CPU past its boot's store of its idle thread's state
word (pc 3): `4 ≤ pc`. Before that store the word reads BLOCKED,
as every word of the initial store does, and P10 says nothing. A
switch lands at the entry (232), so a CPU past 3 stays past it;
that is not proved here and P10 does not need it.

P10 says the word is RUNNING while the CPU runs a worker too. That
is the machine: the loop writes an idle thread's state word at
boot and never again. It is not a claim that the idle thread is
held, or in any place, then.

## What these do not say

Nothing of a CPU that has not booted. Nothing of more than NCPU =
4 CPUs (Linear PEB-1177) or of x86-TSO (PEB-1182).
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model Scheduler.Whole4W

variable {n m : Nat}

/-! ## Whose enqueue -/

/-- The CPU is in a woken thread's enqueue: an arrival's (35 to 72)
or a drain's (95 to 132), up to and at its store of RUNNABLE. -/
def enqWoken (c : Cpu) : Prop := (35 ≤ c.pc ∧ c.pc ≤ 72) ∨ (95 ≤ c.pc ∧ c.pc ≤ 132)

/-- The CPU is in a yielded thread's enqueue (247 to 284), up to and
at its store of RUNNABLE. -/
def enqYield (c : Cpu) : Prop := 247 ≤ c.pc ∧ c.pc ≤ 284

/-- An enqueue's hand is a woken thread's or a yielded thread's, and
nothing else. -/
theorem enq_sites (c : Cpu) (τ : Nat) :
    enqHand c τ ↔ c.l "et" = τ ∧ (enqWoken c ∨ enqYield c) := by
  unfold enqHand enqWoken enqYield
  constructor
  · rintro ⟨h, a | a | a⟩
    · exact ⟨h, Or.inl (Or.inl a)⟩
    · exact ⟨h, Or.inl (Or.inr a)⟩
    · exact ⟨h, Or.inr a⟩
  · rintro ⟨h, (a | a) | a⟩
    · exact ⟨h, Or.inl a⟩
    · exact ⟨h, Or.inr (Or.inl a)⟩
    · exact ⟨h, Or.inr (Or.inr a)⟩

/-! ## The statements -/

/-- P8. A THREAD IN A WAKE'S HAND OR ON THE WAKE LISTS IS WAKING:
from the wake's compare-and-swap that won (pc 26 with `old` 0)
through its push or its choice for an enqueue, on the wake lists,
and in a drain's hand. -/
def WakeWaking (x : Joint n m) (L : Lists n) : Prop :=
  ∀ τ, ((∃ k, wakeHand (x.p.cpu k) τ) ∨ onWake x L τ) →
    x.p.g "state" τ = Threads.WAKING

/-- P9. A THREAD IN AN ENQUEUE'S HAND IS WAKING IN A WOKEN THREAD'S
ENQUEUE AND RUNNING IN A YIELDED THREAD'S, up to that enqueue's
store of RUNNABLE. -/
def EnqState (x : Joint n m) : Prop :=
  ∀ k τ, enqHand (x.p.cpu k) τ →
    (enqWoken (x.p.cpu k) → x.p.g "state" τ = Threads.WAKING) ∧
    (enqYield (x.p.cpu k) → x.p.g "state" τ = Threads.RUNNING)

/-- P11. A THREAD IN A PICK'S HAND PAST ITS CLAIM IS RUNNING: at
both of `popHand`'s pcs past the pick's compare-and-swap (196 and
197) the popped thread's state word is RUNNING. At 196 this is
scheduler/whole4_jt.lean's L5. -/
def PopRunning (x : Joint n m) : Prop :=
  ∀ k τ, popHand (x.p.cpu k) τ → 196 ≤ (x.p.cpu k).pc →
    x.p.g "state" τ = Threads.RUNNING

/-- P5 WITH NO SLACK. A thread that is not an idle thread and is
WAKING is in some CPU's wake hand, on the wake lists or in some
CPU's enqueue of a woken thread; RUNNING, it is held by some CPU,
in some CPU's pick's hand with its claim made, or in some CPU's
enqueue of a yielded thread. -/
def SomewhereTight (x : Joint n m) (L : Lists n) : Prop :=
  ∀ τ, Scheduler.Loop.NCPU < τ →
    (x.p.g "state" τ = Threads.WAKING →
      (∃ k, wakeHand (x.p.cpu k) τ) ∨ onWake x L τ ∨
      ∃ k, enqHand (x.p.cpu k) τ ∧ enqWoken (x.p.cpu k)) ∧
    (x.p.g "state" τ = Threads.RUNNING →
      (∃ k, cpuHolds x.p.g (x.p.cpu k) τ) ∨
      (∃ k, popHand (x.p.cpu k) τ ∧ 196 ≤ (x.p.cpu k).pc) ∨
      ∃ k, enqHand (x.p.cpu k) τ ∧ enqYield (x.p.cpu k))

/-- whole4_lu.lean's P5 is the tight one with places added. -/
theorem SomewhereTight.somewhere {x : Joint n m} {L : Lists n} (h : SomewhereTight x L) :
    Somewhere x L := by
  intro τ hτ
  refine ⟨fun hw => ?_, fun hr => ?_⟩
  · rcases (h τ hτ).1 hw with a | a | ⟨k, a, _⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr ⟨k, a⟩)
  · rcases (h τ hτ).2 hr with a | a | ⟨k, a, _⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl ⟨k, a⟩))

/-- P10. A BOOTED CPU'S IDLE THREAD IS RUNNING: once a CPU is past
its boot's store of its idle thread's state word (pc 3), that word
reads RUNNING, whether the CPU is running the idle thread or a
worker. The guard is the pc past that store: before it the word
reads BLOCKED and nothing is said. That the word is RUNNING while
the CPU runs a worker is the machine, which never writes it again;
it is not a claim that the idle thread is held then. -/
def IdleRunning (x : Joint n m) : Prop :=
  ∀ k, 4 ≤ (x.p.cpu k).pc → x.p.g "state" ((x.p.cpu k).id + 1) = Threads.RUNNING

/-- P7 AND P10. EVERY THREAD IN A BOOTED CPU'S SLOT IS RUNNING: a
thread in one of the slots that name what a CPU runs or has claimed
to run (`inSlot`), not NONE, the CPU past its boot's store, has the
state word RUNNING; the CPU's own idle thread too. -/
def SlotRunning (x : Joint n m) : Prop :=
  ∀ k τ, inSlot x.p.g (x.p.cpu k) τ → τ ≠ 0 → 4 ≤ (x.p.cpu k).pc →
    x.p.g "state" τ = Threads.RUNNING

/-- **The statement**: scheduler/whole4_lu.lean's `PlacedAll` with
P8, P9 and the tight P5, of the same two witnesses. Not proved in
this file. -/
def StatedAll (x : Joint n m) : Prop :=
  ∃ (Q : Nat → List Nat) (L : Lists n),
    (ListsOK x Q ∧ WordsOK x Q ∧ LenderFinds x Q ∧ EnqueueFresh x Q ∧ RunnableOK x Q ∧
      OnePlace x Q) ∧
    JW x.p L ∧ WakeApart x Q L ∧ HandApart x Q L ∧ HeldApart x Q L ∧ IdleOwn x ∧
    Somewhere x L ∧ BlockedNowhere x Q L ∧
    WakeWaking x L ∧ EnqState x ∧ SomewhereTight x L

end Scheduler.Whole4
