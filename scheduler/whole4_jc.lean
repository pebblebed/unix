-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lu

/-!
# scheduler/whole4_jc.lean

THE STATE WORD OF A THREAD IN A WAKE'S HAND, ON THE WAKE LISTS OR
IN AN ENQUEUE'S HAND, WITH LENDERS BESIDE THE LOOP: WHAT IS TO BE
PROVED (Linear PEB-1178). STATEMENTS ONLY, as
scheduler/whole4_lu.lean's are: two statements, a third they give,
and one lemma, that the third gives whole4_lu.lean's P5. NOTHING
ELSE IN THIS FILE IS A THEOREM. The system is
scheduler/whole4_la.lean's (`Joint n m`); the places are
whole4_lu.lean's and scheduler/whole4_lq.lean's (`wakeHand`,
`onWake`, `enqHand`, `cpuHolds`, `popHand`).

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

## The enqueue's three sites

`enqHand` is `et` at one of three ranges of pcs, the program's
three copies of the enqueue, each from the choice of `et` to that
copy's store of RUNNABLE, the store's own pc included:

    35 ..  72   an arrival's: the thread a wake has just made
                WAKING (the wake that does not push)
    95 .. 132   a drain's: a thread taken from the wake lists
   232 .. 269   a yield's: the thread the CPU was running

At 72, 132 and 269 the store has not yet run; past it the CPU is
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
                   P7, P9), but for "a pick's hand past its claim
                   is RUNNING", which is scheduler/whole4_jt.lean's
                   L5 of pc 181 on
    BLOCKED   ==>  no place (P6)

## What these do not say

That an idle thread is RUNNING (Linear PEB-1178's other clause):
the left sides above are of a thread in a place, and an idle
thread is in none of these.

Nothing of more than NCPU = 4 CPUs (Linear PEB-1177) or of x86-TSO
(PEB-1182).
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

/-- The CPU is in a yielded thread's enqueue (232 to 269), up to and
at its store of RUNNABLE. -/
def enqYield (c : Cpu) : Prop := 232 ≤ c.pc ∧ c.pc ≤ 269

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
      (∃ k, popHand (x.p.cpu k) τ ∧ 181 ≤ (x.p.cpu k).pc) ∨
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
