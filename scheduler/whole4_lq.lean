-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lt

/-!
# scheduler/whole4_lq.lean

DEFINITIONS OF WHAT IS TO BE PROVED (Linear PEB-1171), and nothing
else: what "the run queues are sound of the loop and a lender
together" means, in the joined system's own terms. NOTHING IN THIS
FILE IS PROVED OF ANY REACHABLE STATE; no theorem here or elsewhere
yet has one of these definitions as its conclusion.

STATEMENTS ONLY. Every definition here is a proposition about a
state of scheduler/whole4_la.lean's joined system, written with the
loop's pcs and locals and the lender's, and with nothing that a
proof may later introduce to reach it (no stand-in CPU, no abstract
program). They are written FIRST so that whatever relation a proof
uses is judged by whether it yields them. Nothing in this file is a
theorem about a reachable state; a file that proves one of them
says so there and scheduler/INVARIANTS.md cites that file.

## The places a thread can be, at the queues

    on a list          `Q i`, the witness of list `i = q * NPRIO + p`
    in an enqueue      a CPU of the loop inside one of its three
                       enqueues with the thread in `et`: from the
                       choice of the thread to its RUNNABLE store
                       (`enqHand`; sites 35..72, 95..132, 247..269,
                       each from the pc after `et` is set)
    popped             a CPU of the loop that has unlinked the head
                       in its pick and not yet released (`popHand`,
                       189..182, the thread in `next`)
    moved              a lender between its unlink and its link
                       (`lenderMoving`, RunQueue3.moving on its path)

A thread a CPU is RUNNING, one on a wake list, one in a waker's hand
before any enqueue: those places are the wake lists' half of the
work and are not named here. The statements below are of the
queues' side and say "on no list" only of the three hands they name
(S6); of a running thread and of one on a wake list they say
nothing, and the wake lists' half is to say it.

## The windows in which the membership words run behind

A thread's `qof` and `qlv` say which list it is on, except while a
party under the queue's lock is between two of its stores:

    `linkingAt`    linked, `qlv` not yet written: the enqueue's
                   66..71 (head) and 70..71 (tail) and their twins
                   at the other sites; the lender's 131, 135, 136
    `unlinkedAt`   `qof` names the queue and the thread is not on
                   the list the words name: the enqueue from its
                   exchange to its store of `qlv` (48..71, 108..131,
                   260..268); the pick from its unlink to its clear
                   of `qof` (189..177); the lender from its unlink
                   to its store of `qlv` (119..136 but 120)

These are scheduler/runqueue3_inv.lean's `linking` and `unlinked`
at the loop's pcs.

## The windows in which a list's back words run behind

The lists are doubly linked with a tail word, and the lender's
unlink goes by `qprev[t]` and every link at the tail by `qtail`. So
S1 says of them what runqueue3's `QOK` says (its `tail` and
`mirror`), outside the same windows at the loop's pcs:

    `tailStaleAt`  list `i`'s tail word is behind its chain: an
                   enqueue between its store of the head or of the
                   link and its store of the tail (66 and 70, and
                   their twins 126, 130, 278, 282; the list in
                   `ei`); the lender's 131, 135, 122, and 119 and
                   121 when it has removed the last thread
    `prevStaleAt`  `qprev[b]` is behind: the pick has stored the new
                   head `nx` and not yet cleared its `qprev` (189,
                   190); the lender's 119, 121, 124

Of an EMPTY list neither says anything of `qtail`, and nor does
`QOK`: the pick that empties a list leaves the tail word as it was,
and every reader of `qtail` has first read a head that is not NONE.

## Changed after it was first written (5 December 2026)

`enqHand` first ran "to the release": 35..73, 95..133, 247..270. It
now ends one pc sooner at each site, at the RUNNABLE store: 35..72,
95..132, 247..269. scheduler/runqueue3_inv.lean's own `enq`, which
this stands on, is runqueue3's 152..185 with the release (186)
outside it; the first form was one pc wider than its source, and
runqueue3's invariant has no clause at the release from which the
wider form could be read.

WHAT IS NO LONGER SAID. At the release instruction of an enqueue
(73, 133, 285), S6 does not say that no second enqueue, pick or
lender has the same thread in hand. S5's second clause says MORE
than before: at those pcs the thread is RUNNABLE (its excuse is one
pc shorter at each site).

WHY THE MACHINE EXCLUDES IT (READ, NOT PROVED): the releasing CPU
holds the queue's lock until that instruction; the thread is on
that queue's list and RUNNABLE; so no wake's compare-and-swap wins
it, and no pick or lender reaches it without the lock. The release
writes the lock word only: every store an enqueue makes to the
thread's words and to the list is at or before the last pc of
`enqHand`. No other definition of this file changed with this.

## The thread 0

THREAD_NONE is 0 and no thread. `popHand` says `τ ≠ 0` itself, as
runqueue3's `popped` does. The enqueue's hands do not: an enqueue's `et` is never 0, which of runqueue3's
test is `CpuOK.t5` and of the loop is the induction's to give, so S6
as written asks it (two CPUs each in an enqueue with `et` 0 would
break its sixth clause).
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-- Levels a queue has. -/
abbrev NPRIO : Nat := RunQueue3.NPRIO

/-- The list successor in the joined system's store. -/
def JNxt (x : Joint n m) (a b : Nat) : Prop := x.p.g "qnext" a = b

/-! ## Where a party is -/

/-- A CPU of the loop inside an enqueue of `τ`, at any of the three
sites, from the thread's choice to its RUNNABLE store (the release,
one pc on, is outside: the header says why). -/
def enqHand (c : Cpu) (τ : Nat) : Prop :=
  c.l "et" = τ ∧ ((35 ≤ c.pc ∧ c.pc ≤ 72) ∨ (95 ≤ c.pc ∧ c.pc ≤ 132) ∨ (247 ≤ c.pc ∧ c.pc ≤ 284))

/-- The same before its exchange of `qof`: the thread is chosen and
the queue's lock asked for or held, nothing of the thread written. -/
def enqBefore (c : Cpu) (τ : Nat) : Prop :=
  c.l "et" = τ ∧ ((35 ≤ c.pc ∧ c.pc ≤ 47) ∨ (95 ≤ c.pc ∧ c.pc ≤ 107) ∨ (247 ≤ c.pc ∧ c.pc ≤ 259))

/-- A CPU of the loop whose pick has unlinked `τ` and not released. -/
def popHand (c : Cpu) (τ : Nat) : Prop := c.l "next" = τ ∧ τ ≠ 0 ∧ 189 ≤ c.pc ∧ c.pc ≤ 197

/-- A lender between its unlink of `τ` and its link. -/
def lenderMoving (c : Cpu) (τ : Nat) : Prop := RunQueue3.moving c τ

/-- An enqueue of the loop has linked `τ` and not yet stored `qlv`. -/
def cpuLinking (c : Cpu) (τ : Nat) : Prop :=
  c.l "et" = τ ∧ ((66 ≤ c.pc ∧ c.pc ≤ 71) ∨ (126 ≤ c.pc ∧ c.pc ≤ 131) ∨ (278 ≤ c.pc ∧ c.pc ≤ 283))

/-- `qof[τ]` names the queue and `τ` is not on the list its words
name, by a CPU of the loop: its enqueue from the exchange to the
store of `qlv`, or its pick from the unlink to the clear. -/
def cpuUnlinked (c : Cpu) (τ : Nat) : Prop :=
  (c.l "et" = τ ∧ ((48 ≤ c.pc ∧ c.pc ≤ 71) ∨ (108 ≤ c.pc ∧ c.pc ≤ 131) ∨ (260 ≤ c.pc ∧ c.pc ≤ 283))) ∨
  (c.l "next" = τ ∧ 189 ≤ c.pc ∧ c.pc ≤ 192)

/-- An enqueue of the loop has written list `i`'s head or last link
and not yet its tail word. -/
def cpuTailStale (c : Cpu) (i : Nat) : Prop :=
  c.l "ei" = i ∧ (c.pc = 66 ∨ c.pc = 70 ∨ c.pc = 126 ∨ c.pc = 130 ∨ c.pc = 278 ∨ c.pc = 282)

/-- A pick of the loop has made `b` the head and not yet cleared its
`qprev`. -/
def cpuPrevStale (c : Cpu) (b : Nat) : Prop := c.l "nx" = b ∧ (c.pc = 189 ∨ c.pc = 190)

/-- List `i`'s tail word is behind its chain. -/
def tailStaleAt (x : Joint n m) (i : Nat) : Prop :=
  (∃ k, cpuTailStale (x.p.cpu k) i) ∨ ∃ j, RunQueue3.stale (x.ag j) i

/-- `qprev[b]` is behind the chain. -/
def prevStaleAt (x : Joint n m) (b : Nat) : Prop :=
  (∃ k, cpuPrevStale (x.p.cpu k) b) ∨ ∃ j, RunQueue3.prevStale (x.ag j) b

/-- Some party has linked `τ` and not written its level. -/
def linkingAt (x : Joint n m) (τ : Nat) : Prop :=
  (∃ k, cpuLinking (x.p.cpu k) τ) ∨ ∃ j, RunQueue3.linking (x.ag j) τ

/-- Some party holds `τ` off the list its words name. -/
def unlinkedAt (x : Joint n m) (τ : Nat) : Prop :=
  (∃ k, cpuUnlinked (x.p.cpu k) τ) ∨ ∃ j, RunQueue3.unlinked (x.ag j) τ

/-! ## The statements -/

/-- S1. THE LISTS ARE LISTS: every list is a chain from its head by
the link word, without a repeat, and no thread is on two; the tail
word of a list that is not empty names its last thread; and `qprev`
is the chain's mirror, NONE at the head and the thread before
elsewhere. The last two outside their windows. -/
def ListsOK (x : Joint n m) (Q : Nat → List Nat) : Prop :=
  (∀ i, Chain (JNxt x) (x.p.g "qhead" i) (Q i)) ∧
  (∀ i, (Q i).Nodup) ∧
  (∀ i i' τ, τ ∈ Q i → τ ∈ Q i' → i = i') ∧
  (∀ i a, (Q i).getLast? = some a → ¬ tailStaleAt x i → x.p.g "qtail" i = a) ∧
  (∀ i l1 b l2, Q i = l1 ++ b :: l2 → ¬ prevStaleAt x b →
     x.p.g "qprev" b = l1.getLast?.getD 0)

/-- S2. THE MEMBERSHIP WORDS: a thread on a list says which, and a
thread that names a queue is on the list it names, outside the
windows above. -/
def WordsOK (x : Joint n m) (Q : Nat → List Nat) : Prop :=
  (∀ q p τ, p < NPRIO → τ ∈ Q (q * NPRIO + p) → ¬ linkingAt x τ →
     x.p.g "qof" τ = q + 1 ∧ x.p.g "qlv" τ = p) ∧
  (∀ τ, x.p.g "qof" τ ≠ 0 → ¬ unlinkedAt x τ →
     x.p.g "qlv" τ < NPRIO ∧ τ ∈ Q ((x.p.g "qof" τ - 1) * NPRIO + x.p.g "qlv" τ))

/-- S3. A LENDER MOVES ONLY A THREAD THAT IS WHERE ITS WORDS SAY:
inside its section, past its second look and its level's test and
before its unlink's first store (pcs 113 to 118), its thread is on
the list of the lender's queue at the level `qlv` names. This is
what the unlink assumes. -/
def LenderFinds (x : Joint n m) (Q : Nat → List Nat) : Prop :=
  ∀ j, 113 ≤ (x.ag j).pc → (x.ag j).pc ≤ 118 →
    x.p.g "qlv" ((x.ag j).l "t") < NPRIO ∧
    (x.ag j).l "t" ∈ Q ((x.ag j).l "q" * NPRIO + x.p.g "qlv" ((x.ag j).l "t"))

/-- S4. AN ENQUEUE'S THREAD NAMES NO QUEUE BEFORE THE EXCHANGE, and
is on no list: what the trusted clear of a thread's count of loans
taken back rests on (scheduler/sched.c, sched_enqueue_home), and why
a lender that reads `qof` then reads 0 and has nothing to mend. -/
def EnqueueFresh (x : Joint n m) (Q : Nat → List Nat) : Prop :=
  ∀ k τ, enqBefore (x.p.cpu k) τ → x.p.g "qof" τ = 0 ∧ ∀ i, τ ∉ Q i

/-- S5. RUNNABLE IS ON A LIST, POPPED OR BEING MOVED; and a thread
on a list, no enqueue having it in hand, is RUNNABLE. (An enqueue
links before it stores the state: the pcs from the link to the
RUNNABLE store at each site are the excuse, and `enqHand` covers
them.) -/
def RunnableOK (x : Joint n m) (Q : Nat → List Nat) : Prop :=
  (∀ τ, x.p.g "state" τ = Threads.RUNNABLE →
     (∃ i, τ ∈ Q i) ∨ (∃ k, popHand (x.p.cpu k) τ) ∨ ∃ j, lenderMoving (x.ag j) τ) ∧
  (∀ i τ, τ ∈ Q i → (∀ k, ¬ enqHand (x.p.cpu k) τ) → x.p.g "state" τ = Threads.RUNNABLE)

/-- S6. ONE PLACE, at the queues: a thread in an enqueue's hands
before its link, a thread a pick has popped, and a thread a lender
is moving are each on no list; and no thread is in two of those
hands, or in one kind of hand twice. -/
def OnePlace (x : Joint n m) (Q : Nat → List Nat) : Prop :=
  (∀ k τ, enqBefore (x.p.cpu k) τ → ∀ i, τ ∉ Q i) ∧
  (∀ k τ, popHand (x.p.cpu k) τ → ∀ i, τ ∉ Q i) ∧
  (∀ j τ, lenderMoving (x.ag j) τ → ∀ i, τ ∉ Q i) ∧
  (∀ j j' τ, lenderMoving (x.ag j) τ → lenderMoving (x.ag j') τ → j = j') ∧
  (∀ j k τ, lenderMoving (x.ag j) τ → ¬ enqHand (x.p.cpu k) τ ∧ ¬ popHand (x.p.cpu k) τ) ∧
  (∀ k k' τ, enqHand (x.p.cpu k) τ → enqHand (x.p.cpu k') τ → k = k') ∧
  (∀ k k' τ, popHand (x.p.cpu k) τ → popHand (x.p.cpu k') τ → k = k') ∧
  (∀ k k' τ, enqHand (x.p.cpu k) τ → ¬ popHand (x.p.cpu k') τ)

/-- **The statement of PEB-1171's queue half**: some witness of the
lists makes all six hold. Not proved in this file; of every state
the joined system reaches at no more than NCPU CPUs it is
scheduler/whole4_lh.lean's `queues_sound`. -/
def QueuesSound (x : Joint n m) : Prop :=
  ∃ Q : Nat → List Nat,
    ListsOK x Q ∧ WordsOK x Q ∧ LenderFinds x Q ∧ EnqueueFresh x Q ∧ RunnableOK x Q ∧ OnePlace x Q

end Scheduler.Whole4
