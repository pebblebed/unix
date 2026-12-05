-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lv
import scheduler.runqueue3_thm
import scheduler.whole4_ln

/-!
# scheduler/whole4_lr.lean

The relation R between the loop with lenders beside it and
scheduler/runqueue3.lean's own program (Linear PEB-1171), WRITTEN
DOWN, and its base case. R is a device of a proof that is not yet
made: NO STEP OF THE JOINED SYSTEM IS SHOWN TO KEEP IT HERE (the
loop's frame steps are scheduler/whole4_lf.lean's case, a lender's
step and next call scheduler/whole4_ll.lean's, the four stretches
scheduler/whole4_lc.lean's), and
none of scheduler/whole4_lq.lean's statements is concluded. What is
proved in this file is `R_init` (the initial state is related to a
state that has runqueue3's invariant) and `seat_ticket` (the lock
seen from the two sides, below). The definitions may change as the
induction is built; nothing outside this family cites them.

## What S is

`S` is A STATE HAVING `RunQueue3.Inv`. It is NOT claimed to be
reachable in runqueue3's own system from its initial state, and
after an entry of a stretch it is not: the proof replaces a seat's
locals there (scheduler/whole4_lx.lean, `inv_reseat`). That
suffices because everything used of `S` is stated of the
invariant: `RunQueue3.inv_step` takes `Inv s` and gives `Inv` of
the next state for any CPU and choice; scheduler/runqueue3_thm.lean
has each property in the form `Inv.queues_separate`,
`Inv.runnable_iff` and their fellows; and the lists' witness is the
invariant's own field. The theorem this family ends in is
therefore "for every reachable `x` there is `S` with
`RunQueue3.Inv S` and `R Wk x S`", and whatever is concluded of `x`
comes from those two alone. No lemma of this family takes
reachability of `S`. OWED ELSEWHERE (Linear PEB-1165): runqueue3's
lent layer (`LL`, scheduler/runqueue3_lent_step.lean) is not part
of `Inv` and is proved of runqueue3's reachable states only; if the
pass's bound wants it of `S` it owes a step form and a re-seating
lemma of its own.

## The idea

`RunQueue3.Inv` is kept by every step of runqueue3's program on any
number of CPUs (`inv_step`), and it says of the store what PEB-1171
needs: the lists, the membership words, one owner a thread. The
lenders ARE CPUs of that program. The loop's three enqueues and its
pick are that program's text (scheduler/whole4_ls.lean). So a state
`x` of the joined system is related to a state `S` of runqueue3's
program whose store is the loop's as runqueue3's program sees it
(scheduler/whole4_lv.lean, `viewG`: every word outside runqueue3's
vocabulary read as 0, every idle thread's state word as BLOCKED),
in which, for each thing the loop is doing at the queues, a CPU of
`S` (a SEAT) is doing it:

    seatA k, seatB k   two for each CPU `k` of the loop. One holds
                       the thread `k` is running (runqueue3's `run`
                       role, at its pc 51); the other is at rest,
                       or does an enqueue of a woken thread (the
                       arrival's, the drain's), or makes the pick
                       and holds the thread picked. At
                       `current := n` they change places (R says
                       "one or the other", `∃ b`).
    seatL j            lender `j` itself.
    seatT w            one for each worker thread, for its wake:
                       the compare-and-swap, the base, then parked
                       in runqueue3's `pre` role while the thread
                       is in a waker's hand or on a wake list. It
                       is at rest, 12, 13 or parked, never
                       elsewhere: at the enqueue's entry it HANDS
                       the thread to the enqueuing CPU's other seat
                       and is at rest again.

A seat takes runqueue3's own steps: inside a stretch the loop's
step IS the seat's (`lockstep`); between stretches the seat walks
runqueue3's test from its role back to pc 0 and out again (its
`choose`s given the values the loop has), several steps of `S` to
one of `x` or none. Two things are done to `S` that are NOT steps
of runqueue3's program, each by a lemma of
scheduler/whole4_lx.lean that the invariant survives it: a seat at
the first pc of a pick or an enqueue is given the loop's locals
(`inv_reseat`), and a parked worker's seat hands its thread to a
seat at rest (`inv_move`).

WHY THE WORKER'S SEAT DOES NOT DO THE ENQUEUE. It did, in this
file's first form, in step through the enqueue's release (loop pc
73 or 133, runqueue3's 186). `RunQueue3.Inv` has no clause at 186:
after the RUNNABLE store the enqueuer owns nothing. So with a CPU
at 73 nothing in `Inv S` and R said the thread's state word was
not BLOCKED, and a second wake of the same thread, which needs the
worker's seat at rest to walk to 12, could not be shown to find it
so. The state is unreachable in the machine (the enqueuer holds the
queue's lock, the thread is RUNNABLE on its list), but saying so
would have taken a new invariant of runqueue3's program. With the
enqueue on the CPU's own seat the worker's seat is always in a role
when off its rest, and the question does not arise.

## What the loop must supply (obligations, and where each stands)

  - THREAD. A seat's choice of a thread is `choose t < 64` then
    `t + 1`. The wake's thread is 5 to 12 at the compare-and-swap:
    PROVED, scheduler/whole4_lo.lean, `more_jreach` (`t25`). The
    pick's thread is not chosen: the seat loads it as the loop does.
  - QUEUE. A seat's choice of a queue is `choose q < 16`. The
    loop's is `eq` (the CPU's number, or that plus MAX_CPUS = 8) at
    an enqueue, and `q` (`me + 8`, `me`, or `(me + off) % nc`) at a
    pick: below 16 with at most NCPU (4) CPUs. PROVED, whole4_lo.lean,
    `more_jreach` (`eq` at the enqueues' first pcs, `q` through the
    pick's rounds).
  - BASE. Both sides choose it below NPRIO with one value: nothing
    to supply.
  - THE THREAD HELD IS A THREAD. To leave pc 51 for the enqueue or
    the block the seat must be there: the thread in `prev[k]` at the
    finish is not 0 and, if not the CPU's idle thread, has a seat.
    R's `Holds` is at rest for 0 and for the CPU's own idle thread
    only. That `prev[k]` is not 0 at the finish is PROVED,
    whole4_lo.lean, `more_jreach` (`prev`; `cur` and `next` with
    it). That a thread other than the CPU's idle thread has a seat
    is R's own to keep.
  - THE CONTEXT SWITCHED TO IS PREPARED. A CPU that switched to a
    context still at pc 0 would run the boot again and abandon both
    its threads. Of the loop alone this is
    scheduler/whole4_thm.lean's `context_running`, by the
    refinement, whose relation holds the lists' invariant, so it
    does not carry over by a frame argument. Of the joined system
    it is PROVED apart from R, scheduler/whole4_lz.lean,
    `switch_prepared` and `switch_lands`; it is not a clause of R.
  - NO SEAT STEPS AT PC 72. The related state's store leaves out
    `need_resched` (scheduler/whole4_lv.lean), which runqueue3's
    listing writes at 72 alone, so a seat stepping there would
    break R's `store`. It is NOT A CLAUSE OF R: `store` is
    re-proved in every case, and every case that steps a seat
    names the pcs it steps at. A lender's seat steps at the
    lender's own pc, which `lpath_reach` keeps off 72
    (scheduler/whole4_ll.lean); a loop's seat steps inside a
    stretch (runqueue3's 19 to 48, 153 to 186) or on a walk whose
    pcs its lemma lists (scheduler/whole4_lc.lean, whole4_le.lean,
    whole4_lk.lean), none of them 72. A seat merely STANDING at 72
    would break nothing, and none does.
  - ONE CPU A WAKE HAND. R says where a worker's seat is for each
    CPU that has the thread in a wake hand (from the
    compare-and-swap's win to the enqueue's entry or the push; from
    a drain's take to its enqueue's entry); two clauses (`oneHand`,
    `offHand`) say that at most one CPU has, and that a thread the
    wake lists hold is in no CPU's hand. Without them two CPUs in
    one state would share a seat, and the first to step would break
    R for the other. They are ESTABLISHED at the wake's
    compare-and-swap by runqueue3's invariant itself (a worker's
    seat off its rest is in a role, so the thread's state word is
    not BLOCKED and a second waker's swap fails):
    scheduler/whole4_lk.lean, `R_b25` and `blocked_free`. A
    drain's hand is established at 91 from R's `listed` and
    `offHand` and the wake chains' being disjoint:
    scheduler/whole4_lg.lean, `R_b91`.
  - THE WAKE LISTS. A worker's seat is parked exactly while the
    thread is in a waker's hand or on a wake list. R takes which
    threads the wake lists hold as a parameter (`Wk`) and says
    nothing of the lists' shape; scheduler/whole4_lg.lean gives
    the parameter (`WkOf`, off scheduler/whole4_w.lean's witness
    of the wake words).

## The lock, seen twice

scheduler/whole4_lt.lean proves the queue locks' invariant of the
joined system directly (`JSafe`: the loop's CPUs with their ticket
locals `ek`/`es`/`eq` and `pk`/`ps`/`q`, the lenders as further
parties). `RunQueue3.Inv S` has a lock invariant of its own, of the
seats' `tk`/`sv`/`q`. `seat_ticket`: under R they are the same
tickets, a CPU of the loop inside a stretch and its seat holding
equal queue, ticket and owner read.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The seats -/

/-- runqueue3's CPUs in the related state. -/
abbrev Seats (n m : Nat) : Nat := n + m + n + Scheduler.Loop.NWORK

def seatA (k : Fin n) : Fin (Seats n m) := ⟨k.val, by have := k.isLt; unfold Seats; omega⟩
def seatL (j : Fin m) : Fin (Seats n m) := ⟨n + j.val, by have := j.isLt; unfold Seats; omega⟩
def seatB (k : Fin n) : Fin (Seats n m) :=
  ⟨n + m + k.val, by have := k.isLt; unfold Seats; omega⟩
def seatT (w : Fin Scheduler.Loop.NWORK) : Fin (Seats n m) :=
  ⟨n + m + n + w.val, by have := w.isLt; unfold Seats; omega⟩

/-- The worker thread seat `w` is for. -/
def workerOf (w : Fin Scheduler.Loop.NWORK) : Nat := w.val + (Scheduler.Loop.NCPU + 1)

/-! ## Where a seat is -/

/-- At rest: in no role. -/
def Rest (c : Cpu) : Prop := c.pc = 0

/-- Holding `τ` as the thread a CPU runs: runqueue3's `run`. -/
def Runs (τ : Nat) (c : Cpu) : Prop := c.pc = 51 ∧ c.l "t" = τ

/-- Holding `τ` between its wake and its enqueue: runqueue3's `pre`. -/
def Parked (τ : Nat) (c : Cpu) : Prop := c.pc = 151 ∧ c.l "mode" = 1 ∧ c.l "t" = τ

/-- The seat of the thread a CPU numbered `i` holds: at rest if it
holds none or its own idle thread. -/
def Holds (i τ : Nat) (c : Cpu) : Prop := if τ = 0 ∨ τ = i + 1 then Rest c else Runs τ c

/-- The two seats of a CPU of the loop, by its pc: `N` for the thread
it holds, `O` the other. -/
structure LoopSeats (g : Store) (lc N O : Cpu) : Prop where
  /-- The thread held is `current[k]`. -/
  nCur : (lc.pc ≤ 216 ∨ lc.pc = 228 ∨ (231 ≤ lc.pc ∧ lc.pc ≤ 272) ∨ 276 ≤ lc.pc) →
    Holds lc.id (g "current" lc.id) N
  /-- After the switch, until `current` is stored: it is `prev[k]`. -/
  nPrev : ((217 ≤ lc.pc ∧ lc.pc ≤ 227) ∨ lc.pc = 229 ∨ lc.pc = 230 ∨ lc.pc = 273 ∨ lc.pc = 274) →
    Holds lc.id (g "prev" lc.id) N
  /-- The block's store made, `current` not yet. -/
  nDone : lc.pc = 275 → Rest N
  /-- No pick begun and no wake's enqueue under way, or the thread
  left has been disposed of. -/
  oRest : (lc.pc ≤ 39 ∨ (74 ≤ lc.pc ∧ lc.pc ≤ 99) ∨ (134 ≤ lc.pc ∧ lc.pc ≤ 147) ∨ lc.pc = 228 ∨
    lc.pc = 271 ∨ lc.pc = 272 ∨ 276 ≤ lc.pc) → Rest O
  /-- Between picks and after the last: the thread picked, if any. -/
  oNext : ((148 ≤ lc.pc ∧ lc.pc ≤ 152) ∨ (183 ≤ lc.pc ∧ lc.pc ≤ 216)) →
    Holds lc.id (lc.l "next") O
  /-- In the pick, in step: runqueue3's 19 to 48. -/
  oPick : (153 ≤ lc.pc ∧ lc.pc ≤ 182) → O.pc + 134 = lc.pc ∧ Corr Scheduler.Whole.renP PV lc O
  /-- After the switch: the thread switched to, `next[k]`. -/
  oNew : ((217 ≤ lc.pc ∧ lc.pc ≤ 227) ∨ lc.pc = 229 ∨ lc.pc = 230 ∨
      (273 ≤ lc.pc ∧ lc.pc ≤ 275)) → Holds lc.id (g "next" lc.id) O
  /-- The seats have changed places: `O` holds the thread yielded. -/
  oYield : (231 ≤ lc.pc ∧ lc.pc ≤ 236) → Holds lc.id (g "prev" lc.id) O
  /-- In the yield's enqueue, in step: runqueue3's 153 to 186. -/
  oEnq : (237 ≤ lc.pc ∧ lc.pc ≤ 270) → O.pc + 84 = lc.pc ∧ Corr enqueueLocal EV lc O
  /-- In the arrival's enqueue, in step: runqueue3's 153 to 186. The
  worker's seat handed the thread over at the entry. -/
  oArr : (40 ≤ lc.pc ∧ lc.pc ≤ 73) → O.pc = lc.pc + 113 ∧ Corr enqueueLocal EV lc O
  /-- In the drain's enqueue, in step. -/
  oDrn : (100 ≤ lc.pc ∧ lc.pc ≤ 133) → O.pc = lc.pc + 53 ∧ Corr enqueueLocal EV lc O

/-- A CPU of the loop has claimed `τ`'s wake and not yet handed it
on, and where `τ`'s seat `T` then is. -/
structure WakeHand (lc : Cpu) (τ : Nat) (T : Cpu) : Prop where
  /-- The compare-and-swap won; the context, then the base's choice. -/
  won : (26 ≤ lc.pc ∧ lc.pc ≤ 30 ∧ lc.l "t" = τ ∧ (lc.pc = 26 → lc.l "old" = 0)) →
    T.pc = 12 ∧ T.l "t" = τ
  /-- The base chosen, its store next. -/
  base : (lc.pc = 31 ∧ lc.l "t" = τ) → T.pc = 13 ∧ T.l "t" = τ ∧ T.l "bp" = lc.l "bp"
  /-- Between the base and the enqueue or the push. -/
  hand : (((32 ≤ lc.pc ∧ lc.pc ≤ 39) ∨ (76 ≤ lc.pc ∧ lc.pc ≤ 78)) ∧ lc.l "t" = τ) → Parked τ T
  /-- A drain has taken `τ` off its chain. -/
  drain : ((lc.pc = 94 ∧ lc.l "wc" = τ) ∨ (95 ≤ lc.pc ∧ lc.pc ≤ 99 ∧ lc.l "et" = τ)) → Parked τ T

/-- `lc` has `τ` in one of those hands. -/
def inWakeHand (lc : Cpu) (τ : Nat) : Prop :=
  (26 ≤ lc.pc ∧ lc.pc ≤ 39 ∧ lc.l "t" = τ ∧ (lc.pc = 26 → lc.l "old" = 0)) ∨
  (76 ≤ lc.pc ∧ lc.pc ≤ 78 ∧ lc.l "t" = τ) ∨
  (lc.pc = 94 ∧ lc.l "wc" = τ) ∨ (95 ≤ lc.pc ∧ lc.pc ≤ 99 ∧ lc.l "et" = τ)

/-- The locals the lender's path names (decided of the listing in
scheduler/whole4_ll.lean, `lender_locals`). `op` is not among them. -/
def LV : List String :=
  ["t", "mode", "w", "pl", "_", "self", "on", "rq", "q", "tk", "sv", "bs", "sq", "bk", "ln", "p",
   "lv", "i", "pv", "nx", "hh", "tl", "nb"]

/-- A lender and its seat: the same pc and the same locals of the
lender's path, but that from a call's return to the store of `mode`
at 5, `mode` may differ (the seat has run runqueue3's 149 and the
test's loop back to 3; `lcall` goes there at once). The seat's `op`,
which the path never names, is its own. -/
def LSeat (lc c : Cpu) : Prop :=
  c.pc = lc.pc ∧ ∀ y, y ∈ LV → (y = "mode" → 6 ≤ lc.pc) → c.l y = lc.l y

/-- **R.** `Wk` is the set of threads the wake lists hold (a waker's
push made, no drain's enqueue begun), the wake lists' half's to
define. -/
structure R (Wk : Nat → Prop) (x : Joint n m) (S : Sys (Seats n m)) : Prop where
  /-- The loop's store as runqueue3's program sees it. -/
  store : S.g = viewG x.p.g
  lend : ∀ j, LSeat (x.ag j) (S.cpu (seatL j))
  loop : ∀ k, ∃ b : Bool,
    LoopSeats x.p.g (x.p.cpu k) (S.cpu (if b then seatA k else seatB k))
      (S.cpu (if b then seatB k else seatA k))
  hands : ∀ k w, WakeHand (x.p.cpu k) (workerOf w) (S.cpu (seatT w))
  listed : ∀ w, Wk (workerOf w) → Parked (workerOf w) (S.cpu (seatT w))
  /-- A worker's seat is at rest otherwise. -/
  idleT : ∀ w, ¬ Rest (S.cpu (seatT w)) →
    (∃ k, inWakeHand (x.p.cpu k) (workerOf w)) ∨ Wk (workerOf w)
  /-- At most one CPU has a given worker's thread in a wake hand. -/
  oneHand : ∀ k k' w, inWakeHand (x.p.cpu k) (workerOf w) →
    inWakeHand (x.p.cpu k') (workerOf w) → k = k'
  /-- A thread the wake lists hold is in no CPU's hand. -/
  offHand : ∀ w, Wk (workerOf w) → ∀ k, ¬ inWakeHand (x.p.cpu k) (workerOf w)

/-! ## The base case -/

/-- runqueue3's initial state with the lenders already at their
choice of a thread, as `jinit` has them. -/
def sinit (n m : Nat) : Sys (Seats n m) :=
  { g := fun _ _ => 0,
    cpu := fun c => { pc := if n ≤ c.val ∧ c.val < n + m then 3 else 0, id := c.val,
                      l := fun _ => 0 },
    ctx := fun _ => { pc := 0, l := fun _ => 0 } }

theorem sinit_pc (c : Fin (Seats n m)) : ((sinit n m).cpu c).pc = 0 ∨ ((sinit n m).cpu c).pc = 3 := by
  simp only [sinit]; split <;> simp

open RunQueue3 in
/-- runqueue3's invariant holds of it: no clause speaks of pc 0 or 3
with every word and local zero. -/
theorem inv_sinit (n m : Nat) : RunQueue3.Inv (sinit n m) where
  ids := fun _ => rfl
  lock := ⟨fun _ => Nat.le_refl _,
           fun c => by
             rcases sinit_pc c with e | e <;> simp [LockCpu, holding, freshSv, inCrit, e],
           fun c c' _ hc => by rcases sinit_pc c with e | e <;> simp [holding, e] at hc⟩
  roles := fun c => by
    rcases sinit_pc c with e | e <;> simp [RoleOK, arr, popped, run, pre, enq, moving, e]
  actO := fun τ hs => by simp [sinit, WAKING, RUNNING] at hs
  ownU := fun c c' τ ho _ => by
    rcases sinit_pc c with e | e <;> simp [own, arr, popped, run, pre, enq, e] at ho
  movO := fun c c' τ hm _ => by rcases sinit_pc c with e | e <;> simp [moving, e] at hm
  movU := fun c c' τ hm _ => by rcases sinit_pc c with e | e <;> simp [moving, e] at hm
  prio := fun τ => by show (0 : Nat) < NPRIO; decide
  q := ⟨fun _ => [], {
    chain := fun i => by simp [sinit]; exact .nil
    nodup := fun _ => List.nodup_nil
    disj := fun _ _ _ h => by simp at h
    tail := fun _ _ h => by simp at h
    mirror := fun _ l1 b l2 e => by simp at e
    memOf := fun _ _ _ _ h => by simp at h
    ofMem := fun τ h0 => by simp [sinit] at h0
    memS := fun _ _ h => by simp at h
    runQ := fun τ h => by simp [sinit, RUNNABLE] at h
    ownNQ := fun _ _ _ _ _ h => by simp at h
    movNQ := fun _ _ _ _ h => by simp at h
    cpus := fun c => by rcases sinit_pc c with e | e <;> simp [cpuOK_iff, e] }⟩

/-- The lent layer holds of it: no thread names a queue, and no seat
is inside a section. -/
theorem ll_sinit (n m : Nat) : RunQueue3.LL (sinit n m) := by
  rintro τ (hs | ⟨c, hb⟩)
  · exact absurd rfl hs.1
  · have hp := hb.2.1
    rcases sinit_pc (n := n) (m := m) c with e | e <;>
      (unfold RunQueue3.phase at hp; omega)

/-- **The initial state is related**, to a state with runqueue3's
invariant, the wake lists holding nothing. -/
theorem R_init (n m : Nat) :
    RunQueue3.InvL (sinit n m) ∧ R (fun _ => False) (jinit n m) (sinit n m) := by
  refine ⟨⟨inv_sinit n m, ll_sinit n m⟩, ?_⟩
  have rest : ∀ c : Fin (Seats n m), ¬ (n ≤ c.val ∧ c.val < n + m) → ((sinit n m).cpu c).pc = 0 :=
    fun c h => by simp [sinit, h]
  have restA : ∀ k : Fin n, ((sinit n m).cpu (seatA k)).pc = 0 := fun k =>
    rest _ (by have := k.isLt; simp only [seatA]; omega)
  have restB : ∀ k : Fin n, ((sinit n m).cpu (seatB k)).pc = 0 := fun k =>
    rest _ (by simp only [seatB]; omega)
  have restT : ∀ w, ((sinit n m).cpu (seatT w)).pc = 0 := fun w =>
    rest _ (by simp only [seatT]; omega)
  refine ⟨?_, fun j => ?_, fun k => ⟨true, ?_⟩, fun k w => ?_, fun w h => h.elim, fun w h => ?_,
    fun k _ w hk _ => ?_, fun w h => h.elim⟩
  · funext a i; simp [sinit, jinit, init, viewG]
  · refine ⟨?_, fun _ _ _ => rfl⟩
    have := j.isLt
    simp [sinit, jinit, seatL]
  · constructor <;> intro h <;>
      first
      | (simp [jinit, init] at h; done)
      | (simp [jinit, init, Holds, Rest]; first | exact restA k | exact restB k)
  · constructor <;> intro h <;> simp [jinit, init] at h
  · exact absurd (restT w) h
  · simp [jinit, init, inWakeHand] at hk

/-! ## The lock, seen twice -/

/-- **A CPU of the loop inside a stretch and its seat hold the same
ticket**: equal queue, ticket and owner read. The CPU's other seat
at the pick, at the yield's enqueue, at the arrival's and at the
drain's. -/
theorem seat_ticket {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (k : Fin n) :
    (153 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 182 →
      ∃ c, (c = S.cpu (seatA k) ∨ c = S.cpu (seatB k)) ∧ c.l "q" = (x.p.cpu k).l "q" ∧
        c.l "tk" = (x.p.cpu k).l "pk" ∧ c.l "sv" = (x.p.cpu k).l "ps") ∧
    (237 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 270 →
      ∃ c, (c = S.cpu (seatA k) ∨ c = S.cpu (seatB k)) ∧ c.l "q" = (x.p.cpu k).l "eq" ∧
        c.l "tk" = (x.p.cpu k).l "ek" ∧ c.l "sv" = (x.p.cpu k).l "es") ∧
    (((40 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 73) ∨
        (100 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 133)) →
      ∃ c, (c = S.cpu (seatA k) ∨ c = S.cpu (seatB k)) ∧ c.l "q" = (x.p.cpu k).l "eq" ∧
        c.l "tk" = (x.p.cpu k).l "ek" ∧ c.l "sv" = (x.p.cpu k).l "es") := by
  obtain ⟨b, hb⟩ := h.loop k
  have side : ∀ c, c = S.cpu (if b then seatB k else seatA k) →
      c = S.cpu (seatA k) ∨ c = S.cpu (seatB k) := fun c e => by
    cases b
    · exact Or.inl e
    · exact Or.inr e
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨_, hc⟩ := hb.oPick hp
    exact ⟨_, side _ rfl, (hc "q" (by decide)).symm, (hc "tk" (by decide)).symm,
      (hc "sv" (by decide)).symm⟩
  · obtain ⟨_, hc⟩ := hb.oEnq hp
    exact ⟨_, side _ rfl, (hc "q" (by decide)).symm, (hc "tk" (by decide)).symm,
      (hc "sv" (by decide)).symm⟩
  · rcases hp with hp | hp
    · obtain ⟨_, hc⟩ := hb.oArr hp
      exact ⟨_, side _ rfl, (hc "q" (by decide)).symm, (hc "tk" (by decide)).symm,
        (hc "sv" (by decide)).symm⟩
    · obtain ⟨_, hc⟩ := hb.oDrn hp
      exact ⟨_, side _ rfl, (hc "q" (by decide)).symm, (hc "tk" (by decide)).symm,
        (hc "sv" (by decide)).symm⟩

/-- info: 'Scheduler.Whole4.R_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_init

end Scheduler.Whole4
