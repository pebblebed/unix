-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics
import concurrency.corelock

/-!
# concurrency/adaptive.lean

The adaptive lock: the word protocol, with the turnstile it blocks on
abstracted (concurrency/INVARIANTS.md, "Adaptive lock", "Turnstile";
PLAN.md, "Wait queues", "Blocking across CPUs"). Written in
`model/Lang.lean`, proved against `model/Sem.lean`, printed to
`adaptive.c`.

The words. A lock `l` has `owner[l]`, the id of the thread holding it
or 0, and `waiters[l]`, a flag that is 1 when a thread may be blocked
on it. Blocked threads sit on `l`'s turnstile, reached through a chain
hashed from `l`; each chain has a core lock of class sleepq, the one
lock held across a context switch. Here the turnstile is abstracted to
a word per thread, `onts[t] = l` while `t` waits on `l`, and the chain
lock is concurrency/corelock.lean's program inlined by `call`.

The protocol.

    adaptive_acquire(l):
      loop:
        CAS owner[l] 0 -> self; if it was 0, return      (fast path)
        if the owner is RUNNING: pause, loop             (spin: holder on a CPU)
        take the chain lock of l
        waiters[l] := 1 (exchange)
        CAS owner[l] 0 -> self; if it was 0, release the chain lock, return
        turnstile_block(l): enrol, publish BLOCKED, serve the chain
          lock, sleep until woken, run again; loop        (barging: contend again)
    adaptive_release(l):
      owner[l] := 0 (exchange)                           (barging release)
      if waiters[l] = 0: return                          (fast path)
      take the chain lock of l
      more := turnstile_wakeone(l)                       (pop one, wake it)
      if not more: waiters[l] := 0 (exchange)            (more: 0 only if none sleeps)
      release the chain lock

Every write is a read-modify-write. That is what makes the release's
"clear the owner, then read the flag" against the blocker's "set the
flag, then re-test the owner" sound on a store-buffering machine: the
Dekker shape, whose plain-store version loses a wakeup under TSO. The
program is `storeFree`, so model/TSO.lean reduces its TSO reachability
to SC reachability and every theorem below has a `_tso` form.

What is abstracted. `turnstile_block` and `turnstile_wakeone` have
bodies that abstract concurrency/turnstile.lean's structure and the
scheduler's block path (scheduler/loop.lean) to their effect on the
words this module reasons about. The turnstile becomes a membership
word per thread, `onts`, and a count per lock, `nwait`, which is what
the real turnstile keeps; the pop picks some enrolled thread (`choose`,
retried until it is one) and reads "more" from the count, as the
queue's head and count do, or answers 1 by a choice where the count
would say 0 (the lending turnstile's answer while the lock's record
lends, concurrency/lendlock.lean; the FIFO turnstile never takes
it), so which waiter wakes is turnstile.lean's business and not
this module's. The block becomes "publish BLOCKED,
then serve the chain lock" in the order loop.lean's finish fixes,
followed by the thread's absence until a waker moves it
BLOCKED -> WAKING and it runs again (the scheduler's drain and claim,
collapsed into the thread's own RUNNING store). The two words of a
change of enrolment are written one at a time under the chain lock;
the invariant names the one pc between them (`window`), and the count
is exact everywhere else (`countEnr`). The chain index is any function
of the lock; the C hashes the address (adaptive_chain).

The test. Each CPU forever takes any lock, holds it and releases it,
and while it holds the lock it may be taken off its CPU and put back
(`offCpu`, a `choose`): its state word leaves RUNNING for RUNNABLE
and returns, as scheduler/loop.lean's switch-out of a preempted
thread and a later pick and claim leave it, the claim collapsed into
the thread's own exchange as the block path's resume is. Without
that a holder is RUNNING whenever it is looked at, the spin never
gives up and no thread ever blocks: until 2026-11-11 the slow paths'
theorems were about states the invariant admits and the test did not
reach. With it a spinner reads RUNNABLE, enrols and sleeps, and the
holder's release wakes it (concurrency/adaptive_progress.lean,
`block_reached`, `sleeper_woken`; concurrency/adaptive_sim.py counts
both on random runs). The thread is the same thread on the same CPU
throughout (one thread per CPU); what runs there while it is away is
not modelled, and nothing is lent to it: concurrency/lend.lean's
calls are not in this program yet.

What is proved, for any number of CPUs, one thread each, under every
interleaving of that test:

* `mutual_exclusion`: no two threads hold the same lock.
* `chain_exclusive`: no two CPUs are inside the same chain's lock
  section (the core lock's theorem, re-proved over this program).
* `wake_finds_blocked`: when a waker pops a thread from a turnstile,
  that thread is BLOCKED. This is "no lost wakeups" (concurrency/
  INVARIANTS.md): a blocker enrols, publishes BLOCKED and serves the
  chain lock in that order, all under the chain lock the waker also
  holds, so the waker sees either no enrolment or a blocked thread,
  never a thread between its test and its block.
* `waiters_flagged`: while any thread is enrolled on a lock, the
  lock's flag is set, so a releaser's fast path cannot skip it.
* `blocked_enrolled`: a BLOCKED thread is enrolled on the lock it
  took, or has just been popped by a waker about to wake it.
* `away_owns`: a holder off its CPU is RUNNABLE and its lock's owner
  word still names it; being away gives nothing up.

Progress is concurrency/adaptive_live.lean's: `wake_coming`, a thread
enrolled on a lock always has a wake on its way (the lock is held, or
a releaser is between its clear and its wake, or a thread is on its
way to the fast path). It is the barging chain as an invariant: a
flag the fast path reads as 0 was cleared under the chain lock with
nobody enrolled; a thread that enrols after that read set the flag
before its re-test, whose CAS then sees the cleared owner, or a
barger's, who will read the flag as 1. The RMW discipline is what
makes "before" meaningful on TSO. The wake's bound is
concurrency/adaptive_bound.lean's, of the runs in which the abstract
pop's `choose` names an enrolled thread, with the holder's section
and its stretch off its CPU as parameters.

Assumptions beyond the model: one thread per CPU; the C compiler;
and the two abstractions above, whose other effects are
turnstile.lean's and loop.lean's to prove. A `call`'s text names the
function whose effect on the modelled words is the inlined body
(HACKING.md).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Adaptive
open Model

/-! ## Constants and the program -/

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
/-- Off its CPU and able to run: preempted (threads/thread.lean). -/
def RUNNABLE : Nat := 2
def WAKING   : Nat := 3
/-- Threads are 1..NTHREADS; one per CPU in the test. The number is
the kernel's MAX_CPUS (scheduler/ccb.h), as concurrency/
lendlock_view.lean's `MAX_CPUS` is: the lock's theorems are of as
many CPUs as the kernel is built for (PLAN.md, G8n). -/
def NTHREADS : Nat := 8
def NT1 : Nat := NTHREADS + 1
/-- Locks are 1..NLOCKS; 0 is "no lock" in `onts`. -/
def NLOCKS : Nat := 3
/-- Chains are 1..NCHAIN; the C's SQ_LOCK index. -/
def NCHAIN : Nat := 2

def cRUNNING : Expr := .sym "THREAD_RUNNING" RUNNING
/-- No thread: a free lock's owner word (threads/thread.h). -/
def cNONE : Expr := .sym "THREAD_NONE" 0

def ownerOf (l : Expr) : Ref := Ref.at "owner" l
def waitersOf (l : Expr) : Ref := Ref.at "waiters" l
def stateOf (t : Expr) : Ref := Ref.at "state" t
def ontsOf (t : Expr) : Ref := Ref.at "onts" t
def curOf (c : Expr) : Ref := Ref.at "current" c
def blkOf (c : Expr) : Ref := Ref.at "blk" c
def lkNext (b : Expr) : Ref := Ref.at "lk_next" b
def lkOwner (b : Expr) : Ref := Ref.at "lk_owner" b
def nwaitOf (l : Expr) : Ref := Ref.at "nwait" l

/-- The chain lock of chain `b`, concurrency/corelock.lean inlined. -/
def chainAcquire : Stmt :=
  .call "corelock_acquire(SQ_LOCK(b))"
    (Concurrency.CoreLock.acquire (lkNext (.var "b")) (lkOwner (.var "b")) "tk" "sv")
def chainRelease : Stmt :=
  .call "corelock_release(SQ_LOCK(b))" (Concurrency.CoreLock.release (lkOwner (.var "b")))
/-- `b = adaptive_chain(l)`: the chain of lock `l`; any function of
`l`. The model takes `l % NCHAIN + 1`, the C hashes the address. -/
def chainOf : Stmt :=
  .call "b = adaptive_chain(l)" (.assign "b" (.add (.mod (.var "l") (.lit NCHAIN)) (.lit 1)))

/-- `turnstile_block(l, b)`, abstracted: enrol on `l`, record the
chain for the finisher, publish BLOCKED, serve the chain lock, sleep
until a waker moves the state off BLOCKED, run again. -/
def tsBlock : Stmt :=
  .seq (.xchg "_" (ontsOf (.var "self")) (.var "l"))
  (.seq (.fetchAdd "_" (nwaitOf (.var "l")) (.lit 1))
  (.seq (.xchg "_" (blkOf (.var "me")) (.var "b"))
  (.seq (.xchg "_" (stateOf (.var "self")) (.lit BLOCKED))
  (.seq (.fetchAdd "_" (lkOwner (.var "b")) (.lit 1))
  (.seq (.load "st2" (stateOf (.var "self")))
  (.seq (.«while» (.eq (.var "st2") (.lit BLOCKED))
          (.seq (.prim "pause") (.load "st2" (stateOf (.var "self")))))
        (.xchg "_" (stateOf (.var "self")) (.lit RUNNING))))))))

/-- `more = turnstile_wakeone(l)`, abstracted: find a thread
enrolled on `l`, un-enrol it, wake it (BLOCKED -> WAKING), and report
whether another remains, or anything but 0 by a choice. The choice is
the real turnstile's answer while the lock's record lends
(concurrency/lendlock.lean, (2)): 1 with nobody left asleep, so that
the flag stays set and the thread lent to releases by the slow path.
It is made first, before the count is read, so that the wake is as
long as it was and no pc after it moved (PLAN.md, G8n). -/
def tsWake : Stmt :=
  .seq (.choose "more" (.lit 2))
  (.seq (.load "cnt" (nwaitOf (.var "l")))
  (.ite (.eq (.var "cnt") (.lit 0))
    .skip
    (.seq (.choose "t" (.lit NT1))
    (.seq (.load "m" (ontsOf (.var "t")))
    (.seq (.«while» (.ne (.var "m") (.var "l"))
            (.seq (.choose "t" (.lit NT1)) (.load "m" (ontsOf (.var "t")))))
    (.seq (.xchg "_" (nwaitOf (.var "l")) (.sub (.var "cnt") (.lit 1)))
    (.seq (.xchg "_" (ontsOf (.var "t")) (.lit 0))
    (.seq (.cas "wo" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING))
          (.assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))))))))))))

/-- `adaptive_acquire(l)`. -/
def acquire : Stmt :=
  .block (
  .seq (.assign "me" .cpu)
  (.seq (.load "self" (curOf (.var "me")))
        (.«while» .tt
          (.seq (.cas "old" (ownerOf (.var "l")) cNONE (.var "self"))
          (.seq (.ite (.eq (.var "old") cNONE) .ret .skip)
          (.seq (.load "st" (stateOf (.var "old")))
                (.ite (.eq (.var "st") cRUNNING)
                  (.prim "pause")
                  (.seq chainOf
                  (.seq chainAcquire
                  (.seq (.xchg "_" (waitersOf (.var "l")) (.lit 1))
                  (.seq (.cas "old" (ownerOf (.var "l")) cNONE (.var "self"))
                        (.ite (.eq (.var "old") cNONE)
                          (.seq chainRelease .ret)
                          (.call "turnstile_block(l, b)" tsBlock)))))))))))))

/-- `adaptive_release(l)`. -/
def release : Stmt :=
  .block (
  .seq (.xchg "_" (ownerOf (.var "l")) cNONE)
  (.seq (.load "w" (waitersOf (.var "l")))
  (.seq (.ite (.eq (.var "w") (.lit 0)) .ret .skip)
  (.seq chainOf
  (.seq chainAcquire
  (.seq (.call "more = turnstile_wakeone(l)" tsWake)
  (.seq (.ite (.eq (.var "more") (.lit 0)) (.xchg "_" (waitersOf (.var "l")) (.lit 0)) .skip)
        chainRelease)))))))

/-- The once-per-CPU prologue: this CPU runs thread cpu + 1. -/
def initCpu : Stmt :=
  .seq (.xchg "_" (curOf .cpu) (.add .cpu (.lit 1)))
       (.xchg "_" (stateOf (.add .cpu (.lit 1))) (.lit RUNNING))

/-- Inside its section a holder may be taken off its CPU and put
back: preempted, in the scheduler's words. Its state word leaves
RUNNING for RUNNABLE (scheduler/loop.lean's switch-out of a thread
that did not block) and returns to it (a CPU's pick and claim,
RUNNABLE -> RUNNING, collapsed into the thread's own exchange as the
block path's resume is). While it is away a spinner on its lock reads
a state that is not RUNNING and blocks. -/
def offCpu : Stmt :=
  .seq (.choose "off" (.lit 2))
       (.ite (.eq (.var "off") (.lit 1))
         (.seq (.xchg "_" (stateOf (.var "self")) (.lit RUNNABLE))
               (.xchg "_" (stateOf (.var "self")) (.lit RUNNING)))
         .skip)

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .seq initCpu
    (.«while» .tt
      (.seq (.choose "l" (.lit NLOCKS))
      (.seq (.assign "l" (.add (.var "l") (.lit 1)))
      (.seq acquire
      (.seq (.label "crit")
      (.seq offCpu release))))))

def prog : List Instr := compile test 0

theorem prog_length : prog.length = 82 := by decide

theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 82,   -- 2
      .choose "l" (.lit 3),   -- 3
      .assign "l" (.add (.var "l") (.lit 1)),   -- 4
      .assign "me" .cpu,   -- 5
      .load "self" (Ref.at "current" (.var "me")),   -- 6
      .br .tt 43,   -- 7
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 8
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 12,   -- 9
      .jmp 43,   -- 10
      .jmp 12,   -- 11
      .load "st" (Ref.at "state" (.var "old")),   -- 12
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 16,   -- 13
      .prim "pause",   -- 14
      .jmp 42,   -- 15
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 16
      .prim "preempt_disable",   -- 17
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 18
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 19
      .br (.ne (.var "sv") (.var "tk")) 24,   -- 20
      .prim "pause",   -- 21
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 22
      .jmp 20,   -- 23
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 24
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 25
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 31,   -- 26
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 27
      .prim "preempt_enable",   -- 28
      .jmp 43,   -- 29
      .jmp 42,   -- 30
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 31
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 32
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 33
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 34
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 35
      .load "st2" (Ref.at "state" (.var "self")),   -- 36
      .br (.eq (.var "st2") (.lit 0)) 41,   -- 37
      .prim "pause",   -- 38
      .load "st2" (Ref.at "state" (.var "self")),   -- 39
      .jmp 37,   -- 40
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 41
      .jmp 7,   -- 42
      .label "crit",   -- 43
      .choose "off" (.lit 2),   -- 44
      .br (.eq (.var "off") (.lit 1)) 49,   -- 45
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 2),   -- 46
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 47
      .jmp 49,   -- 48
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 49
      .load "w" (Ref.at "waiters" (.var "l")),   -- 50
      .br (.eq (.var "w") (.lit 0)) 54,   -- 51
      .jmp 81,   -- 52
      .jmp 54,   -- 53
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 54
      .prim "preempt_disable",   -- 55
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 56
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 57
      .br (.ne (.var "sv") (.var "tk")) 62,   -- 58
      .prim "pause",   -- 59
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 60
      .jmp 58,   -- 61
      .choose "more" (.lit 2),   -- 62
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 63
      .br (.eq (.var "cnt") (.lit 0)) 66,   -- 64
      .jmp 76,   -- 65
      .choose "t" (.lit 9),   -- 66
      .load "m" (Ref.at "onts" (.var "t")),   -- 67
      .br (.ne (.var "m") (.var "l")) 72,   -- 68
      .choose "t" (.lit 9),   -- 69
      .load "m" (Ref.at "onts" (.var "t")),   -- 70
      .jmp 68,   -- 71
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 72
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 73
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 74
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 75
      .br (.eq (.var "more") (.lit 0)) 79,   -- 76
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 77
      .jmp 79,   -- 78
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 79
      .prim "preempt_enable",   -- 80
      .jmp 2   -- 81
    ] := by
  decide

/-- Every write is a read-modify-write. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-! ## Roles by pc -/

/-- The chain of lock `l`, as the program computes it. -/
def chain (l : Nat) : Nat := l % NCHAIN + 1

/-- Holds a ticket for chain `b`: from the fetch-add to the serve. -/
def holding (c : Cpu) : Prop :=
  (19 ≤ c.pc ∧ c.pc ≤ 27) ∨ (31 ≤ c.pc ∧ c.pc ≤ 35) ∨ (57 ≤ c.pc ∧ c.pc ≤ 79)
/-- `sv` was just read from `lk_owner[b]`. -/
def freshSv (c : Cpu) : Prop := c.pc = 20 ∨ c.pc = 23 ∨ c.pc = 58 ∨ c.pc = 61
/-- Inside chain `b`'s lock section. -/
def inCrit (c : Cpu) : Prop :=
  (24 ≤ c.pc ∧ c.pc ≤ 27) ∨ (31 ≤ c.pc ∧ c.pc ≤ 35) ∨ (62 ≤ c.pc ∧ c.pc ≤ 79)
/-- Holds lock `l`: from a winning CAS to the release exchange, on
its CPU or off it. -/
def holds (c : Cpu) : Prop :=
  (c.pc = 9 ∧ c.l "old" = 0) ∨ c.pc = 10 ∨ (c.pc = 26 ∧ c.l "old" = 0) ∨
  (27 ≤ c.pc ∧ c.pc ≤ 29) ∨ (43 ≤ c.pc ∧ c.pc ≤ 49)
/-- Off its CPU, holding lock `l`: between the two exchanges of
`offCpu`. -/
def away (c : Cpu) : Prop := c.pc = 47
/-- The flag of `l` is pinned at 1 by this CPU: set, and the chain lock
still held. -/
def flagPinned (c : Cpu) : Prop := (25 ≤ c.pc ∧ c.pc ≤ 27) ∨ (31 ≤ c.pc ∧ c.pc ≤ 35)
/-- Enrolled on `l`'s turnstile, chain lock held, not yet asleep. -/
def enrolled (c : Cpu) : Prop := 32 ≤ c.pc ∧ c.pc ≤ 35
/-- Asleep: off the CPU until a waker moves the state off BLOCKED. -/
def spinning (c : Cpu) : Prop := 36 ≤ c.pc ∧ c.pc ≤ 40
/-- Midway through a change of enrolment, under the chain lock:
enrolled but not yet counted (pc 32), or counted out but not yet
un-enrolled (pc 73). -/
def window (c : Cpu) : Prop := c.pc = 32 ∨ c.pc = 73

/-- The threads among `1..t` enrolled on `l`: what the turnstile's
count stands for. -/
def countEnr (g : Store) (l : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => countEnr g l t + (if g "onts" (t + 1) = l then 1 else 0)

theorem countEnr_congr {g g' : Store} {l : Nat} (h : ∀ τ, g' "onts" τ = g "onts" τ) :
    ∀ t, countEnr g' l t = countEnr g l t
  | 0 => rfl
  | t + 1 => by simp only [countEnr, countEnr_congr h t, h]

theorem countEnr_init (l : Nat) (hl : 1 ≤ l) : ∀ t, countEnr (fun _ _ => 0) l t = 0
  | 0 => rfl
  | t + 1 => by
    have : (0 : Nat) ≠ l := by omega
    simp [countEnr, countEnr_init l hl t, this]

theorem countEnr_set_out {g : Store} {l τ v : Nat} :
    ∀ t, (τ = 0 ∨ t < τ) → countEnr (g.set "onts" τ v) l t = countEnr g l t
  | 0, _ => rfl
  | t + 1, h => by
    have e : t + 1 ≠ τ := by omega
    have ih := countEnr_set_out (g := g) (l := l) (τ := τ) (v := v) t (by omega)
    simp only [countEnr, ih, Store.set_def, e, and_false, ite_false]

/-- Popping an enrolled thread lowers the count by one. -/
theorem countEnr_pop {g : Store} {l τ v : Nat} (hv : v ≠ l) (he : g "onts" τ = l) :
    ∀ t, 1 ≤ τ → τ ≤ t → countEnr (g.set "onts" τ v) l t + 1 = countEnr g l t
  | 0, h1, h2 => by omega
  | t + 1, h1, h2 => by
    by_cases e : τ = t + 1
    · subst e
      have := countEnr_set_out (g := g) (l := l) (τ := t + 1) (v := v) t (Or.inr (by omega))
      simp [countEnr, this, he, hv]
    · have := countEnr_pop hv he t h1 (by omega)
      have e' : t + 1 ≠ τ := Ne.symm e
      by_cases e2 : g "onts" (t + 1) = l <;> simp [countEnr, e', e2] <;> omega

/-- Enrolling a thread that was not raises the count by one. -/
theorem countEnr_push {g : Store} {l τ : Nat} (he : g "onts" τ ≠ l) :
    ∀ t, 1 ≤ τ → τ ≤ t → countEnr (g.set "onts" τ l) l t = countEnr g l t + 1
  | 0, h1, h2 => by omega
  | t + 1, h1, h2 => by
    by_cases e : τ = t + 1
    · subst e
      have := countEnr_set_out (g := g) (l := l) (τ := t + 1) (v := l) t (Or.inr (by omega))
      simp [countEnr, this, he]
    · have := countEnr_push he t h1 (by omega)
      have e' : t + 1 ≠ τ := Ne.symm e
      by_cases e2 : g "onts" (t + 1) = l <;> simp [countEnr, e', e2] <;> omega

/-- A change of enrolment on another lock leaves the count alone. -/
theorem countEnr_skip {g : Store} {l τ v : Nat} (hv : v ≠ l) (he : g "onts" τ ≠ l) :
    ∀ t, countEnr (g.set "onts" τ v) l t = countEnr g l t
  | 0 => rfl
  | t + 1 => by
    have := countEnr_skip hv he t
    by_cases e : τ = t + 1
    · subst e; simp [countEnr, this, he, hv]
    · have e' : t + 1 ≠ τ := Ne.symm e
      simp [countEnr, this, e']

theorem countEnr_zero {g : Store} {l : Nat} :
    ∀ t, countEnr g l t = 0 → ∀ τ, 1 ≤ τ → τ ≤ t → g "onts" τ ≠ l
  | 0, _, τ, h1, h2 => by omega
  | t + 1, h, τ, h1, h2 => by
    by_cases e2 : g "onts" (t + 1) = l
    · simp [countEnr, e2] at h
    · simp [countEnr, e2] at h
      by_cases e : τ = t + 1
      · subst e; exact e2
      · exact countEnr_zero t h τ h1 (by omega)

theorem countEnr_pos {g : Store} {l τ : Nat} (he : g "onts" τ = l) :
    ∀ t, 1 ≤ τ → τ ≤ t → 1 ≤ countEnr g l t
  | 0, h1, h2 => by omega
  | t + 1, h1, h2 => by
    by_cases e : τ = t + 1
    · subst e; simp [countEnr, he]
    · have := countEnr_pos he t h1 (by omega)
      simp only [countEnr]; omega

/-! ## The invariant -/

/-- The per-CPU clauses. The CPU's thread is `c.id + 1`. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 81
  /-- The else-jumps after a `ret` are never reached. -/
  dead : c.pc ≠ 11 ∧ c.pc ≠ 30 ∧ c.pc ≠ 53
  me : 6 ≤ c.pc → c.l "me" = c.id
  self : 7 ≤ c.pc → c.l "self" = c.id + 1
  lRange : 5 ≤ c.pc → 1 ≤ c.l "l"
  bChain : ((17 ≤ c.pc ∧ c.pc ≤ 41) ∨ (55 ≤ c.pc ∧ c.pc ≤ 80)) → c.l "b" = chain (c.l "l")
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  /-- The thread's state: RUNNING except through the block and while
  the holder is off its CPU, when it is RUNNABLE. -/
  running : ((2 ≤ c.pc ∧ c.pc ≤ 34) ∨ (42 ≤ c.pc ∧ ¬ away c)) → g "state" (c.id + 1) = RUNNING
  off : away c → g "state" (c.id + 1) = RUNNABLE
  blocked35 : c.pc = 35 → g "state" (c.id + 1) = BLOCKED
  /-- Enrolment: the word is the lock exactly from the enrol to the pop. -/
  ontsClean : ¬ (32 ≤ c.pc ∧ c.pc ≤ 40) → g "onts" (c.id + 1) = 0
  ontsEnr : enrolled c → g "onts" (c.id + 1) = c.l "l"
  spin : spinning c →
    (g "onts" (c.id + 1) = c.l "l" ∧ g "state" (c.id + 1) = BLOCKED) ∨
    (g "onts" (c.id + 1) = 0 ∧ (g "state" (c.id + 1) = WAKING ∨ g "state" (c.id + 1) = BLOCKED))
  st2 : (c.pc = 37 ∨ c.pc = 40) → c.l "st2" ≠ BLOCKED → g "state" (c.id + 1) = WAKING
  woken : c.pc = 41 → g "state" (c.id + 1) = WAKING ∧ g "onts" (c.id + 1) = 0
  /-- Ownership of the adaptive lock. -/
  holdS : holds c → g "owner" (c.l "l") = c.id + 1
  flagSet : flagPinned c → g "waiters" (c.l "l") = 1
  /-- The waker: the count it read, and the thread it picked. -/
  cntOK : (64 ≤ c.pc ∧ c.pc ≤ 72) → c.l "cnt" = g "nwait" (c.l "l")
  cntNone : c.pc = 65 → c.l "cnt" = 0
  cntPos : (66 ≤ c.pc ∧ c.pc ≤ 75) → 1 ≤ c.l "cnt"
  /-- The loaded `m` is `onts[t]` at the loop test, whether it was
  reached from the first load or from the body's. -/
  mFound : (c.pc = 68 ∨ c.pc = 71) → c.l "m" = c.l "l" → g "onts" (c.l "t") = c.l "l"
  found : (72 ≤ c.pc ∧ c.pc ≤ 73) → g "onts" (c.l "t") = c.l "l"
  cntAfter : (73 ≤ c.pc ∧ c.pc ≤ 75) → g "nwait" (c.l "l") + 1 = c.l "cnt"
  cleared : c.pc = 74 → g "onts" (c.l "t") = 0
  wakeBlocked : c.pc = 74 → g "state" (c.l "t") = BLOCKED
  /-- `more = 0` means the count is zero: nobody is left to wake. -/
  moreOK : (c.pc = 65 ∨ (76 ≤ c.pc ∧ c.pc ≤ 77)) → c.l "more" = 0 → g "nwait" (c.l "l") = 0
  moreNone : c.pc = 77 → c.l "more" = 0

/-- One CPU's ticket, against its chain's two words. -/
def LockCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c → owner ≤ c.l "tk" ∧ c.l "tk" < next) ∧
  (freshSv c → c.l "sv" ≤ owner) ∧
  (inCrit c → c.l "tk" = owner)

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  small : n ≤ NTHREADS
  cpu   : ∀ c, CpuOK s.g (s.cpu c)
  lkLe  : ∀ b, s.g "lk_owner" b ≤ s.g "lk_next" b
  lkCpu : ∀ c, LockCpu (s.g "lk_owner" ((s.cpu c).l "b")) (s.g "lk_next" ((s.cpu c).l "b")) (s.cpu c)
  lkTk  : ∀ c c', c ≠ c' → holding (s.cpu c) → holding (s.cpu c') →
            (s.cpu c).l "b" = (s.cpu c').l "b" → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk"
  /-- Ids that are no CPU's thread are never enrolled. -/
  ontsDead : ∀ t, (t = 0 ∨ n < t) → s.g "onts" t = 0
  /-- One waker per popped thread. -/
  wakerU : ∀ c c', (s.cpu c).pc = 74 → (s.cpu c').pc = 74 →
             (s.cpu c).l "t" = (s.cpu c').l "t" → c = c'
  /-- A sleeper that is un-enrolled but still BLOCKED has its waker at
  the wake CAS. -/
  spinBlocked : ∀ c, spinning (s.cpu c) → s.g "onts" (c.val + 1) = 0 →
                  s.g "state" (c.val + 1) = BLOCKED →
                  ∃ c', (s.cpu c').pc = 74 ∧ (s.cpu c').l "t" = c.val + 1
  /-- A waker's target is a thread asleep on some CPU. -/
  wakerSpin : ∀ c, (s.cpu c).pc = 74 → ∃ c', c'.val + 1 = (s.cpu c).l "t" ∧ spinning (s.cpu c')
  /-- The flag of a lock with an enrolled thread is set. -/
  flagCovers : ∀ τ, s.g "onts" τ ≠ 0 → s.g "waiters" (s.g "onts" τ) = 1
  /-- The turnstile's count is the number of threads enrolled, but for
  the one CPU midway through a change of enrolment (`window`), which
  holds the chain lock. -/
  cntIdle : ∀ l, 1 ≤ l → (∀ c, ¬ (window (s.cpu c) ∧ (s.cpu c).l "l" = l)) →
              s.g "nwait" l = countEnr s.g l NTHREADS
  cntPend : ∀ c, window (s.cpu c) →
              s.g "nwait" ((s.cpu c).l "l") + 1 = countEnr s.g ((s.cpu c).l "l") NTHREADS

variable {n : Nat} {s : Sys n}

/-! ## What the invariant yields -/

theorem holding_of_inCrit {c : Cpu} (h : inCrit c) : holding c := by
  unfold inCrit holding at *; omega

/-- Mutual exclusion per chain. -/
theorem Inv.chainMutex (h : Inv s) (c c' : Fin n) (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hb : (s.cpu c).l "b" = (s.cpu c').l "b") : c = c' := by
  by_cases hne : c = c'
  · exact hne
  · have h1 := (h.lkCpu c).2.2 hc
    have h2 := (h.lkCpu c').2.2 hc'
    have := h.lkTk c c' hne (holding_of_inCrit hc) (holding_of_inCrit hc') hb
    rw [hb] at h1
    exact absurd (h1.trans h2.symm) this

/-- Two CPUs in chain sections for the same lock are the same CPU. -/
theorem Inv.sameLock (h : Inv s) (c c' : Fin n) (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  apply h.chainMutex c c' hc hc'
  rw [(h.cpu c).bChain (by unfold inCrit at hc; omega), (h.cpu c').bChain (by unfold inCrit at hc'; omega), hl]

/-- Mutual exclusion of the adaptive lock. -/
theorem Inv.mutex (h : Inv s) (c c' : Fin n) (hc : holds (s.cpu c)) (hc' : holds (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  have h1 := (h.cpu c).holdS hc
  have h2 := (h.cpu c').holdS hc'
  rw [hl, h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

/-! ## Initial state -/

theorem inv_init (hn : n ≤ NTHREADS) : Inv (init n) where
  ids := fun _ => rfl
  small := hn
  cpu := fun c => by
    constructor <;> simp [init, holds, away, enrolled, spinning, flagPinned] <;> omega
  lkLe := fun _ => Nat.le_refl _
  lkCpu := fun c => by simp [init, LockCpu, holding, freshSv, inCrit]
  lkTk := fun c c' _ h1 => by simp [init, holding] at h1
  ontsDead := fun _ _ => rfl
  wakerU := fun c c' h1 => by simp [init] at h1
  spinBlocked := fun c h1 => by simp [init, spinning] at h1
  wakerSpin := fun c h1 => by simp [init] at h1
  flagCovers := fun τ h1 => by simp [init] at h1
  cntIdle := fun l hl _ => by simp [init, countEnr_init l hl]
  cntPend := fun c h1 => by simp [init, window] at h1

/-! ## Frame lemmas -/

/-- CpuOK survives a change of globals that another CPU is entitled
to make: its own current slot, state and enrolment words that are not
this CPU's thread nor the thread it is waking, owner and flag words
of locks this CPU is not holding or pinning, and enrolment words set
to and from values other than this CPU's lock. -/
theorem CpuOK.congr {g g' : Store} {c : Cpu}
    (hcur : g' "current" c.id = g "current" c.id)
    (hst : ∀ τ, g' "state" τ ≠ g "state" τ → τ ≠ c.id + 1 ∧ ¬ (c.pc = 74 ∧ τ = c.l "t"))
    (hon : ∀ τ, g' "onts" τ ≠ g "onts" τ →
             τ ≠ c.id + 1 ∧
             ((62 ≤ c.pc ∧ c.pc ≤ 79) → g' "onts" τ ≠ c.l "l" ∧ g "onts" τ ≠ c.l "l") ∧
             ¬ (c.pc = 74 ∧ τ = c.l "t"))
    (how : ∀ l, g' "owner" l ≠ g "owner" l → ¬ (holds c ∧ c.l "l" = l))
    (hwa : ∀ l, g' "waiters" l ≠ g "waiters" l → ¬ (flagPinned c ∧ c.l "l" = l))
    (hnw : ∀ l, g' "nwait" l ≠ g "nwait" l → ¬ ((62 ≤ c.pc ∧ c.pc ≤ 79) ∧ c.l "l" = l))
    (h : CpuOK g c) : CpuOK g' c := by
  have hstS : ∀ τ, τ = c.id + 1 → g' "state" τ = g "state" τ := fun τ e =>
    Classical.byContradiction fun hne => (hst τ hne).1 e
  have honS : ∀ τ, τ = c.id + 1 → g' "onts" τ = g "onts" τ := fun τ e =>
    Classical.byContradiction fun hne => (hon τ hne).1 e
  have hontsT : ∀ τ, c.pc = 74 → τ = c.l "t" → g' "onts" τ = g "onts" τ := fun τ hp e =>
    Classical.byContradiction fun hne => (hon τ hne).2.2 ⟨hp, e⟩
  have hstT : ∀ τ, c.pc = 74 → τ = c.l "t" → g' "state" τ = g "state" τ := fun τ hp e =>
    Classical.byContradiction fun hne => (hst τ hne).2 ⟨hp, e⟩
  have hnwS : (62 ≤ c.pc ∧ c.pc ≤ 79) → g' "nwait" (c.l "l") = g "nwait" (c.l "l") := fun hr =>
    Classical.byContradiction fun hne => hnw _ hne ⟨hr, rfl⟩
  have honL : (62 ≤ c.pc ∧ c.pc ≤ 79) → g "onts" (c.l "t") = c.l "l" →
      g' "onts" (c.l "t") = g "onts" (c.l "t") := fun hr he =>
    Classical.byContradiction fun hne => ((hon _ hne).2.1 hr).2 he
  exact {
    pcMax := h.pcMax
    dead := h.dead
    me := h.me
    self := h.self
    lRange := h.lRange
    bChain := h.bChain
    cur := fun hh => by rw [hcur]; exact h.cur hh
    running := fun hh => by rw [hstS _ rfl]; exact h.running hh
    off := fun hh => by rw [hstS _ rfl]; exact h.off hh
    blocked35 := fun hh => by rw [hstS _ rfl]; exact h.blocked35 hh
    ontsClean := fun hh => by rw [honS _ rfl]; exact h.ontsClean hh
    ontsEnr := fun hh => by rw [honS _ rfl]; exact h.ontsEnr hh
    spin := fun hh => by rw [honS _ rfl, hstS _ rfl]; exact h.spin hh
    st2 := fun hh h2 => by rw [hstS _ rfl]; exact h.st2 hh h2
    woken := fun hh => by rw [honS _ rfl, hstS _ rfl]; exact h.woken hh
    holdS := fun hh => by
      by_cases e : g' "owner" (c.l "l") = g "owner" (c.l "l")
      · rw [e]; exact h.holdS hh
      · exact absurd ⟨hh, rfl⟩ (how _ e)
    flagSet := fun hh => by
      by_cases e : g' "waiters" (c.l "l") = g "waiters" (c.l "l")
      · rw [e]; exact h.flagSet hh
      · exact absurd ⟨hh, rfl⟩ (hwa _ e)
    cntOK := fun hh => by rw [hnwS (by omega)]; exact h.cntOK hh
    cntNone := h.cntNone
    cntPos := h.cntPos
    mFound := fun hh hm => by rw [honL (by omega) (h.mFound hh hm)]; exact h.mFound hh hm
    found := fun hh => by rw [honL (by omega) (h.found hh)]; exact h.found hh
    cntAfter := fun hh => by rw [hnwS (by omega)]; exact h.cntAfter hh
    cleared := fun hh => by rw [hontsT _ hh rfl]; exact h.cleared hh
    wakeBlocked := fun hh => by rw [hstT _ hh rfl]; exact h.wakeBlocked hh
    moreOK := fun hh hm => by rw [hnwS (by omega)]; exact h.moreOK hh hm
    moreNone := h.moreNone
  }

/-- A CPU's lock view at a new pc with the same ticket, read and chain. -/
theorem LockCpu.congr_pc {owner next : Nat} {c c' : Cpu} (h : LockCpu owner next c)
    (htk : c'.l "tk" = c.l "tk") (hsv : c'.l "sv" = c.l "sv")
    (hh : holding c' → holding c) (hf : freshSv c' → freshSv c) (hc : inCrit c' → inCrit c) :
    LockCpu owner next c' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun x => by rw [htk]; exact h1 (hh x), fun x => by rw [hsv]; exact h2 (hf x),
         fun x => by rw [htk]; exact h3 (hc x)⟩

theorem LockCpu.next_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c) :
    LockCpu owner (next + 1) c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, hF, hC⟩
  have := hH hh; omega

theorem LockCpu.owner_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c)
    (hne : holding c → c.l "tk" ≠ owner) : LockCpu (owner + 1) next c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, fun hf => ?_, fun hc => ?_⟩
  · have := hH hh; have := hne hh; omega
  · have := hF hf; omega
  · have := hC hc; have := hne (holding_of_inCrit hc); omega

theorem ids_upd (k : Fin n) (c' : Cpu) (h : ∀ c, (s.cpu c).id = c.val) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_apply, hid, h]
  · simp [upd_apply, hck, h]

/-- The other CPUs' clauses survive a change by `k` that stays within
what `CpuOK.congr` allows for each of them. -/
theorem Inv.othersOK (h : Inv s) (k : Fin n) {g' : Store}
    (hcur : ∀ i, i ≠ (s.cpu k).id → g' "current" i = s.g "current" i)
    (hst : ∀ c, c ≠ k → ∀ τ, g' "state" τ ≠ s.g "state" τ →
             τ ≠ (s.cpu c).id + 1 ∧ ¬ ((s.cpu c).pc = 74 ∧ τ = (s.cpu c).l "t"))
    (hon : ∀ c, c ≠ k → ∀ τ, g' "onts" τ ≠ s.g "onts" τ →
             τ ≠ (s.cpu c).id + 1 ∧
             ((62 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 79) →
                g' "onts" τ ≠ (s.cpu c).l "l" ∧ s.g "onts" τ ≠ (s.cpu c).l "l") ∧
             ¬ ((s.cpu c).pc = 74 ∧ τ = (s.cpu c).l "t"))
    (how : ∀ c, c ≠ k → ∀ l, g' "owner" l ≠ s.g "owner" l → ¬ (holds (s.cpu c) ∧ (s.cpu c).l "l" = l))
    (hwa : ∀ c, c ≠ k → ∀ l, g' "waiters" l ≠ s.g "waiters" l → ¬ (flagPinned (s.cpu c) ∧ (s.cpu c).l "l" = l))
    (hnw : ∀ c, c ≠ k → ∀ l, g' "nwait" l ≠ s.g "nwait" l →
             ¬ ((62 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 79) ∧ (s.cpu c).l "l" = l)) :
    ∀ c, c ≠ k → CpuOK g' (s.cpu c) := by
  intro c hck
  have hid' : (s.cpu c).id ≠ (s.cpu k).id := by
    intro heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)
  exact CpuOK.congr (hcur _ hid') (hst c hck) (hon c hck) (how c hck) (hwa c hck) (hnw c hck) (h.cpu c)

/-- The lock invariant survives a step that leaves the lock words
alone and keeps `k`'s ticket, if any. -/
theorem Inv.lockLocal (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hg : ∀ b, g' "lk_owner" b = s.g "lk_owner" b ∧ g' "lk_next" b = s.g "lk_next" b)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "b")) (s.g "lk_next" (c'.l "b")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "b" = (s.cpu k).l "b") :
    (∀ b, g' "lk_owner" b ≤ g' "lk_next" b) ∧
    (∀ c, LockCpu (g' "lk_owner" ((upd s.cpu k c' c).l "b")) (g' "lk_next" ((upd s.cpu k c' c).l "b")) (upd s.cpu k c' c)) ∧
    (∀ c c'', c ≠ c'' → holding (upd s.cpu k c' c) → holding (upd s.cpu k c' c'') →
       (upd s.cpu k c' c).l "b" = (upd s.cpu k c' c'').l "b" →
       (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c'').l "tk") := by
  refine ⟨fun b => ?_, fun c => ?_, fun c c'' hne hc hc'' hb => ?_⟩
  · rw [(hg b).1, (hg b).2]; exact h.lkLe b
  · by_cases hck : c = k
    · subst hck; simp only [upd_same, (hg _).1, (hg _).2]; exact hlk
    · simp only [upd_ne _ _ _ _ hck, (hg _).1, (hg _).2]; exact h.lkCpu c
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc
      rw [htk]; exact h.lkTk _ c'' hne hk hc'' (hbb ▸ hb)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc''
      rw [htk]; exact h.lkTk c _ hne hc hk (hbb ▸ hb)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      exact h.lkTk c c'' hne hc hc'' hb

/-- `Inv` from its fields with the three lock facts bundled, so a
frame lemma can supply them at once. -/
theorem Inv.mk' {s : Sys n}
    (ids : ∀ c, (s.cpu c).id = c.val) (small : n ≤ NTHREADS) (cpu : ∀ c, CpuOK s.g (s.cpu c))
    (lock : (∀ b, s.g "lk_owner" b ≤ s.g "lk_next" b) ∧
            (∀ c, LockCpu (s.g "lk_owner" ((s.cpu c).l "b")) (s.g "lk_next" ((s.cpu c).l "b")) (s.cpu c)) ∧
            (∀ c c', c ≠ c' → holding (s.cpu c) → holding (s.cpu c') →
               (s.cpu c).l "b" = (s.cpu c').l "b" → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk"))
    (ontsDead : ∀ t, (t = 0 ∨ n < t) → s.g "onts" t = 0)
    (wakerU : ∀ c c', (s.cpu c).pc = 74 → (s.cpu c').pc = 74 → (s.cpu c).l "t" = (s.cpu c').l "t" → c = c')
    (spinBlocked : ∀ c, spinning (s.cpu c) → s.g "onts" (c.val + 1) = 0 → s.g "state" (c.val + 1) = BLOCKED →
                     ∃ c', (s.cpu c').pc = 74 ∧ (s.cpu c').l "t" = c.val + 1)
    (wakerSpin : ∀ c, (s.cpu c).pc = 74 → ∃ c', c'.val + 1 = (s.cpu c).l "t" ∧ spinning (s.cpu c'))
    (flagCovers : ∀ τ, s.g "onts" τ ≠ 0 → s.g "waiters" (s.g "onts" τ) = 1)
    (cnt : (∀ l, 1 ≤ l → (∀ c, ¬ (window (s.cpu c) ∧ (s.cpu c).l "l" = l)) →
              s.g "nwait" l = countEnr s.g l NTHREADS) ∧
           (∀ c, window (s.cpu c) →
              s.g "nwait" ((s.cpu c).l "l") + 1 = countEnr s.g ((s.cpu c).l "l") NTHREADS)) : Inv s :=
  ⟨ids, small, cpu, lock.1, lock.2.1, lock.2.2, ontsDead, wakerU, spinBlocked, wakerSpin, flagCovers,
   cnt.1, cnt.2⟩

/-- Waker uniqueness survives a step by `k` that neither enters nor
leaves the wake CAS, or does so with no competitor. -/
theorem Inv.wakerU_keep (h : Inv s) (k : Fin n) (c' : Cpu)
    (hwk : (c'.pc = 74 ↔ (s.cpu k).pc = 74) ∧ (c'.pc = 74 → c'.l "t" = (s.cpu k).l "t")) :
    ∀ c c'', (upd s.cpu k c' c).pc = 74 → (upd s.cpu k c' c'').pc = 74 →
      (upd s.cpu k c' c).l "t" = (upd s.cpu k c' c'').l "t" → c = c'' := by
  intro c c'' h1 h2 h3
  by_cases hck : c = k <;> by_cases hck' : c'' = k
  · exact hck.trans hck'.symm
  · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2 h3
    exact h.wakerU _ c'' (hwk.1.1 h1) h2 (by rw [← hwk.2 h1]; exact h3)
  · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2 h3
    exact h.wakerU c _ h1 (hwk.1.1 h2) (by rw [h3]; exact hwk.2 h2)
  · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2 h3
    exact h.wakerU c c'' h1 h2 h3

/-- The sleepers' wakers survive a step by `k` that leaves every
sleeper's words alone and the wake CAS occupancy unchanged. -/
theorem Inv.spinBlocked_keep (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hon : ∀ c, c ≠ k → spinning (s.cpu c) → g' "onts" (c.val + 1) = s.g "onts" (c.val + 1))
    (hst : ∀ c, c ≠ k → spinning (s.cpu c) → g' "state" (c.val + 1) = s.g "state" (c.val + 1))
    (hk : spinning c' → spinning (s.cpu k) ∧ g' "onts" (k.val + 1) = s.g "onts" (k.val + 1) ∧
            g' "state" (k.val + 1) = s.g "state" (k.val + 1))
    (hwk : (c'.pc = 74 ↔ (s.cpu k).pc = 74) ∧ (c'.pc = 74 → c'.l "t" = (s.cpu k).l "t")) :
    ∀ c, spinning (upd s.cpu k c' c) → g' "onts" (c.val + 1) = 0 → g' "state" (c.val + 1) = BLOCKED →
      ∃ c'', (upd s.cpu k c' c'').pc = 74 ∧ (upd s.cpu k c' c'').l "t" = c.val + 1 := by
  intro c hsp h1 h2
  have hsp' : spinning (s.cpu c) ∧ s.g "onts" (c.val + 1) = 0 ∧ s.g "state" (c.val + 1) = BLOCKED := by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hsp
      obtain ⟨a, b, d⟩ := hk hsp
      exact ⟨a, by rw [← b]; exact h1, by rw [← d]; exact h2⟩
    · simp only [upd_ne _ _ _ _ hck] at hsp
      exact ⟨hsp, by rw [← hon c hck hsp]; exact h1, by rw [← hst c hck hsp]; exact h2⟩
  obtain ⟨c'', h3, h4⟩ := h.spinBlocked c hsp'.1 hsp'.2.1 hsp'.2.2
  refine ⟨c'', ?_, ?_⟩
  · by_cases hck : c'' = k
    · subst hck; simp only [upd_same]; exact hwk.1.2 h3
    · simpa [upd_apply, hck] using h3
  · by_cases hck : c'' = k
    · subst hck; simp only [upd_same]; rw [hwk.2 (hwk.1.2 h3)]; exact h4
    · simpa [upd_apply, hck] using h4

/-- The wakers' targets survive a step by `k` that keeps `k` asleep if
a waker has it, and the wake CAS occupancy unchanged. -/
theorem Inv.wakerSpin_keep (h : Inv s) (k : Fin n) (c' : Cpu)
    (hwk : (c'.pc = 74 ↔ (s.cpu k).pc = 74) ∧ (c'.pc = 74 → c'.l "t" = (s.cpu k).l "t"))
    (hspin : spinning (s.cpu k) → ¬ spinning c' →
               ∀ c, (s.cpu c).pc = 74 → (s.cpu c).l "t" ≠ (s.cpu k).id + 1) :
    ∀ c, (upd s.cpu k c' c).pc = 74 →
      ∃ c'', c''.val + 1 = (upd s.cpu k c' c).l "t" ∧ spinning (upd s.cpu k c' c'') := by
  intro c h1
  have h1' : (s.cpu c).pc = 74 ∧ (upd s.cpu k c' c).l "t" = (s.cpu c).l "t" := by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at h1 ⊢; exact ⟨hwk.1.1 h1, hwk.2 h1⟩
    · refine ⟨by simpa [upd_apply, hck] using h1, by simp [upd_apply, hck]⟩
  obtain ⟨c'', h2, h3⟩ := h.wakerSpin c h1'.1
  refine ⟨c'', by rw [h1'.2]; exact h2, ?_⟩
  by_cases hck : c'' = k
  · subst hck; simp only [upd_same]
    by_cases hns : spinning c'
    · exact hns
    · exfalso; exact hspin h3 hns c h1'.1 (by rw [← h2, h.ids])
  · simp only [upd_ne _ _ _ _ hck]; exact h3

/-- The count clauses survive a step by `k` that leaves `onts` and
`nwait` alone and neither enters nor leaves the window. -/
theorem Inv.cnt_keep (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hon : ∀ τ, g' "onts" τ = s.g "onts" τ) (hnw : ∀ l, g' "nwait" l = s.g "nwait" l)
    (hwin : (window c' ↔ window (s.cpu k)) ∧ (window c' → c'.l "l" = (s.cpu k).l "l")) :
    (∀ l, 1 ≤ l → (∀ c, ¬ (window (upd s.cpu k c' c) ∧ (upd s.cpu k c' c).l "l" = l)) →
       g' "nwait" l = countEnr g' l NTHREADS) ∧
    (∀ c, window (upd s.cpu k c' c) →
       g' "nwait" ((upd s.cpu k c' c).l "l") + 1 = countEnr g' ((upd s.cpu k c' c).l "l") NTHREADS) := by
  have hc : ∀ l, countEnr g' l NTHREADS = countEnr s.g l NTHREADS := fun l => countEnr_congr hon _
  refine ⟨fun l hl hno => ?_, fun c hw => ?_⟩
  · rw [hnw, hc]; apply h.cntIdle l hl
    intro c ⟨hw, hl'⟩
    by_cases hck : c = k
    · subst hck
      exact hno c ⟨by rw [upd_same]; exact hwin.1.2 hw, by rw [upd_same, hwin.2 (hwin.1.2 hw)]; exact hl'⟩
    · exact hno c (by rw [upd_ne _ _ _ _ hck]; exact ⟨hw, hl'⟩)
  · by_cases hck : c = k
    · subst hck; rw [upd_same] at hw ⊢; rw [hnw, hc, hwin.2 hw]; exact h.cntPend c (hwin.1.1 hw)
    · rw [upd_ne _ _ _ _ hck] at hw ⊢; rw [hnw, hc]; exact h.cntPend c hw

/-- A step by `k` that changes only `k`'s own pc and locals and, at
most, `k`'s own `current` and `blk` slots. -/
theorem Inv.local (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ name i, ¬ ((name = "current" ∨ name = "blk") ∧ i = (s.cpu k).id) → g' name i = s.g name i)
    (hok : CpuOK g' c')
    (hlk : LockCpu (s.g "lk_owner" (c'.l "b")) (s.g "lk_next" (c'.l "b")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "b" = (s.cpu k).l "b")
    (hwk : (c'.pc = 74 ↔ (s.cpu k).pc = 74) ∧ (c'.pc = 74 → c'.l "t" = (s.cpu k).l "t"))
    (hwin : (window c' ↔ window (s.cpu k)) ∧ (window c' → c'.l "l" = (s.cpu k).l "l"))
    (hspin : spinning c' → spinning (s.cpu k))
    (hspin2 : spinning (s.cpu k) → ¬ spinning c' → s.g "state" ((s.cpu k).id + 1) ≠ BLOCKED) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hid' : ∀ c, c ≠ k → (s.cpu c).id ≠ (s.cpu k).id := by
    intro c hck heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)
  have hst : ∀ τ, g' "state" τ = s.g "state" τ := fun τ => hg _ _ (by simp)
  have hon : ∀ τ, g' "onts" τ = s.g "onts" τ := fun τ => hg _ _ (by simp)
  have how : ∀ l, g' "owner" l = s.g "owner" l := fun l => hg _ _ (by simp)
  have hwa : ∀ l, g' "waiters" l = s.g "waiters" l := fun l => hg _ _ (by simp)
  have hnw : ∀ l, g' "nwait" l = s.g "nwait" l := fun l => hg _ _ (by simp)
  refine Inv.mk' (ids_upd k c' h.ids hid) h.small ?_
    (h.lockLocal k c' g' (fun b => ⟨hg _ _ (by simp), hg _ _ (by simp)⟩) hlk hhold) ?_
    (h.wakerU_keep k c' hwk) (h.spinBlocked_keep k c' g' (fun c _ _ => hon _) (fun c _ _ => hst _)
      (fun hs => ⟨hspin hs, hon _, hst _⟩) hwk) (h.wakerSpin_keep k c' hwk ?_) ?_
    (h.cnt_keep k c' g' hon hnw hwin)
  · intro c; by_cases hck : c = k
    · subst hck; simpa [upd_apply] using hok
    · simp only [upd_apply, hck, ite_false]
      exact CpuOK.congr (hg _ _ (by simp [hid' c hck])) (fun τ e => absurd (hst τ) e)
        (fun τ e => absurd (hon τ) e) (fun l e => absurd (how l) e) (fun l e => absurd (hwa l) e)
        (fun l e => absurd (hnw l) e) (h.cpu c)
  · intro t ht; show g' "onts" t = 0; rw [hon]; exact h.ontsDead t ht
  · intro hs hns c h69c ht
    have := hspin2 hs hns
    have hb := (h.cpu c).wakeBlocked h69c
    rw [ht] at hb; exact this hb
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by rw [← hon]; exact hτ
    show g' "waiters" (g' "onts" τ) = 1
    rw [hon, hwa]; exact h.flagCovers τ hτ'

/-! ## The step theorem: closers -/

set_option hygiene false in
macro "k_facts" : tactic =>
  `(tactic| (have hk := h.cpu k
             have hdead0 := h.ontsDead 0 (Or.inl rfl)
             cases hk
             have hsmall := h.small
             have hidk := h.ids k
             have hklt := k.isLt))

set_option hygiene false in
macro "cpuok_closer " hp:ident : tactic =>
  `(tactic| (k_facts
             constructor <;> (try intro hh) <;> (try intro hh2) <;>
             simp only [$hp:ident, holds, away, enrolled, spinning, flagPinned, chain, upd_apply,
                        Store.set_def, BLOCKED, RUNNING, RUNNABLE, WAKING, NT1, NTHREADS, NLOCKS, NCHAIN] at * <;>
             (try simp_all) <;> omega))

set_option hygiene false in
macro "lock_closer " hp:ident : tactic =>
  `(tactic| (have hl := h.lkCpu k
             simp only [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢
             (try simp_all) <;> omega))

set_option hygiene false in
macro "adaptive_close " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
             first
             | (intro _ _ _; rfl)
             | (intro name i hi; simp [Store.set_def] <;> omega)
             | (intro name i hi; simp [Store.set_def]; intro e; exact absurd ⟨by simp [e], rfl⟩ hi)
             | (simp [holding, $hp:ident, upd_apply] <;> omega)
             | (simp [window, $hp:ident, upd_apply] <;> omega)
             | (simp [$hp:ident, upd_apply] <;> omega)
             | (simp [spinning, $hp:ident, upd_apply] <;> omega)
             | (lock_closer $hp)
             | (cpuok_closer $hp)
             | (intro h1 h2; k_facts; simp [spinning, $hp:ident, upd_apply, BLOCKED, WAKING] at * <;> (try simp_all) <;> omega)))

set_option hygiene false in
macro "adaptive_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]
             (try (have hme0 : (s.cpu k).l "me" = (s.cpu k).id := (h.cpu k).me (by omega); simp only [hme0]))
             adaptive_close $hp))

set_option hygiene false in
macro "adaptive_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]
             (try simp only [BLOCKED, RUNNING, WAKING, NT1, NTHREADS] at $hc:ident)
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true,
                        BLOCKED, RUNNING, WAKING, NT1, NTHREADS]
             adaptive_close $hp))

/-! ## Helpers for the special steps -/

theorem set_ne_index {g : Store} {name name' : String} {i j v : Nat}
    (h : g.set name i v name' j ≠ g name' j) : name' = name ∧ j = i := by
  by_cases e : name' = name ∧ j = i
  · exact e
  · simp [Store.set_def, e] at h

theorem Inv.thread_eq (h : Inv s) {c c' : Fin n} (e : c.val + 1 = (s.cpu c').id + 1) : c = c' := by
  rw [h.ids] at e; exact Fin.ext (by omega)

theorem Inv.val_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : c.val ≠ (s.cpu k).id :=
  fun e => hck (Fin.ext (by rw [h.ids k] at e; exact e))

/-- An enrolled id is some CPU's thread, and that CPU is between its
enrol and its pop, on the lock the word names. -/
theorem Inv.enrolled_cpu (h : Inv s) {τ : Nat} (hτ : s.g "onts" τ ≠ 0) :
    ∃ c : Fin n, c.val + 1 = τ ∧ 32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40 ∧
      s.g "onts" τ = (s.cpu c).l "l" := by
  have hlive : ¬ (τ = 0 ∨ n < τ) := fun hd => hτ (h.ontsDead τ hd)
  obtain ⟨c, hcv⟩ : ∃ c : Fin n, c.val = τ - 1 := ⟨⟨τ - 1, by omega⟩, rfl⟩
  have e : c.val + 1 = τ := by omega
  have hc := h.cpu c
  have hidc := h.ids c
  have e' : (s.cpu c).id + 1 = τ := by rw [hidc]; exact e
  rw [← e'] at hτ
  refine ⟨c, e, ?_⟩
  by_cases hr : 32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40
  · refine ⟨hr.1, hr.2, ?_⟩
    rw [← e']
    by_cases h34 : (s.cpu c).pc ≤ 35
    · exact hc.ontsEnr ⟨hr.1, h34⟩
    · rcases hc.spin ⟨by omega, hr.2⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 hτ
  · exact absurd (hc.ontsClean hr) hτ

/-- A thread enrolled on the lock whose chain `k` holds in the waker's
section is asleep and BLOCKED, and is not `k`'s. -/
theorem Inv.enrolled_blocked (h : Inv s) (k : Fin n) (hk : 62 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 79)
    {τ : Nat} (hτ : s.g "onts" τ = (s.cpu k).l "l") (hl : (s.cpu k).l "l" ≠ 0) :
    ∃ c : Fin n, c.val + 1 = τ ∧ spinning (s.cpu c) ∧ s.g "state" τ = BLOCKED ∧ c ≠ k := by
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := h.enrolled_cpu (τ := τ) (by rw [hτ]; exact hl)
  have hck : c ≠ k := by intro e; subst e; omega
  have hsp : spinning (s.cpu c) := by
    by_cases h34 : (s.cpu c).pc ≤ 35
    · exfalso
      have hin : inCrit (s.cpu c) := by unfold inCrit; omega
      have hin' : inCrit (s.cpu k) := by unfold inCrit; omega
      exact hck (h.sameLock c k hin hin' (by rw [← hc4, hτ]))
    · unfold spinning; omega
  refine ⟨c, hc1, hsp, ?_, hck⟩
  have hidc := h.ids c
  have e' : (s.cpu c).id + 1 = τ := by rw [hidc]; exact hc1
  rcases (h.cpu c).spin hsp with ⟨_, h2⟩ | ⟨h1, _⟩
  · rw [← e']; exact h2
  · exfalso; rw [e', hτ] at h1; exact hl h1

/-- `k`'s thread is no other CPU's, and no CPU is at the wake CAS on
it unless `k` is asleep. -/
theorem Inv.own_thread (h : Inv s) (k : Fin n) (hns : ¬ spinning (s.cpu k)) (c : Fin n) (hck : c ≠ k)
    (τ : Nat) (hτ : τ = (s.cpu k).id + 1) :
    τ ≠ (s.cpu c).id + 1 ∧ ¬ ((s.cpu c).pc = 74 ∧ τ = (s.cpu c).l "t") := by
  refine ⟨fun e => hck ?_, fun ⟨hwk, ht⟩ => ?_⟩
  · rw [hτ, h.ids, h.ids] at e; exact Fin.ext (by omega)
  · obtain ⟨c', e', hsp⟩ := h.wakerSpin c hwk
    have : c' = k := h.thread_eq (by rw [e', ← ht, hτ])
    subst this; exact hns hsp

/-- No waker is at the wake CAS on `k`'s thread while `k` is awake. -/
theorem Inv.no_waker (h : Inv s) (k : Fin n) (hns : ¬ spinning (s.cpu k)) :
    ∀ c, (s.cpu c).pc = 74 → (s.cpu c).l "t" ≠ (s.cpu k).id + 1 := by
  intro c hwk ht
  obtain ⟨c', e', hsp⟩ := h.wakerSpin c hwk
  have : c' = k := h.thread_eq (by rw [e', ht])
  subst this; exact hns hsp

set_option hygiene false in
macro "k_start " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             have hidk := h.ids k
             have hsmall := h.small
             have hklt := k.isLt
             step_simp $hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]
             (try (have hme0 : (s.cpu k).l "me" = (s.cpu k).id := hk.me (by omega); simp only [hme0]))
             (try (have hself0 : (s.cpu k).l "self" = (s.cpu k).id + 1 := hk.self (by omega); simp only [hself0]))))

set_option hygiene false in
macro "k_ok " hp:ident : tactic =>
  `(tactic| (simp only [upd_same]; cpuok_closer $hp))

-- The lock facts for a step that leaves the lock words alone.
set_option hygiene false in
macro "lock_same " hp:ident : tactic =>
  `(tactic| (exact h.lockLocal k _ _ (fun b => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩)
               (by lock_closer $hp) (by simp [holding, $hp:ident, upd_apply]; try omega)))

/-- A CPU in the window is in its chain section. -/
theorem window_crit {c : Cpu} (h : window c) : inCrit c := by unfold window inCrit at *; omega

/-- While `k` is in its chain section and not in the window, no CPU is
in the window on `k`'s lock. -/
theorem Inv.no_window (h : Inv s) (k : Fin n) (hin : inCrit (s.cpu k)) (hnw : ¬ window (s.cpu k)) :
    ∀ c, ¬ (window (s.cpu c) ∧ (s.cpu c).l "l" = (s.cpu k).l "l") := fun c ⟨hw, hl⟩ => by
  have := h.sameLock c k (window_crit hw) hin hl
  subst this; exact hnw hw

/-- Another CPU in the window is on another lock than the one whose
chain `k` holds. -/
theorem Inv.window_other (h : Inv s) (k : Fin n) (hin : inCrit (s.cpu k)) (c : Fin n) (hck : c ≠ k)
    (hw : window (s.cpu c)) : (s.cpu c).l "l" ≠ (s.cpu k).l "l" :=
  fun e => hck (h.sameLock c k (window_crit hw) hin e)

/-- `k`'s thread id is within the count's range. -/
theorem Inv.self_le (h : Inv s) (k : Fin n) : 1 ≤ (s.cpu k).id + 1 ∧ (s.cpu k).id + 1 ≤ NTHREADS := by
  have := h.ids k; have := h.small; have := k.isLt; omega

/-- A CPU in its chain section but not in the window reads the count as
the number of enrolled threads. -/
theorem Inv.count_of (h : Inv s) (k : Fin n) (hin : inCrit (s.cpu k)) (hnw : ¬ window (s.cpu k)) :
    s.g "nwait" ((s.cpu k).l "l") = countEnr s.g ((s.cpu k).l "l") NTHREADS :=
  h.cntIdle _ ((h.cpu k).lRange (by unfold inCrit at hin; omega)) (h.no_window k hin hnw)

/-- pc 1: init publishes this CPU's thread RUNNING. -/
theorem Inv.init1 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 1) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def])
      (fun c hck _ => by simp [Store.set_def, h.val_ne hck])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck τ e
      obtain ⟨-, hτ⟩ := set_ne_index e
      exact h.own_thread k hns c hck τ hτ
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pcs 8 and 25: the owner CAS wins. `k` holds the lock from the
branch on. -/
theorem Inv.casWin (k : Fin n) (h : Inv s) (pc' : Nat)
    (hp : ((s.cpu k).pc = 8 ∧ pc' = 9) ∨ ((s.cpu k).pc = 25 ∧ pc' = 26))
    (h0 : s.g "owner" ((s.cpu k).l "l") = 0) :
    Inv { s with g := s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self"),
                 cpu := upd s.cpu k { s.cpu k with pc := pc', l := upd (s.cpu k).l "old" 0 } } := by
  have hk := h.cpu k; have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hself0 : (s.cpu k).l "self" = (s.cpu k).id + 1 := hk.self (by omega)
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hnoHold : ∀ c, ¬ (holds (s.cpu c) ∧ (s.cpu c).l "l" = (s.cpu k).l "l") := fun c ⟨hc, hl⟩ => by
    have := (h.cpu c).holdS hc; rw [hl, h0] at this; omega
  have hpc : (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 25 := by rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩ <;> omega
  have hpc' : pc' = 9 ∨ pc' = 26 := by rcases hp with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_
    (h.lockLocal k _ _ (fun b => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩)
      (by have hl := h.lkCpu k
          rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;>
            simp only [LockCpu, holding, freshSv, inCrit, hp, upd_apply] at hl ⊢ <;> (try simp_all) <;> omega)
      (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [holding, hp, upd_apply] <;> omega)) ?_
    (h.wakerU_keep k _ (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def]) (fun c _ _ => by simp [Store.set_def])
      (fun hs => absurd hs (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [spinning]))
      (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [hp, upd_apply])
      (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> cpuok_closer hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) ?_ (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c _ l e
      obtain ⟨-, hl⟩ := set_ne_index e
      rw [hl]; exact hnoHold c
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pc 24: the blocker sets the flag of `l`, under `l`'s chain lock. -/
theorem Inv.setFlag (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 24) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def]) (fun c _ _ => by simp [Store.set_def])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck l e ⟨hpin, hl⟩
      obtain ⟨-, hl'⟩ := set_ne_index e
      have hin' : inCrit (s.cpu c) := by unfold inCrit flagPinned at *; omega
      exact hck (h.sameLock c k hin' hin (by rw [hl, hl']))
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    have := h.flagCovers τ hτ'
    by_cases e : s.g "onts" τ = (s.cpu k).l "l"
    · simp [Store.set_def, e]
    · simpa [Store.set_def, e] using this

/-- pc 31: the blocker enrols on `l`, under `l`'s chain lock, and
enters the window: enrolled, not yet counted. -/
theorem Inv.enroll (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 31) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hnw : ¬ window (s.cpu k) := by unfold window; omega
  have hclean : s.g "onts" ((s.cpu k).id + 1) = 0 := hk.ontsClean (by omega)
  have hl1 : 1 ≤ (s.cpu k).l "l" := hk.lRange (by omega)
  have hflag : s.g "waiters" ((s.cpu k).l "l") = 1 := hk.flagSet (by unfold flagPinned; omega)
  have hsl := h.self_le k
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c hck _ => by simp [Store.set_def, h.val_ne hck])
      (fun c _ _ => by simp [Store.set_def])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_ ⟨?_, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        ?_ (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck τ e
      obtain ⟨-, hτ⟩ := set_ne_index e
      have hown := h.own_thread k hns c hck τ hτ
      refine ⟨hown.1, fun hsc => ?_, hown.2⟩
      have hin' : inCrit (s.cpu c) := by unfold inCrit; omega
      have hne : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e2 => hck (h.sameLock c k hin' hin e2)
      have hlc := (h.cpu c).lRange (by omega)
      rw [hτ]; simp only [Store.set_def, true_and, ite_true, hclean]
      exact ⟨Ne.symm hne, by omega⟩
  · intro t ht
    have : t ≠ (s.cpu k).id + 1 := by omega
    simpa [Store.set_def, this] using h.ontsDead t ht
  · intro τ hτ
    by_cases e : τ = (s.cpu k).id + 1
    · subst e; simp [Store.set_def, hflag]
    · have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def, e] using hτ
      simpa [Store.set_def, e] using h.flagCovers τ hτ'
  · -- cntIdle: k is now in the window on its lock, so only other locks
    intro l hl hno
    have hlk : l ≠ (s.cpu k).l "l" := fun e => hno k (by simp [upd_same, window, upd_apply, e])
    have hcnt := countEnr_skip (g := s.g) (τ := (s.cpu k).id + 1) (v := (s.cpu k).l "l") (l := l)
      (Ne.symm hlk) (by rw [hclean]; omega) NTHREADS
    simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    rw [hcnt]; apply h.cntIdle l hl
    intro c ⟨hw, hl'⟩
    by_cases hck : c = k
    · subst hck; exact hnw hw
    · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact ⟨hw, hl'⟩)
  · -- cntPend: k's lock gains one; other windows are on other locks
    intro c hw
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hw ⊢
      simp only [upd_apply, String.reduceEq, ite_false, Store.set_def, false_and]
      rw [countEnr_push (by rw [hclean]; omega) NTHREADS hsl.1 hsl.2, h.count_of c hin hnw]
    · simp only [upd_ne _ _ _ _ hck] at hw ⊢
      have hne := h.window_other k hin c hck hw
      have hlc := (h.cpu c).lRange (by unfold window at hw; omega)
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      rw [countEnr_skip (Ne.symm hne) (by rw [hclean]; omega)]
      exact h.cntPend c hw

/-- pc 32: the blocker counts itself in, leaving the window. -/
theorem Inv.countUp (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 32) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hw : window (s.cpu k) := by unfold window; omega
  have hl1 : 1 ≤ (s.cpu k).l "l" := hk.lRange (by omega)
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def]) (fun c _ _ => by simp [Store.set_def])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_ ⟨?_, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_ c hck
      intro c hck l e ⟨hsc, hl⟩
      obtain ⟨-, hl'⟩ := set_ne_index e
      have hin' : inCrit (s.cpu c) := by unfold inCrit; omega
      exact hck (h.sameLock c k hin' hin (by rw [hl, hl']))
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'
  · intro l hl hno
    have hc : ∀ l, countEnr (s.g.set "nwait" ((s.cpu k).l "l") (s.g "nwait" ((s.cpu k).l "l") + 1)) l NTHREADS =
        countEnr s.g l NTHREADS := fun l => countEnr_congr (fun τ => by simp [Store.set_def]) _
    simp only [hc]
    by_cases e : l = (s.cpu k).l "l"
    · subst e; simp only [Store.set_def, eq_self_iff_true, true_and, ite_true]; exact h.cntPend k hw
    · simp only [Store.set_def, e, and_false, ite_false]
      apply h.cntIdle l hl
      intro c ⟨hw', hl'⟩
      by_cases hck : c = k
      · subst hck; exact e hl'.symm
      · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact ⟨hw', hl'⟩)
  · intro c hw'
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hw'; simp [window] at hw'
    · simp only [upd_ne _ _ _ _ hck] at hw' ⊢
      have hne := h.window_other k hin c hck hw'
      have hc := countEnr_congr (g := s.g) (g' := s.g.set "nwait" ((s.cpu k).l "l") (s.g "nwait" ((s.cpu k).l "l") + 1))
        (l := (s.cpu c).l "l") (fun τ => by simp [Store.set_def]) NTHREADS
      simp only [hc, Store.set_def, hne, eq_self_iff_true, true_and, and_false, ite_false]
      exact h.cntPend c hw'

/-- pc 34: the blocker publishes BLOCKED, chain lock still held. -/
theorem Inv.publishBlocked (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 34) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def])
      (fun c hck _ => by simp [Store.set_def, h.val_ne hck])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck τ e
      obtain ⟨-, hτ⟩ := set_ne_index e
      exact h.own_thread k hns c hck τ hτ
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pcs 18 and 56: taking a ticket on chain `b`. -/
theorem Inv.lockTake (k : Fin n) (h : Inv s) (pc' : Nat)
    (hp : ((s.cpu k).pc = 18 ∧ pc' = 19) ∨ ((s.cpu k).pc = 56 ∧ pc' = 57)) :
    Inv { s with g := s.g.set "lk_next" ((s.cpu k).l "b") (s.g "lk_next" ((s.cpu k).l "b") + 1),
                 cpu := upd s.cpu k { s.cpu k with pc := pc', l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "b")) } } := by
  have hk := h.cpu k; have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩ <;> omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ ⟨?_, ?_, ?_⟩ ?_
    (h.wakerU_keep k _ (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def]) (fun c _ _ => by simp [Store.set_def])
      (fun hs => absurd hs (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [spinning]))
      (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [hp, upd_apply])
      (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> cpuok_closer hp
    · simp only [upd_ne _ _ _ _ hck]
      exact h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
  · intro b; simp only [Store.set_def]
    by_cases hb : b = (s.cpu k).l "b"
    · subst hb; simp; have := h.lkLe ((s.cpu k).l "b"); omega
    · simp [hb]; exact h.lkLe b
  · intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have := h.lkLe ((s.cpu c).l "b")
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;>
        simp [LockCpu, holding, freshSv, inCrit, hp, Store.set_def] <;> omega
    · simp only [upd_ne _ _ _ _ hck]
      have := h.lkCpu c
      by_cases hb : (s.cpu c).l "b" = (s.cpu k).l "b"
      · simp [Store.set_def, hb]; rw [hb] at this; exact this.next_succ
      · simp [Store.set_def, hb]; exact this
  · intro c c'' hne hc hc'' hb
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      simp at hb ⊢
      have := ((h.lkCpu c'').1 hc'').2; rw [← hb] at this; omega
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hb ⊢
      simp at hb ⊢
      have := ((h.lkCpu c).1 hc).2; rw [hb] at this; omega
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢; exact h.lkTk c c'' hne hc hc'' hb
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pcs 27, 35 and 79: serving chain `b`'s next ticket. At 35 it is the
finisher's serve: the blocker is BLOCKED and enrolled, and falls
asleep. -/
theorem Inv.lockServe (k : Fin n) (h : Inv s) (pc' : Nat)
    (hp : ((s.cpu k).pc = 27 ∧ pc' = 28) ∨ ((s.cpu k).pc = 35 ∧ pc' = 36) ∨ ((s.cpu k).pc = 79 ∧ pc' = 80)) :
    Inv { s with g := s.g.set "lk_owner" ((s.cpu k).l "b") (s.g "lk_owner" ((s.cpu k).l "b") + 1),
                 cpu := upd s.cpu k { s.cpu k with pc := pc', l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "b")) } } := by
  have hk := h.cpu k; have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> omega
  have hkh : holding (s.cpu k) := by unfold holding; rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> omega
  have hkc : (s.cpu k).l "tk" = s.g "lk_owner" ((s.cpu k).l "b") :=
    (h.lkCpu k).2.2 (by unfold inCrit; rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> omega)
  have hkn : (s.cpu k).l "tk" < s.g "lk_next" ((s.cpu k).l "b") := ((h.lkCpu k).1 hkh).2
  have hpcs : (s.cpu k).pc = 27 ∨ (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 79 := by
    rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> omega
  have hpcs' : pc' = 28 ∨ pc' = 36 ∨ pc' = 80 := by rcases hp with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  -- at 35 the thread is enrolled and BLOCKED, so it does not fall under spinBlocked
  have h35 : (s.cpu k).pc = 35 → s.g "onts" ((s.cpu k).id + 1) = (s.cpu k).l "l" ∧ 1 ≤ (s.cpu k).l "l" := fun e =>
    ⟨hk.ontsEnr (by unfold enrolled; omega), hk.lRange (by omega)⟩
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ ⟨?_, ?_, ?_⟩ ?_
    (h.wakerU_keep k _ (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [hp, upd_apply]))
    ?_
    (h.wakerSpin_keep k _ (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [hp, upd_apply])
      (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      have hbl := hk.blocked35
      have hen := hk.ontsEnr
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> cpuok_closer hp
    · simp only [upd_ne _ _ _ _ hck]
      exact h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
  · intro b; simp only [Store.set_def]
    by_cases hb : b = (s.cpu k).l "b"
    · subst hb; simp; have := h.lkLe ((s.cpu k).l "b"); omega
    · simp [hb]; exact h.lkLe b
  · intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same]
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;>
        simp [LockCpu, holding, freshSv, inCrit, hp, Store.set_def]
    · simp only [upd_ne _ _ _ _ hck]
      have := h.lkCpu c
      by_cases hb : (s.cpu c).l "b" = (s.cpu k).l "b"
      · simp [Store.set_def, hb]; rw [hb] at this
        apply this.owner_succ
        intro hh heq
        exact h.lkTk c k hck hh hkh hb (heq.trans hkc.symm)
      · simp [Store.set_def, hb]; exact this
  · intro c c'' hne hc hc'' hb
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [holding, hp] at hc
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hb ⊢
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [holding, hp] at hc''
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢; exact h.lkTk c c'' hne hc hc'' hb
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro c hsp h1 h2
    by_cases hck : c = k
    · exfalso; subst hck; simp only [upd_same] at hsp
      have h35' : (s.cpu c).pc = 35 := by
        rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [spinning] at hsp <;> omega
      obtain ⟨he, hl1⟩ := h35 h35'
      have h1' : s.g "onts" (c.val + 1) = 0 := by simpa [Store.set_def] using h1
      rw [← hidk, he] at h1'; omega
    · simp only [upd_ne _ _ _ _ hck] at hsp
      have h1' : s.g "onts" (c.val + 1) = 0 := by simpa [Store.set_def] using h1
      have h2' : s.g "state" (c.val + 1) = BLOCKED := by simpa [Store.set_def] using h2
      obtain ⟨c'', h3, h4⟩ := h.spinBlocked c hsp h1' h2'
      have hc'k : c'' ≠ k := by intro e; subst e; omega
      exact ⟨c'', by simp [upd_apply, hc'k, h3], by simp [upd_apply, hc'k, h4]⟩
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pc 41: the woken thread runs again. -/
theorem Inv.resume (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 41) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def])
      (fun c hck _ => by simp [Store.set_def, h.val_ne hck])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck τ e
      obtain ⟨-, hτ⟩ := set_ne_index e
      exact h.own_thread k hns c hck τ hτ
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pc 46: the holder is taken off its CPU, the lock still its own. -/
theorem Inv.goOff (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 46) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def])
      (fun c hck _ => by simp [Store.set_def, h.val_ne hck])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck τ e
      obtain ⟨-, hτ⟩ := set_ne_index e
      exact h.own_thread k hns c hck τ hτ
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pc 47: the holder is put back on a CPU. -/
theorem Inv.comeBack (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 47) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def])
      (fun c hck _ => by simp [Store.set_def, h.val_ne hck])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck τ e
      obtain ⟨-, hτ⟩ := set_ne_index e
      exact h.own_thread k hns c hck τ hτ
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pc 49: the release clears the owner. -/
theorem Inv.releaseOwner (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 49) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hkh : holds (s.cpu k) := by unfold holds; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def]) (fun c _ _ => by simp [Store.set_def])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) ?_ (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck l e ⟨hc, hl⟩
      obtain ⟨-, hl'⟩ := set_ne_index e
      exact hck (h.mutex c k hc hkh (by rw [hl, hl']))
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pc 72: the waker counts the thread it picked out, entering the
window: counted out, still enrolled. -/
theorem Inv.cntWrite (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 72) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hnw : ¬ window (s.cpu k) := by unfold window; omega
  have hl1 : 1 ≤ (s.cpu k).l "l" := hk.lRange (by omega)
  have hcnt : (s.cpu k).l "cnt" = s.g "nwait" ((s.cpu k).l "l") := hk.cntOK (by omega)
  have hpos : 1 ≤ (s.cpu k).l "cnt" := hk.cntPos (by omega)
  have hco := h.count_of k hin hnw
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def]) (fun c _ _ => by simp [Store.set_def])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_ ⟨?_, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_ c hck
      intro c hck l e ⟨hsc, hl⟩
      obtain ⟨-, hl'⟩ := set_ne_index e
      have hin' : inCrit (s.cpu c) := by unfold inCrit; omega
      exact hck (h.sameLock c k hin' hin (by rw [hl, hl']))
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'
  · intro l hl hno
    have hlk : l ≠ (s.cpu k).l "l" := fun e => hno k (by simp [upd_same, window, upd_apply, e])
    have hc := countEnr_congr (g := s.g) (g' := s.g.set "nwait" ((s.cpu k).l "l") ((s.cpu k).l "cnt" - 1))
      (l := l) (fun τ => by simp [Store.set_def]) NTHREADS
    simp only [hc, Store.set_def, hlk, and_false, ite_false]
    apply h.cntIdle l hl
    intro c ⟨hw, hl'⟩
    by_cases hck : c = k
    · subst hck; exact hnw hw
    · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact ⟨hw, hl'⟩)
  · intro c hw
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hw ⊢
      have hc := countEnr_congr (g := s.g) (g' := s.g.set "nwait" ((s.cpu c).l "l") ((s.cpu c).l "cnt" - 1))
        (l := (s.cpu c).l "l") (fun τ => by simp [Store.set_def]) NTHREADS
      simp only [hc, upd_apply, String.reduceEq, ite_false, Store.set_def, eq_self_iff_true, true_and, ite_true]
      omega
    · simp only [upd_ne _ _ _ _ hck] at hw ⊢
      have hne := h.window_other k hin c hck hw
      have hc := countEnr_congr (g := s.g) (g' := s.g.set "nwait" ((s.cpu k).l "l") ((s.cpu k).l "cnt" - 1))
        (l := (s.cpu c).l "l") (fun τ => by simp [Store.set_def]) NTHREADS
      simp only [hc, Store.set_def, hne, eq_self_iff_true, true_and, and_false, ite_false]
      exact h.cntPend c hw

/-- pc 73: the waker un-enrols the thread it picked, leaving the
window. That thread is asleep and BLOCKED (no lost wakeup), and becomes
`k`'s to wake. -/
theorem Inv.popClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 73) : Inv (step prog s k v) := by
  have hk := h.cpu k; have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hw : window (s.cpu k) := by unfold window; omega
  have hfound : s.g "onts" ((s.cpu k).l "t") = (s.cpu k).l "l" := hk.found ⟨by omega, by omega⟩
  have hl1 : 1 ≤ (s.cpu k).l "l" := hk.lRange (by omega)
  have hpend := h.cntPend k hw
  obtain ⟨ct, hct, hsp, hbl, hctk⟩ := h.enrolled_blocked k ⟨by omega, by omega⟩ hfound (by omega)
  have hidct := h.ids ct
  have hlive : (s.cpu k).l "t" ≤ n := by have := ct.isLt; omega
  have ht1 : 1 ≤ (s.cpu k).l "t" := by omega
  have htN : (s.cpu k).l "t" ≤ NTHREADS := by omega
  step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; cpuok_closer hp
    · simp only [upd_ne _ _ _ _ hck]
      by_cases hcct : c = ct
      · -- the sleeper: un-enrolled, still BLOCKED
        subst hcct
        have hc := h.cpu c
        have e : (s.cpu c).id + 1 = (s.cpu k).l "t" := by rw [hidct]; exact hct
        refine { hc with
          running := fun hh => by exfalso; unfold spinning away at *; omega
          off := fun hh => by exfalso; unfold spinning away at *; omega
          blocked35 := fun hh => by exfalso; unfold spinning at hsp; omega
          ontsClean := fun hh => by exfalso; unfold spinning at hsp; omega
          ontsEnr := fun hh => by exfalso; unfold spinning enrolled at *; omega
          spin := fun _ => Or.inr ⟨by simp [Store.set_def, e], Or.inr (by rw [e]; simpa [Store.set_def] using hbl)⟩
          st2 := fun hh h2 => by
            have := hc.st2 hh h2; rw [← e] at hbl; rw [hbl] at this; simp [BLOCKED, WAKING] at this
          woken := fun hh => by exfalso; unfold spinning at hsp; omega
          holdS := fun hh => by exfalso; unfold holds spinning at *; omega
          flagSet := fun hh => by exfalso; unfold flagPinned spinning at *; omega
          cntOK := fun hh => by exfalso; unfold spinning at hsp; omega
          cntNone := fun hh => by exfalso; unfold spinning at hsp; omega
          cntPos := fun hh => by exfalso; unfold spinning at hsp; omega
          mFound := fun hh _ => by exfalso; unfold spinning at hsp; omega
          found := fun hh => by exfalso; unfold spinning at hsp; omega
          cntAfter := fun hh => by exfalso; unfold spinning at hsp; omega
          cleared := fun hh => by exfalso; unfold spinning at hsp; omega
          wakeBlocked := fun hh => by exfalso; unfold spinning at hsp; omega
          moreOK := fun hh _ => by exfalso; unfold spinning at hsp; omega
          moreNone := fun hh => by exfalso; unfold spinning at hsp; omega
          cur := fun hh => by simpa [Store.set_def] using hc.cur hh }
      · refine CpuOK.congr (by simp [Store.set_def]) (fun τ e => absurd (by simp [Store.set_def]) e)
          ?_ (fun l e => absurd (by simp [Store.set_def]) e) (fun l e => absurd (by simp [Store.set_def]) e)
          (fun l e => absurd (by simp [Store.set_def]) e) (h.cpu c)
        intro τ e
        obtain ⟨-, hτ⟩ := set_ne_index e
        subst hτ
        refine ⟨fun e2 => hcct (Fin.ext (by rw [h.ids c] at e2; omega)), fun hsc => ?_, fun ⟨hwk, ht⟩ => ?_⟩
        · have hin' : inCrit (s.cpu c) := by unfold inCrit; omega
          have hne : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e2 => hck (h.sameLock c k hin' hin e2)
          have hlc := (h.cpu c).lRange (by omega)
          simp only [Store.set_def, true_and, ite_true, hfound]
          exact ⟨by omega, Ne.symm hne⟩
        · have := (h.cpu c).cleared hwk; rw [← ht, hfound] at this; omega
  · intro t ht
    have : t ≠ (s.cpu k).l "t" := by omega
    simpa [Store.set_def, this] using h.ontsDead t ht
  · -- wakerU: k enters 74; nobody else is at 74 on this thread
    intro c c'' h1 h2 h3
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · exfalso; subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2 h3
      simp [upd_apply] at h3
      have := (h.cpu c'').cleared h2; rw [← h3, hfound] at this; omega
    · exfalso; subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2 h3
      simp [upd_apply] at h3
      have := (h.cpu c).cleared h1; rw [h3, hfound] at this; omega
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2 h3; exact h.wakerU c c'' h1 h2 h3
  · -- spinBlocked: the sleeper's waker is k; everyone else keeps theirs
    intro c hsp' h1 h2
    by_cases hcct : c = ct
    · subst hcct; refine ⟨k, by simp [upd_apply], by simp [upd_apply, hct]⟩
    · have hck : c ≠ k := by intro e; subst e; simp [upd_apply, spinning] at hsp' <;> omega
      simp only [upd_ne _ _ _ _ hck] at hsp'
      have hne : c.val + 1 ≠ (s.cpu k).l "t" := fun e => hcct (Fin.ext (by omega))
      have h1' : s.g "onts" (c.val + 1) = 0 := by simpa [Store.set_def, hne] using h1
      have h2' : s.g "state" (c.val + 1) = BLOCKED := by simpa [Store.set_def] using h2
      obtain ⟨c'', h3, h4⟩ := h.spinBlocked c hsp' h1' h2'
      have hc'k : c'' ≠ k := by intro e; subst e; omega
      exact ⟨c'', by simp [upd_apply, hc'k, h3], by simp [upd_apply, hc'k, h4]⟩
  · -- wakerSpin
    intro c h1
    by_cases hck : c = k
    · subst hck; refine ⟨ct, by simp [upd_apply, hct], by simp [upd_apply, hctk, hsp]⟩
    · simp only [upd_ne _ _ _ _ hck] at h1 ⊢
      obtain ⟨c', e, hsp'⟩ := h.wakerSpin c h1
      have hc'k : c' ≠ k := by intro e2; subst e2; exact hns hsp'
      exact ⟨c', e, by simp [upd_apply, hc'k, hsp']⟩
  · intro τ hτ
    by_cases e : τ = (s.cpu k).l "t"
    · exfalso; subst e; simp [Store.set_def] at hτ
    · have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def, e] using hτ
      simpa [Store.set_def, e] using h.flagCovers τ hτ'
  · -- cntIdle: k's lock loses the popped thread; other locks are untouched
    intro l hl hno
    simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    by_cases e : l = (s.cpu k).l "l"
    · subst e
      have := countEnr_pop (g := s.g) (v := 0) (by omega) hfound NTHREADS ht1 htN
      omega
    · rw [countEnr_skip (by omega) (by rw [hfound]; exact Ne.symm e)]
      apply h.cntIdle l hl
      intro c ⟨hw', hl'⟩
      by_cases hck : c = k
      · subst hck; exact e hl'.symm
      · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact ⟨hw', hl'⟩)
  · intro c hw'
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hw'; simp [window] at hw'
    · simp only [upd_ne _ _ _ _ hck] at hw' ⊢
      have hne := h.window_other k hin c hck hw'
      have hlc := (h.cpu c).lRange (by unfold window at hw'; omega)
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      rw [countEnr_skip (by omega) (by rw [hfound]; exact Ne.symm hne)]
      exact h.cntPend c hw'

/-- pc 74: the wake CAS. The thread is BLOCKED, so it becomes WAKING. -/
theorem Inv.wakeCas (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 74) : Inv (step prog s k v) := by
  have hk := h.cpu k; have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hbl : s.g "state" ((s.cpu k).l "t") = BLOCKED := hk.wakeBlocked hp
  have hcl : s.g "onts" ((s.cpu k).l "t") = 0 := hk.cleared hp
  have hl1 : 1 ≤ (s.cpu k).l "l" := hk.lRange (by omega)
  obtain ⟨ct, hct, hsp⟩ := h.wakerSpin k hp
  have hidct := h.ids ct
  have hctk : ct ≠ k := by intro e; subst e; exact hns hsp
  step_simp hp prog_eq with [ownerOf, waitersOf, stateOf, ontsOf, curOf, blkOf, lkNext, lkOwner]
  simp only [hbl, BLOCKED, ite_true]
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_ ?_ ?_ ?_ ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; cpuok_closer hp
    · simp only [upd_ne _ _ _ _ hck]
      by_cases hcct : c = ct
      · subst hcct
        have hc := h.cpu c
        have e : (s.cpu c).id + 1 = (s.cpu k).l "t" := by rw [hidct]; exact hct
        refine { hc with
          running := fun hh => by exfalso; unfold spinning away at *; omega
          off := fun hh => by exfalso; unfold spinning away at *; omega
          blocked35 := fun hh => by exfalso; unfold spinning at hsp; omega
          ontsClean := fun hh => by exfalso; unfold spinning at hsp; omega
          ontsEnr := fun hh => by exfalso; unfold spinning enrolled at *; omega
          spin := fun _ => Or.inr ⟨by rw [e]; simpa [Store.set_def] using hcl, Or.inl (by simp [Store.set_def, e, WAKING])⟩
          st2 := fun hh h2 => by simp [Store.set_def, e, WAKING]
          woken := fun hh => by exfalso; unfold spinning at hsp; omega
          holdS := fun hh => by exfalso; unfold holds spinning at *; omega
          flagSet := fun hh => by exfalso; unfold flagPinned spinning at *; omega
          cntOK := fun hh => by exfalso; unfold spinning at hsp; omega
          cntNone := fun hh => by exfalso; unfold spinning at hsp; omega
          cntPos := fun hh => by exfalso; unfold spinning at hsp; omega
          mFound := fun hh _ => by exfalso; unfold spinning at hsp; omega
          found := fun hh => by exfalso; unfold spinning at hsp; omega
          cntAfter := fun hh => by exfalso; unfold spinning at hsp; omega
          cleared := fun hh => by exfalso; unfold spinning at hsp; omega
          wakeBlocked := fun hh => by exfalso; unfold spinning at hsp; omega
          moreOK := fun hh _ => by exfalso; unfold spinning at hsp; omega
          moreNone := fun hh => by exfalso; unfold spinning at hsp; omega
          cur := fun hh => by simpa [Store.set_def] using hc.cur hh }
      · refine CpuOK.congr (by simp [Store.set_def]) ?_ (fun τ e => absurd (by simp [Store.set_def]) e)
          (fun l e => absurd (by simp [Store.set_def]) e) (fun l e => absurd (by simp [Store.set_def]) e)
          (fun l e => absurd (by simp [Store.set_def]) e) (h.cpu c)
        intro τ e
        obtain ⟨-, hτ⟩ := set_ne_index e
        subst hτ
        refine ⟨fun e2 => hcct (Fin.ext (by rw [h.ids c] at e2; omega)), fun ⟨hwk, ht⟩ => hck (h.wakerU c k hwk hp ht.symm)⟩
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · -- wakerU: k leaves 74
    intro c c'' h1 h2 h3
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · exfalso; subst hck; simp [upd_apply] at h1
    · exfalso; subst hck'; simp [upd_apply] at h2
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2 h3; exact h.wakerU c c'' h1 h2 h3
  · -- spinBlocked: the woken thread is WAKING; the others keep their wakers
    intro c hsp' h1 h2
    by_cases hcct : c = ct
    · exfalso; subst hcct
      have e : c.val + 1 = (s.cpu k).l "t" := hct
      simp [Store.set_def, e, WAKING, BLOCKED] at h2
    · have hck : c ≠ k := by intro e; subst e; simp [upd_apply, spinning] at hsp' <;> omega
      simp only [upd_ne _ _ _ _ hck] at hsp'
      have hne : c.val + 1 ≠ (s.cpu k).l "t" := fun e => hcct (Fin.ext (by omega))
      have h1' : s.g "onts" (c.val + 1) = 0 := by simpa [Store.set_def] using h1
      have h2' : s.g "state" (c.val + 1) = BLOCKED := by simpa [Store.set_def, hne] using h2
      obtain ⟨c'', h3, h4⟩ := h.spinBlocked c hsp' h1' h2'
      have hc'k : c'' ≠ k := by intro e; subst e; exact hne (by rw [← h4])
      exact ⟨c'', by simp [upd_apply, hc'k, h3], by simp [upd_apply, hc'k, h4]⟩
  · intro c h1
    have hck : c ≠ k := by intro e; subst e; simp [upd_apply] at h1
    simp only [upd_ne _ _ _ _ hck] at h1 ⊢
    obtain ⟨c', e, hsp'⟩ := h.wakerSpin c h1
    have hc'k : c' ≠ k := by intro e2; subst e2; exact hns hsp'
    exact ⟨c', e, by simp [upd_apply, hc'k, hsp']⟩
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    simpa [Store.set_def] using h.flagCovers τ hτ'

/-- pc 77: the waker clears the flag, the count being zero: nobody is
enrolled on `l`. -/
theorem Inv.clearFlag (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 77) : Inv (step prog s k v) := by
  k_start hp
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hnw : ¬ window (s.cpu k) := by unfold window; omega
  have hl1 : 1 ≤ (s.cpu k).l "l" := hk.lRange (by omega)
  have hzero : s.g "nwait" ((s.cpu k).l "l") = 0 := hk.moreOK (by omega) (hk.moreNone hp)
  have hcnt0 : countEnr s.g ((s.cpu k).l "l") NTHREADS = 0 := by rw [← h.count_of k hin hnw]; exact hzero
  have hnone : ∀ t', s.g "onts" t' ≠ (s.cpu k).l "l" := by
    intro t'
    by_cases hd : t' = 0 ∨ n < t'
    · rw [h.ontsDead t' hd]; omega
    · exact countEnr_zero NTHREADS hcnt0 t' (by omega) (by omega)
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ?_
    (h.wakerU_keep k _ (by simp [hp, upd_apply]))
    (h.spinBlocked_keep k _ _ (fun c _ _ => by simp [Store.set_def]) (fun c _ _ => by simp [Store.set_def])
      (fun hs => absurd hs (by simp [spinning, hp])) (by simp [hp, upd_apply]))
    (h.wakerSpin_keep k _ (by simp [hp, upd_apply]) (fun hs _ => absurd hs hns)) ?_
    (h.cnt_keep k _ _ (fun τ => by simp [Store.set_def]) (fun l => by simp [Store.set_def])
      (by simp [window, hp, upd_apply]))
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ l e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck l e ⟨hpin, hl⟩
      obtain ⟨-, hl'⟩ := set_ne_index e
      have hin' : inCrit (s.cpu c) := by unfold inCrit flagPinned at *; omega
      exact hck (h.sameLock c k hin' hin (by rw [hl, hl']))
  · intro t ht; simpa [Store.set_def] using h.ontsDead t ht
  · intro τ hτ
    have hτ' : s.g "onts" τ ≠ 0 := by simpa [Store.set_def] using hτ
    have := hnone τ
    simpa [Store.set_def, this] using h.flagCovers τ hτ'

end Concurrency.Adaptive
