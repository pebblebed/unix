-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import threads.thread

/-!
# scheduler/loop.lean

Proof 3c: the scheduler loop as a proved program, emitted as
scheduler/loop.c (`schedule` and `sched_finish`), with contexts and
switches in the model (model/Sem.lean, `switch`, `ctxinit`).

What is modelled. Every CPU runs this program; every thread's context
runs this program too, so a thread is a continuation somewhere in it.
Per CPU, once: make the boot context the idle thread (sched_init is
trusted C: it allocates the id and prints; the model fixes idle of
CPU c as c + 1). Then forever: yield, or block (idle never blocks; a
blocker may record a sleep-queue lock in ccb.block_lock for the thread
switched to to serve), through `schedule`: preempt off, drain the wake
list, pick a RUNNABLE thread from the candidate queues (this CPU's
pinned queue, its own, and, when idle, the others' from its neighbour
on), fall back to idle when blocking with nothing to run, record
prev/next in the CCB, switch, and, as the thread switched to, publish
prev (`finish`): current := next and enqueue prev for a yield; prev :=
BLOCKED, current := 0, current := next, then serve prev's sleep-queue
lock if it held one, for a block; preempt on. A new thread's context
begins right after the switch, so its first act is that publication
(thread_start calls sched_finish).

What is abstracted, and where the rest is proved. Three calls in the
program have bodies that abstract the functions their text names;
those functions are proved in their own modules and the two meet
through the thread state word (HACKING.md, the call-refinement rule):

* `sched_pick(q)`: "choose any thread on any queue and claim it by
  CAS", with queue membership a word `inq[t] = q + 1`. The real pick
  pops the oldest RUNNABLE member at the best level and its claim
  never fails (runqueue.lean, take_is_best, claim_wins), one of the
  behaviours allowed here.
* `sched_enqueue_home(t)`: membership then RUNNABLE, which the C does
  under the home queue's lock (runqueue.lean, sched_enqueue).
* `wakelist_drain()`: "any number of threads arrive on this CPU's
  queue", each by the wake CAS, a prepared context and the enqueue.
  The real drain moves threads that another CPU woke onto this CPU's
  list (wakelist.lean, drain_pops_head); the model collapses the
  remote CAS, the push and the drain into one local arrival, so the
  in-flight window is wakelist.lean's to prove, and it does.

Inlining those bodies, so that one proof covers the queue, the list
and the loop, is the 3c item PLAN.md leaves open. The sleep-queue
serve is a `prim`: its effect is on the lock words, which this module
does not model; the lock's protocol is proved with the first adaptive
lock (PLAN.md, "Blocking across CPUs"). Here only its place in the
text is fixed: after the BLOCKED store and the current := next store,
with the slot cleared first.

Two ghost locals carry the proof, in `ghost` statements that have no
C. `self` is the thread whose context this CPU runs; it is set once in
each context and travels with it, so after a switch it is the resumed
thread's. `fresh` is 1 only in a context prepared by `ctxinit` and
not yet started, so the instruction after the switch can tell a new
thread (set `self` from the creator's `t`) from a resumed one.

What is proved (the theorems at the end):

* `context_running`: a thread whose context is on a CPU is RUNNING.
  So a RUNNABLE, WAKING or BLOCKED thread's continuation is saved,
  never live: publication is late.
* `owner_unique`: a RUNNING thread has exactly one owner: the CPU
  running its context, or the CPU that claimed it and has not yet
  switched to it, or the CPU that switched away from it and has not
  yet published it.
* `current_running`: a CPU whose current names a thread has that
  thread RUNNING.
* `preempt_one_at_switch`: the preemption count is exactly 1 on every
  CPU that is inside schedule, in particular at the switch.
* `idle_honest`: a CPU's idle thread is always RUNNING and never on a
  queue.

Assumptions beyond the model: as for threads/thread.lean (plain
stores read remotely through RMWs; the TSO port is owed); that
ctx_switch is what `switch` says (an axiom in
arch/x86_64/INVARIANTS.md); that need_resched and slice, which the
tick stub also writes, are hints no proof reads; and that schedule is
entered with the preemption count 0, or 1 holding exactly the
sleep-queue lock recorded in ccb.block_lock, since the count is stored
rather than incremented (concurrency/INVARIANTS.md, "Sleep queue").
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

/-! ## Constants and the program -/

def NCPU : Nat := 4
def NWORK : Nat := 8
def NTHREADS : Nat := NCPU + NWORK
def YIELD : Nat := 1
def BLOCK : Nat := 2
/-- Sleep-queue lock indices in the test; 0 is none. -/
def NSQ : Nat := 3
/-- The C's MAX_CPUS: CPU c's pinned queue has index MAX_CPUS + c. -/
def MAXCPUS : Nat := 8
/-- The C's SLICE_TICKS. -/
def SLICE : Nat := 5

-- Named constants, so the C reads as C; the proofs see the values.

def cYIELD : Expr := .sym "SCHED_YIELD" YIELD
def cBLOCKED : Expr := .sym "THREAD_BLOCKED" BLOCKED
def cSLICE : Expr := .sym "SLICE_TICKS" SLICE
def cMAXCPUS : Expr := .sym "MAX_CPUS" MAXCPUS

def stateOf (t : Expr) : Ref := Ref.at "state" t
def inqOf (t : Expr) : Ref := Ref.at "inq" t
def curOf (c : Expr) : Ref := Ref.at "current" c
def pcntOf (c : Expr) : Ref := Ref.at "pcount" c
def prevOf (c : Expr) : Ref := Ref.at "prev" c
def pstOf (c : Expr) : Ref := Ref.at "prevst" c
def nextOf (c : Expr) : Ref := Ref.at "next" c
def idleOf (c : Expr) : Ref := Ref.at "idle" c
/-- No thread (threads/thread.h, THREAD_NONE): nothing picked, a CPU
with no current thread. -/
def cNONE : Expr := .sym "THREAD_NONE" 0
def nrsOf (c : Expr) : Ref := Ref.at "need_resched" c
def sliceOf (c : Expr) : Ref := Ref.at "slice" c
def blkOf (c : Expr) : Ref := Ref.at "blk" c
def online : Ref := Ref.scalar "online"

/-- `sched_enqueue_home(t)`, abstracted: membership on this CPU's
queue, then RUNNABLE. The C does this under the home queue's lock
(scheduler/runqueue.lean). -/
def enqueue (t q : String) : Stmt :=
  .seq (.store (inqOf (.var t)) (.add (.var q) (.lit 1)))
       (.store (stateOf (.var t)) (.lit RUNNABLE))

/-- The once-per-CPU prologue: the boot context becomes idle. Not
emitted (sched_init). -/
def initCpu : Stmt :=
  .seq (.assign "me" .cpu)
  (.seq (.assign "self" (.add .cpu (.lit 1)))
  (.seq (.assign "fresh" (.lit 0))
  (.seq (.store (stateOf (.var "self")) (.lit RUNNING))
  (.seq (.store (curOf (.var "me")) (.var "self"))
        (.store (idleOf (.var "me")) (.var "self"))))))

/-- One arrival: win the wake CAS, prepare the context at ENTRY with
`t` and `fresh = 1` in its locals, enqueue it here. -/
def createOne (entry : Nat) : Stmt :=
  .seq (.choose "t" (.lit NWORK))
  (.seq (.assign "t" (.add (.var "t") (.lit (NCPU + 1))))
  (.seq (.cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING))
        (.ite (.eq (.var "old") (.lit BLOCKED))
          (.seq (.ghost (.assign "fresh" (.lit 1)))
          (.seq (.ctxinit (.var "t") entry)
          (.seq (.ghost (.assign "fresh" (.lit 0)))
                (.call "sched_enqueue_home(t)" (enqueue "t" "me")))))
          .skip)))

/-- `wakelist_drain()`, abstracted: any number of arrivals. -/
def drain (entry : Nat) : Stmt :=
  .seq (.choose "more" (.lit 2))
       (.«while» (.eq (.var "more") (.lit 1))
         (.seq (createOne entry) (.choose "more" (.lit 2))))

/-- `sched_pick(q)`, abstracted: choose a queue and a thread; if the
thread is on that queue, claim it. `next` is the claimed thread or 0.
The queue chosen here is `pq`, any queue; the C's `q` is the
candidate the loop in `select` names. -/
def pick : Stmt :=
  .seq (.assign "next" cNONE)
  (.seq (.choose "t" (.lit NTHREADS))
  (.seq (.assign "t" (.add (.var "t") (.lit 1)))
  (.seq (.choose "pq" (.lit NCPU))
  (.seq (.load "mem" (inqOf (.var "t")))
        (.ite (.eq (.var "mem") (.add (.var "pq") (.lit 1)))
          (.seq (.cas "old" (stateOf (.var "t")) (.lit RUNNABLE) (.lit RUNNING))
                (.ite (.eq (.var "old") (.lit RUNNABLE))
                  (.seq (.store (inqOf (.var "t")) (.lit 0)) (.assign "next" (.var "t")))
                  .skip))
          .skip)))))

/-- The selection: round 0 is this CPU's pinned queue, round 1 its
stealable queue, and, only when idle, rounds 2.. the other CPUs'
stealable queues from the neighbour on. One pick per round until one
yields. -/
def select : Stmt :=
  .seq (.call "nc = smp_online()" (.load "nc" online))
  (.seq (.assign "lim" (.lit 2))
  (.seq (.ite (.eq (.var "cur") (.var "idl")) (.assign "lim" (.add (.var "nc") (.lit 1))) .skip)
  (.seq (.assign "next" cNONE)
  (.seq (.assign "q" (.add (.var "me") cMAXCPUS))
  (.seq (.assign "off" (.lit 1))
  (.seq (.assign "rnd" (.lit 0))
        (.«while» (.lt (.var "rnd") (.var "lim"))
          (.seq (.ite (.eq (.var "next") cNONE) (.call "next = sched_pick(q)" pick) .skip)
          (.seq (.assign "rnd" (.add (.var "rnd") (.lit 1)))
                (.ite (.eq (.var "rnd") (.lit 1))
                  (.assign "q" (.var "me"))
                  (.seq (.assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")))
                        (.assign "off" (.add (.var "off") (.lit 1))))))))))))))

/-- `sched_finish()`: as the thread switched to, publish prev. -/
def finish : Stmt :=
  .seq (.ghost (.ite (.eq (.var "fresh") (.lit 1))
          (.seq (.assign "self" (.var "t")) (.assign "fresh" (.lit 0))) .skip))
  (.seq (.assign "me" .cpu)
  (.seq (.load "p" (prevOf (.var "me")))
  (.seq (.load "pst" (pstOf (.var "me")))
  (.seq (.load "n" (nextOf (.var "me")))
  (.seq (.load "idl" (idleOf (.var "me")))
  (.seq (.ite (.eq (.var "p") (.var "idl"))
          (.store (curOf (.var "me")) (.var "n"))
          (.ite (.eq (.var "pst") cYIELD)
            (.seq (.store (curOf (.var "me")) (.var "n"))
                  (.call "sched_enqueue_home(p)" (enqueue "p" "me")))
            (.seq (.store (curOf (.var "me")) cNONE)
            (.seq (.store (stateOf (.var "p")) cBLOCKED)
            (.seq (.store (curOf (.var "me")) (.var "n"))
            (.seq (.load "lk" (blkOf (.var "me")))
                  (.ite (.ne (.var "lk") (.lit 0))
                    (.seq (.store (blkOf (.var "me")) (.lit 0)) (.prim "sq_serve"))
                    .skip)))))))
        (.store (pcntOf (.var "me")) (.lit 0))))))))

/-- `schedule(st)`: preempt off, drain, select, decide, switch, finish. -/
def schedule (entry : Nat) : Stmt :=
  .seq (.assign "me" .cpu)
  (.seq (.store (pcntOf (.var "me")) (.lit 1))
  (.seq (.load "cur" (curOf (.var "me")))
  (.seq (.load "idl" (idleOf (.var "me")))
  (.seq (.call "wakelist_drain()" (drain entry))
  (.seq select
  (.seq (.ite (.eq (.var "next") cNONE)
          (.seq (.assign "keep" (.lit 0))
          (.seq (.ite (.eq (.var "cur") (.var "idl")) (.assign "keep" (.lit 1)) .skip)
          (.seq (.ite (.eq (.var "st") cYIELD) (.assign "keep" (.lit 1)) .skip)
                (.ite (.eq (.var "keep") (.lit 1))
                  (.seq (.store (nrsOf (.var "me")) (.lit 0))
                  (.seq (.store (sliceOf (.var "me")) cSLICE)
                  (.seq (.store (pcntOf (.var "me")) (.lit 0)) (.assign "dosw" (.lit 0)))))
                  (.seq (.assign "next" (.var "idl")) (.assign "dosw" (.lit 1)))))))
          (.assign "dosw" (.lit 1)))
        (.ite (.eq (.var "dosw") (.lit 1))
          (.seq (.store (prevOf (.var "me")) (.var "cur"))
          (.seq (.store (pstOf (.var "me")) (.var "st"))
          (.seq (.store (nextOf (.var "me")) (.var "next"))
          (.seq (.store (nrsOf (.var "me")) (.lit 0))
          (.seq (.store (sliceOf (.var "me")) cSLICE)
          (.seq (.switch (.var "cur") (.var "next"))
                (.call "sched_finish()" finish)))))))
          .skip)))))))

/-- The body of the forever loop: pick yield or block (idle never
blocks; a blocker may record a sleep-queue lock), then schedule. -/
def body (entry : Nat) : Stmt :=
  .seq (.choose "op" (.lit 2))
  (.seq (.assign "st" (.lit YIELD))
  (.seq (.ite (.eq (.var "op") (.lit 1))
          (.seq (.load "idl" (idleOf .cpu))
                (.ite (.eq (.var "self") (.var "idl")) .skip
                  (.seq (.assign "st" (.lit BLOCK))
                  (.seq (.choose "sq" (.lit NSQ))
                        (.store (blkOf .cpu) (.var "sq"))))))
          .skip)
        (schedule entry)))


/-- ENTRY: the pc of the instruction after the switch, where a new
context begins. Fixed by `prog_eq` below. -/
def ENTRY : Nat := 91

def test : Stmt := .seq initCpu (.«while» .tt (body ENTRY))
def prog : List Instr := compile test 0

theorem prog_length : prog.length = 119 := by decide

theorem prog_eq : prog =
    [
      .assign "me" .cpu,   -- 0
      .assign "self" (.add .cpu (.lit 1)),   -- 1
      .assign "fresh" (.lit 0),   -- 2
      .store (Ref.at "state" (.var "self")) (.lit 1),   -- 3
      .store (Ref.at "current" (.var "me")) (.var "self"),   -- 4
      .store (Ref.at "idle" (.var "me")) (.var "self"),   -- 5
      .br .tt 119,   -- 6
      .choose "op" (.lit 2),   -- 7
      .assign "st" (.lit 1),   -- 8
      .br (.eq (.var "op") (.lit 1)) 17,   -- 9
      .load "idl" (Ref.at "idle" .cpu),   -- 10
      .br (.eq (.var "self") (.var "idl")) 13,   -- 11
      .jmp 16,   -- 12
      .assign "st" (.lit 2),   -- 13
      .choose "sq" (.lit 3),   -- 14
      .store (Ref.at "blk" .cpu) (.var "sq"),   -- 15
      .jmp 17,   -- 16
      .assign "me" .cpu,   -- 17
      .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 18
      .load "cur" (Ref.at "current" (.var "me")),   -- 19
      .load "idl" (Ref.at "idle" (.var "me")),   -- 20
      .choose "more" (.lit 2),   -- 21
      .br (.eq (.var "more") (.lit 1)) 35,   -- 22
      .choose "t" (.lit 8),   -- 23
      .assign "t" (.add (.var "t") (.lit 5)),   -- 24
      .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 25
      .br (.eq (.var "old") (.lit 0)) 33,   -- 26
      .assign "fresh" (.lit 1),   -- 27
      .ctxinit (.var "t") 91,   -- 28
      .assign "fresh" (.lit 0),   -- 29
      .store (Ref.at "inq" (.var "t")) (.add (.var "me") (.lit 1)),   -- 30
      .store (Ref.at "state" (.var "t")) (.lit 2),   -- 31
      .jmp 33,   -- 32
      .choose "more" (.lit 2),   -- 33
      .jmp 22,   -- 34
      .load "nc" (Ref.scalar "online"),   -- 35
      .assign "lim" (.lit 2),   -- 36
      .br (.eq (.var "cur") (.var "idl")) 40,   -- 37
      .assign "lim" (.add (.var "nc") (.lit 1)),   -- 38
      .jmp 40,   -- 39
      .assign "next" (.sym "THREAD_NONE" 0),   -- 40
      .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 41
      .assign "off" (.lit 1),   -- 42
      .assign "rnd" (.lit 0),   -- 43
      .br (.lt (.var "rnd") (.var "lim")) 66,   -- 44
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 59,   -- 45
      .assign "next" (.sym "THREAD_NONE" 0),   -- 46
      .choose "t" (.lit 12),   -- 47
      .assign "t" (.add (.var "t") (.lit 1)),   -- 48
      .choose "pq" (.lit 4),   -- 49
      .load "mem" (Ref.at "inq" (.var "t")),   -- 50
      .br (.eq (.var "mem") (.add (.var "pq") (.lit 1))) 58,   -- 51
      .cas "old" (Ref.at "state" (.var "t")) (.lit 2) (.lit 1),   -- 52
      .br (.eq (.var "old") (.lit 2)) 57,   -- 53
      .store (Ref.at "inq" (.var "t")) (.lit 0),   -- 54
      .assign "next" (.var "t"),   -- 55
      .jmp 57,   -- 56
      .jmp 58,   -- 57
      .jmp 59,   -- 58
      .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 59
      .br (.eq (.var "rnd") (.lit 1)) 63,   -- 60
      .assign "q" (.var "me"),   -- 61
      .jmp 65,   -- 62
      .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 63
      .assign "off" (.add (.var "off") (.lit 1)),   -- 64
      .jmp 44,   -- 65
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 83,   -- 66
      .assign "keep" (.lit 0),   -- 67
      .br (.eq (.var "cur") (.var "idl")) 71,   -- 68
      .assign "keep" (.lit 1),   -- 69
      .jmp 71,   -- 70
      .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 74,   -- 71
      .assign "keep" (.lit 1),   -- 72
      .jmp 74,   -- 73
      .br (.eq (.var "keep") (.lit 1)) 80,   -- 74
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 75
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 76
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 77
      .assign "dosw" (.lit 0),   -- 78
      .jmp 82,   -- 79
      .assign "next" (.var "idl"),   -- 80
      .assign "dosw" (.lit 1),   -- 81
      .jmp 84,   -- 82
      .assign "dosw" (.lit 1),   -- 83
      .br (.eq (.var "dosw") (.lit 1)) 118,   -- 84
      .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 85
      .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 86
      .store (Ref.at "next" (.var "me")) (.var "next"),   -- 87
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 88
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 89
      .switch (.var "cur") (.var "next"),   -- 90
      .br (.eq (.var "fresh") (.lit 1)) 95,   -- 91
      .assign "self" (.var "t"),   -- 92
      .assign "fresh" (.lit 0),   -- 93
      .jmp 95,   -- 94
      .assign "me" .cpu,   -- 95
      .load "p" (Ref.at "prev" (.var "me")),   -- 96
      .load "pst" (Ref.at "prevst" (.var "me")),   -- 97
      .load "n" (Ref.at "next" (.var "me")),   -- 98
      .load "idl" (Ref.at "idle" (.var "me")),   -- 99
      .br (.eq (.var "p") (.var "idl")) 103,   -- 100
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 101
      .jmp 116,   -- 102
      .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 108,   -- 103
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 104
      .store (Ref.at "inq" (.var "p")) (.add (.var "me") (.lit 1)),   -- 105
      .store (Ref.at "state" (.var "p")) (.lit 2),   -- 106
      .jmp 116,   -- 107
      .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 108
      .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 109
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 110
      .load "lk" (Ref.at "blk" (.var "me")),   -- 111
      .br (.ne (.var "lk") (.lit 0)) 116,   -- 112
      .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 113
      .prim "sq_serve",   -- 114
      .jmp 116,   -- 115
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 116
      .jmp 118,   -- 117
      .jmp 6   -- 118
    ] := by
  decide


/-- The pcs this file names. Checked against `prog`, so a change to
the program that moves them fails here, not in a proof. -/
theorem prog_landmarks :
    prog[3]? = some (.store (stateOf (.var "self")) (.lit RUNNING)) ∧
    prog[18]? = some (.store (pcntOf (.var "me")) (.lit 1)) ∧
    prog[25]? = some (.cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING)) ∧
    prog[28]? = some (.ctxinit (.var "t") ENTRY) ∧
    prog[31]? = some (.store (stateOf (.var "t")) (.lit RUNNABLE)) ∧
    prog[52]? = some (.cas "old" (stateOf (.var "t")) (.lit RUNNABLE) (.lit RUNNING)) ∧
    prog[54]? = some (.store (inqOf (.var "t")) (.lit 0)) ∧
    prog[90]? = some (.switch (.var "cur") (.var "next")) ∧
    prog[91]? = some (.br (.eq (.var "fresh") (.lit 1)) 95) ∧
    prog[106]? = some (.store (stateOf (.var "p")) (.lit RUNNABLE)) ∧
    prog[109]? = some (.store (stateOf (.var "p")) cBLOCKED) ∧
    prog[114]? = some (.prim "sq_serve") ∧
    prog[116]? = some (.store (pcntOf (.var "me")) (.lit 0)) ∧
    prog[118]? = some (.jmp 6) := by
  decide

/-! ## The invariant

Written over a CPU `c` (its pc and locals) and the store `g`. "worker"
means a thread id above the idle ids. -/

def isWorker (τ : Nat) : Prop := NCPU < τ

/-- The thread whose context CPU `c` runs. In a fresh context at pc 91
or 92 the ghost `self` is still the creator's; the thread is `t`. -/
def run (c : Cpu) : Nat :=
  if (c.pc = 91 ∨ c.pc = 92) ∧ c.l "fresh" = 1 then c.l "t" else c.l "self"

/-- `c` is creating `τ`: from winning the wake CAS to the RUNNABLE store. -/
def creating (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 26 ∧ c.l "old" = BLOCKED) ∨ (27 ≤ c.pc ∧ c.pc ≤ 31))

/-- `c` has claimed `τ` and not yet switched to it. -/
def picked (c : Cpu) (τ : Nat) : Prop :=
  (c.l "t" = τ ∧ ((c.pc = 53 ∧ c.l "old" = RUNNABLE) ∨ c.pc = 54 ∨ c.pc = 55)) ∨
  (c.l "next" = τ ∧ 41 ≤ c.pc ∧ c.pc ≤ 90)

/-- `c` switched away from `τ` and has not yet published it. -/
def switched (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  g "prev" c.id = τ ∧ 91 ≤ c.pc ∧ c.pc ≤ 109 ∧ c.pc ≠ 107

/-- The three ways a CPU can own a RUNNING worker. -/
def owns (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  run c = τ ∨ picked c τ ∨ switched g c τ

/-- `τ`'s queue membership is set while `τ` is not RUNNABLE: the
creator between its two stores, the yielder between its two stores,
the claimer before it clears the word. -/
def inqWindow (c : Cpu) (τ : Nat) : Prop :=
  (c.l "t" = τ ∧ (c.pc = 31 ∨ c.pc = 54 ∨ (c.pc = 53 ∧ c.l "old" = RUNNABLE))) ∨
  (c.l "p" = τ ∧ c.pc = 106)

/-- A saved context that can be switched to: resumes at ENTRY, and
knows its thread, either as `self` or, fresh, as the creator's `t`. -/
def prepared (cx : Ctxt) (τ : Nat) : Prop :=
  cx.pc = ENTRY ∧
  ((cx.l "fresh" = 1 ∧ cx.l "t" = τ) ∨ (cx.l "fresh" = 0 ∧ cx.l "self" = τ)) ∧
  (cx.l "dosw" = 0 ∨ cx.l "dosw" = 1)

/-- The per-CPU clauses: what this CPU's locals and its slots in the
CCB say at each pc. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  /-- me is the CPU index whenever it is used: set at init, at the top
  of schedule, and again after the switch. -/
  me : ((1 ≤ c.pc ∧ c.pc ≤ 90) ∨ 96 ≤ c.pc) → c.l "me" = c.id
  /-- During init, self is this CPU's idle; before that, the zero it started with. -/
  initSelf : (2 ≤ c.pc ∧ c.pc ≤ 5) → c.l "self" = c.id + 1
  self0 : c.pc ≤ 1 → c.l "self" = 0
  /-- The idle slot and the idle thread. -/
  idleSlot : 6 ≤ c.pc → g "idle" c.id = c.id + 1
  idleRun  : 4 ≤ c.pc → g "state" (c.id + 1) = RUNNING
  runKind  : 2 ≤ c.pc → (run c = c.id + 1 ∨ isWorker (run c))
  runState : 4 ≤ c.pc → g "state" (run c) = RUNNING
  /-- fresh is 1 exactly while preparing, or in a not-yet-started context. -/
  fresh0 : ¬ (c.pc = 28 ∨ c.pc = 29 ∨ c.pc = 91 ∨ c.pc = 92 ∨ c.pc = 93) → c.l "fresh" = 0
  fresh1 : (c.pc = 28 ∨ c.pc = 29 ∨ c.pc = 92 ∨ c.pc = 93) → c.l "fresh" = 1
  fresh01 : c.l "fresh" = 0 ∨ c.l "fresh" = 1
  /-- The current slot. -/
  cur0    : c.pc ≤ 4 → g "current" c.id = 0
  curRun  : ((5 ≤ c.pc ∧ c.pc ≤ 90) ∨ c.pc = 118) → g "current" c.id = run c
  curPrev : ((91 ≤ c.pc ∧ c.pc ≤ 101) ∨ c.pc = 103 ∨ c.pc = 104 ∨ c.pc = 108) →
              g "current" c.id = g "prev" c.id
  curNext : (c.pc = 102 ∨ (105 ≤ c.pc ∧ c.pc ≤ 107) ∨ (111 ≤ c.pc ∧ c.pc ≤ 117)) →
              g "current" c.id = g "next" c.id
  curZero : (c.pc = 109 ∨ c.pc = 110) → g "current" c.id = 0
  /-- After the switch the live thread is the recorded next. -/
  runNext : (91 ≤ c.pc ∧ c.pc ≤ 117) → run c = g "next" c.id
  /-- prev, once stored, is the thread switched from: this idle or a worker. -/
  prevKind : (86 ≤ c.pc ∧ c.pc ≤ 117) → (g "prev" c.id = c.id + 1 ∨ isWorker (g "prev" c.id))
  prevIdle : (c.pc = 101 ∨ c.pc = 102) → g "prev" c.id = c.id + 1
  /-- cur is the live thread from its load to the switch. -/
  curLocal : (20 ≤ c.pc ∧ c.pc ≤ 90) → c.l "cur" = run c
  nextSlot : (88 ≤ c.pc ∧ c.pc ≤ 90) → g "next" c.id = c.l "next"
  /-- next is 0 inside a pick before its claim, and in the decision
  until idle is chosen. -/
  next0 : ((46 ≤ c.pc ∧ c.pc ≤ 55) ∨ (67 ≤ c.pc ∧ c.pc ≤ 80) ∨
           ((c.pc = 82 ∨ c.pc = 84) ∧ c.l "dosw" = 0)) → c.l "next" = 0
  nextNZ : (c.pc = 81 ∨ c.pc = 83 ∨ (85 ≤ c.pc ∧ c.pc ≤ 90) ∨
            ((c.pc = 82 ∨ c.pc = 84) ∧ c.l "dosw" = 1)) → c.l "next" ≠ 0
  /-- t is a worker where it matters: after the arrival's offset, and
  after the membership check (idle ids are never members). -/
  tWorkerC : (25 ≤ c.pc ∧ c.pc ≤ 32) → isWorker (c.l "t")
  tWorkerP : (52 ≤ c.pc ∧ c.pc ≤ 55) → isWorker (c.l "t")
  memWorker : c.pc = 51 → (c.l "mem" ≠ 0 → isWorker (c.l "t"))
  /-- A just-claimed thread is not the one running here (it was
  RUNNABLE while this one was RUNNING). -/
  tNeRun : ((c.pc = 53 ∧ c.l "old" = RUNNABLE) ∨ c.pc = 54 ∨ c.pc = 55) → c.l "t" ≠ run c
  nextNeCur : (41 ≤ c.pc ∧ c.pc ≤ 90) → (c.l "next" = 0 ∨ c.l "next" ≠ c.l "cur")
  keepCur : (71 ≤ c.pc ∧ c.pc ≤ 80) → (c.l "keep" = 1 ∨ c.l "cur" ≠ c.l "idl")
  prevNeNext : (88 ≤ c.pc ∧ c.pc ≤ 117) → g "prev" c.id ≠ g "next" c.id
  /-- Between the arrival's two stores the new thread is a member here. -/
  inqSetC : c.pc = 31 → g "inq" (c.l "t") = c.id + 1
  /-- Between the yielder's two stores prev is a member here. -/
  inqSetY : c.pc = 106 → g "inq" (c.l "p") = c.id + 1
  pcMax : c.pc ≤ 118
  prevSlot : (86 ≤ c.pc ∧ c.pc ≤ 90) → g "prev" c.id = c.l "cur"
  dosw0 : c.pc = 79 → c.l "dosw" = 0
  dosw01 : c.l "dosw" = 0 ∨ c.l "dosw" = 1
  keep1 : (c.pc = 70 ∨ c.pc = 73) → c.l "keep" = 1
  keep55 : (c.pc = 80 ∨ c.pc = 81) → c.l "keep" ≠ 1
  dosw1 : (85 ≤ c.pc ∧ c.pc ≤ 90) → c.l "dosw" = 1
  /-- The preemption count through schedule. -/
  pcnt : g "pcount" c.id = 1 ↔
           ((19 ≤ c.pc ∧ c.pc ≤ 77) ∨ c.pc = 80 ∨ c.pc = 81 ∨ c.pc = 83 ∨
            ((c.pc = 82 ∨ c.pc = 84) ∧ c.l "dosw" = 1) ∨ (85 ≤ c.pc ∧ c.pc ≤ 116))
  pcnt01 : g "pcount" c.id = 0 ∨ g "pcount" c.id = 1
  /-- The finish's loaded copies. -/
  pLoc   : (97 ≤ c.pc ∧ c.pc ≤ 117) → c.l "p" = g "prev" c.id
  pstLoc : (98 ≤ c.pc ∧ c.pc ≤ 117) → c.l "pst" = g "prevst" c.id
  nLoc   : (99 ≤ c.pc ∧ c.pc ≤ 117) → c.l "n" = g "next" c.id
  idlLoc : (100 ≤ c.pc ∧ c.pc ≤ 117) → c.l "idl" = g "idle" c.id
  idlLoc2 : (21 ≤ c.pc ∧ c.pc ≤ 90) → c.l "idl" = g "idle" c.id
  /-- On the publishing paths prev is a worker. -/
  prevWorker : (103 ≤ c.pc ∧ c.pc ≤ 115) → isWorker (g "prev" c.id)
  /-- next, once chosen, is a worker or this CPU's idle. -/
  nextKind  : (41 ≤ c.pc ∧ c.pc ≤ 90) → (c.l "next" = 0 ∨ c.l "next" = c.id + 1 ∨ isWorker (c.l "next"))
  nextKindG : (91 ≤ c.pc ∧ c.pc ≤ 117) → (g "next" c.id = c.id + 1 ∨ isWorker (g "next" c.id))

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  cpu   : ∀ c, CpuOK s.g (s.cpu c)
  -- idle threads are never on a queue
  inqIdle : ∀ τ, τ ≤ NCPU → s.g "inq" τ = 0
  -- a RUNNING worker has exactly one owner
  ownS  : ∀ c τ, isWorker τ → owns s.g (s.cpu c) τ → s.g "state" τ = RUNNING
  runO  : ∀ τ, isWorker τ → s.g "state" τ = RUNNING → ∃ c, owns s.g (s.cpu c) τ
  ownU  : ∀ c c' τ, isWorker τ → owns s.g (s.cpu c) τ → owns s.g (s.cpu c') τ → c = c'
  -- a WAKING worker has exactly one creator
  crS   : ∀ c τ, creating (s.cpu c) τ → s.g "state" τ = WAKING
  wakO  : ∀ τ, isWorker τ → s.g "state" τ = WAKING → ∃ c, creating (s.cpu c) τ
  crU   : ∀ c c' τ, creating (s.cpu c) τ → creating (s.cpu c') τ → c = c'
  -- queue membership
  inqS  : ∀ τ, isWorker τ → s.g "inq" τ ≠ 0 →
            s.g "state" τ = RUNNABLE ∨ ∃ c, inqWindow (s.cpu c) τ
  runnableInq : ∀ τ, isWorker τ → s.g "state" τ = RUNNABLE → s.g "inq" τ ≠ 0
  -- only idle ids below NCPU+1 and workers exist as live threads;
  -- a live or claimable thread has a prepared context
  prep  : ∀ τ, isWorker τ → (s.g "state" τ = RUNNING ∨ s.g "state" τ = RUNNABLE) →
            prepared (s.ctx τ) τ
  -- a context prepared by the creator, until it is published
  ctxC : ∀ c, (29 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 31) →
           prepared (s.ctx ((s.cpu c).l "t")) ((s.cpu c).l "t")
  prepIdle : ∀ c : Fin n, 2 ≤ (s.cpu c).pc →
               run (s.cpu c) = c.val + 1 ∨ prepared (s.ctx (c.val + 1)) (c.val + 1)
  -- an idle thread lives only on its own CPU
  idleHome : ∀ c c' : Fin n, run (s.cpu c) = c'.val + 1 → c = c'
  -- every CPU index is an idle id below the workers
  small : n ≤ NCPU

variable {n : Nat} {s : Sys n}

/-! ## What the invariant yields -/

theorem Inv.context_running (h : Inv s) (c : Fin n) (hpc : 4 ≤ (s.cpu c).pc) :
    s.g "state" (run (s.cpu c)) = RUNNING :=
  (h.cpu c).runState hpc

theorem Inv.owner_unique (h : Inv s) (c c' : Fin n) (τ : Nat) (hw : isWorker τ)
    (h1 : owns s.g (s.cpu c) τ) (h2 : owns s.g (s.cpu c') τ) : c = c' :=
  h.ownU c c' τ hw h1 h2

theorem Inv.current_running (h : Inv s) (c : Fin n)
    (hne : s.g "current" c.val ≠ 0) : s.g "state" (s.g "current" c.val) = RUNNING := by
  have hc := h.cpu c
  rw [← h.ids c] at hne ⊢
  by_cases h4 : (s.cpu c).pc ≤ 4
  · exact absurd (hc.cur0 h4) hne
  by_cases h90 : (s.cpu c).pc ≤ 90
  · rw [hc.curRun (Or.inl ⟨by omega, h90⟩)]; exact hc.runState (by omega)
  by_cases hprev : (91 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 101) ∨ (s.cpu c).pc = 103 ∨
                   (s.cpu c).pc = 104 ∨ (s.cpu c).pc = 108
  · rw [hc.curPrev hprev]
    -- prev is still owned by this CPU (switched) and hence RUNNING, unless it is idle
    by_cases hw : isWorker (s.g "prev" (s.cpu c).id)
    · refine h.ownS c (s.g "prev" (s.cpu c).id) hw ?_
      unfold owns switched; exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩)
    · -- prev is not a worker: it is this CPU's idle, which is RUNNING
      rcases hc.prevKind ⟨by omega, by omega⟩ with e | e
      · rw [e]; exact hc.idleRun (by omega)
      · exact absurd e hw
  by_cases hnext : (s.cpu c).pc = 102 ∨ (105 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 107) ∨
                   (111 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 117)
  · rw [hc.curNext hnext, ← hc.runNext (by omega)]; exact hc.runState (by omega)
  by_cases h118 : (s.cpu c).pc = 118
  · rw [hc.curRun (Or.inr h118)]; exact hc.runState (by omega)
  · have := hc.pcMax; exact absurd (hc.curZero (by omega)) hne

theorem Inv.preempt_one_at_switch (h : Inv s) (c : Fin n) (hpc : (s.cpu c).pc = 90) :
    s.g "pcount" c.val = 1 := by
  rw [← h.ids c]
  exact (h.cpu c).pcnt.2 (by omega)

theorem Inv.idle_honest (h : Inv s) (c : Fin n) (hpc : 6 ≤ (s.cpu c).pc) :
    s.g "state" (c.val + 1) = RUNNING ∧ s.g "inq" (c.val + 1) = 0 := by
  refine ⟨?_, h.inqIdle _ (by have := h.small; omega)⟩
  have := (h.cpu c).idleRun (by omega)
  rwa [h.ids c] at this

/-! ## Initial state -/

theorem inv_init (hn : n ≤ NCPU) : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor <;> simp [init, run, isWorker, RUNNING] <;> omega
  inqIdle := fun _ _ => rfl
  ownS := fun c τ hw ho => by
    simp [init, owns, run, picked, switched, isWorker] at ho hw; omega
  runO := fun τ _ h => by simp [init, RUNNING] at h
  ownU := fun c c' τ hw ho _ => by
    simp [init, owns, run, picked, switched, isWorker] at ho hw; omega
  crS := fun c τ h => by simp [init, creating] at h
  wakO := fun τ _ h => by simp [init, WAKING] at h
  crU := fun c c' τ h _ => by simp [init, creating] at h
  inqS := fun τ _ h => by simp [init] at h
  runnableInq := fun τ _ h => by simp [init, RUNNABLE] at h
  prep := fun τ _ h => by simp [init, RUNNING, RUNNABLE] at h
  ctxC := fun c h => by simp [init] at h
  prepIdle := fun c h => by simp [init] at h
  idleHome := fun c c' h => by simp [init, run] at h
  small := hn

/-! ## Preservation: the generic step -/

/-- CpuOK reads `g` only at this CPU's own CCB slots, at `state` for its
idle and its running thread once init has stored them, and at `inq`
for its `t` at pc 31 and its `p` at pc 106. -/
theorem CpuOK.congr {g g' : Store} {c : Cpu}
    (hs : ∀ name, name ≠ "state" → name ≠ "inq" → g' name c.id = g name c.id)
    (hst1 : 4 ≤ c.pc → g' "state" (c.id + 1) = g "state" (c.id + 1))
    (hst2 : 4 ≤ c.pc → g' "state" (run c) = g "state" (run c))
    (hiq1 : c.pc = 31 → g' "inq" (c.l "t") = g "inq" (c.l "t"))
    (hiq2 : c.pc = 106 → g' "inq" (c.l "p") = g "inq" (c.l "p"))
    (h : CpuOK g c) : CpuOK g' c :=
  have hidle := hs "idle" (by decide) (by decide)
  have hcur := hs "current" (by decide) (by decide)
  have hprev := hs "prev" (by decide) (by decide)
  have hnext := hs "next" (by decide) (by decide)
  have hpc := hs "pcount" (by decide) (by decide)
  have hpst := hs "prevst" (by decide) (by decide)
  {
    me := fun hh => by first | exact h.me hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.me hh)
    initSelf := fun hh => by first | exact h.initSelf hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.initSelf hh)
    self0 := fun hh => by first | exact h.self0 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.self0 hh)
    idleSlot := fun hh => by first | exact h.idleSlot hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.idleSlot hh)
    idleRun := fun hh => by rw [hst1 (by omega)]; exact h.idleRun hh
    runKind := fun hh => by first | exact h.runKind hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.runKind hh)
    runState := fun hh => by rw [hst2 (by omega)]; exact h.runState hh
    fresh0 := fun hh => by first | exact h.fresh0 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.fresh0 hh)
    fresh1 := fun hh => by first | exact h.fresh1 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.fresh1 hh)
    fresh01 := by first | exact h.fresh01 | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.fresh01)
    cur0 := fun hh => by first | exact h.cur0 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.cur0 hh)
    curRun := fun hh => by first | exact h.curRun hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.curRun hh)
    curPrev := fun hh => by first | exact h.curPrev hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.curPrev hh)
    curNext := fun hh => by first | exact h.curNext hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.curNext hh)
    curZero := fun hh => by first | exact h.curZero hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.curZero hh)
    runNext := fun hh => by first | exact h.runNext hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.runNext hh)
    prevKind := fun hh => by first | exact h.prevKind hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.prevKind hh)
    prevIdle := fun hh => by first | exact h.prevIdle hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.prevIdle hh)
    curLocal := fun hh => by first | exact h.curLocal hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.curLocal hh)
    nextSlot := fun hh => by first | exact h.nextSlot hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.nextSlot hh)
    next0 := fun hh => by first | exact h.next0 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.next0 hh)
    nextNZ := fun hh => by first | exact h.nextNZ hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.nextNZ hh)
    tWorkerC := fun hh => by first | exact h.tWorkerC hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.tWorkerC hh)
    tWorkerP := fun hh => by first | exact h.tWorkerP hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.tWorkerP hh)
    memWorker := fun hh => by first | exact h.memWorker hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.memWorker hh)
    tNeRun := fun hh => by first | exact h.tNeRun hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.tNeRun hh)
    nextNeCur := fun hh => by first | exact h.nextNeCur hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.nextNeCur hh)
    keepCur := fun hh => by first | exact h.keepCur hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.keepCur hh)
    prevNeNext := fun hh => by first | exact h.prevNeNext hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.prevNeNext hh)
    inqSetC := fun hh => by rw [hiq1 (by omega)]; exact h.inqSetC hh
    inqSetY := fun hh => by rw [hiq2 (by omega)]; exact h.inqSetY hh
    pcMax := by first | exact h.pcMax | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.pcMax)
    prevSlot := fun hh => by first | exact h.prevSlot hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.prevSlot hh)
    dosw0 := fun hh => by first | exact h.dosw0 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.dosw0 hh)
    dosw01 := by first | exact h.dosw01 | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.dosw01)
    keep1 := fun hh => by first | exact h.keep1 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.keep1 hh)
    keep55 := fun hh => by first | exact h.keep55 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.keep55 hh)
    dosw1 := fun hh => by first | exact h.dosw1 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.dosw1 hh)
    pcnt := by first | exact h.pcnt | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.pcnt)
    pcnt01 := by first | exact h.pcnt01 | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.pcnt01)
    pLoc := fun hh => by first | exact h.pLoc hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.pLoc hh)
    pstLoc := fun hh => by first | exact h.pstLoc hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.pstLoc hh)
    nLoc := fun hh => by first | exact h.nLoc hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.nLoc hh)
    idlLoc := fun hh => by first | exact h.idlLoc hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.idlLoc hh)
    idlLoc2 := fun hh => by first | exact h.idlLoc2 hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.idlLoc2 hh)
    prevWorker := fun hh => by first | exact h.prevWorker hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.prevWorker hh)
    nextKind := fun hh => by first | exact h.nextKind hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.nextKind hh)
    nextKindG := fun hh => by first | exact h.nextKindG hh | (simp only [hidle, hcur, hprev, hnext, hpc, hpst]; exact h.nextKindG hh)
  }

/-- "No other CPU runs, is creating, or is publishing `τ0`": the three
facts the congruence lemma needs for the other CPUs, in the three
situations a special step finds `τ0` in. -/
structure NoOther (s : Sys n) (k : Fin n) (τ0 : Nat) : Prop where
  norun : ∀ c, c ≠ k → 4 ≤ (s.cpu c).pc → run (s.cpu c) ≠ τ0
  not18 : ∀ c, c ≠ k → (s.cpu c).pc = 31 → (s.cpu c).l "t" ≠ τ0
  not79 : ∀ c, c ≠ k → (s.cpu c).pc = 106 → (s.cpu c).l "p" ≠ τ0

theorem Inv.noOther_owned (h : Inv s) (k : Fin n) (τ0 : Nat) (hw : isWorker τ0)
    (ho : owns s.g (s.cpu k) τ0) : NoOther s k τ0 where
  norun := fun c hck _ e => hck (h.ownU c k τ0 hw (Or.inl e) ho)
  not18 := fun c hck hpc e => by
    have := h.crS c τ0 ⟨e, Or.inr ⟨by omega, by omega⟩⟩
    have := h.ownS k τ0 hw ho; simp [RUNNING, WAKING] at *; omega
  not79 := fun c hck hpc e => by
    have hp' := (h.cpu c).pLoc ⟨by omega, by omega⟩
    exact hck (h.ownU c k τ0 hw (Or.inr (Or.inr ⟨by rw [← hp', e], by omega, by omega, by omega⟩)) ho)

theorem Inv.noOther_creating (h : Inv s) (k : Fin n) (τ0 : Nat)
    (hc : creating (s.cpu k) τ0) : NoOther s k τ0 where
  norun := fun c _ h4 e => by
    have := (h.cpu c).runState h4; rw [e, h.crS k τ0 hc] at this; simp [RUNNING, WAKING] at this
  not18 := fun c hck hpc e => hck (h.crU c k τ0 ⟨e, Or.inr ⟨by omega, by omega⟩⟩ hc)
  not79 := fun c _ hpc e => by
    have hp' := (h.cpu c).pLoc ⟨by omega, by omega⟩
    have hw : isWorker τ0 := by
      have := (h.cpu c).prevWorker ⟨by omega, by omega⟩; rwa [← hp', e] at this
    have := h.ownS c τ0 hw (Or.inr (Or.inr ⟨by rw [← hp', e], by omega, by omega, by omega⟩))
    rw [h.crS k τ0 hc] at this; simp [RUNNING, WAKING] at this

/-- `τ0` is neither RUNNING nor WAKING: nobody owns or creates it. -/
theorem Inv.noOther_free (h : Inv s) (k : Fin n) (τ0 : Nat) (hw : isWorker τ0)
    (hs1 : s.g "state" τ0 ≠ RUNNING) (hs2 : s.g "state" τ0 ≠ WAKING) : NoOther s k τ0 where
  norun := fun c _ h4 e => by have := (h.cpu c).runState h4; rw [e] at this; exact hs1 this
  not18 := fun c _ hpc e => hs2 (h.crS c τ0 ⟨e, Or.inr ⟨by omega, by omega⟩⟩)
  not79 := fun c _ hpc e => by
    have hp' := (h.cpu c).pLoc ⟨by omega, by omega⟩
    exact hs1 (h.ownS c τ0 hw (Or.inr (Or.inr ⟨by rw [← hp', e], by omega, by omega, by omega⟩)))

/-- The other CPUs' clauses survive a change confined to worker `τ0`
and `k`'s own slots. -/
theorem Inv.othersOK (h : Inv s) (k : Fin n) (τ0 : Nat) (hw : isWorker τ0) (hno : NoOther s k τ0)
    {g' : Store}
    (hccb : ∀ name i, name ≠ "state" → name ≠ "inq" → i ≠ (s.cpu k).id → g' name i = s.g name i)
    (hstate : ∀ τ, τ ≠ τ0 → g' "state" τ = s.g "state" τ)
    (hinqG : ∀ τ, τ ≠ τ0 → g' "inq" τ = s.g "inq" τ) :
    ∀ c, c ≠ k → CpuOK g' (s.cpu c) := by
  intro c hck
  have hid' : (s.cpu c).id ≠ (s.cpu k).id := by
    intro heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)
  have hidc := h.ids c; have hsmall := h.small; have hclt := c.isLt
  refine CpuOK.congr (fun name h1 h2 => hccb name _ h1 h2 hid') ?_ ?_ ?_ ?_ (h.cpu c)
  · intro _; apply hstate; unfold isWorker NCPU at *; omega
  · intro h4; exact hstate _ (hno.norun c hck h4)
  · intro h18; exact hinqG _ (hno.not18 c hck h18)
  · intro h79; exact hinqG _ (hno.not79 c hck h79)

/-- A step by CPU `k` that may change thread `τ0`'s state, membership
and context, and `k`'s own CCB slots, and nothing else. The caller
supplies the facts about `τ0` in the new system; everything about
other threads carries over. -/
theorem Inv.change (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt) (τ0 : Nat) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hccb : ∀ name i, name ≠ "state" → name ≠ "inq" → i ≠ (s.cpu k).id → g' name i = s.g name i)
    (hstate : ∀ τ, τ ≠ τ0 → g' "state" τ = s.g "state" τ)
    (hinqG : ∀ τ, τ ≠ τ0 → g' "inq" τ = s.g "inq" τ)
    (hctx : ∀ τ, τ ≠ τ0 → ctx' τ = s.ctx τ)
    (hok : CpuOK g' c')
    (hothers : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (hown : ∀ τ, τ ≠ τ0 → isWorker τ → (owns g' c' τ ↔ owns s.g (s.cpu k) τ))
    (hcr : ∀ τ, τ ≠ τ0 → (creating c' τ ↔ creating (s.cpu k) τ))
    (hinqw : ∀ τ, τ ≠ τ0 → (inqWindow c' τ ↔ inqWindow (s.cpu k) τ))
    (hprepK : 2 ≤ c'.pc → run c' = k.val + 1 ∨ prepared (ctx' (k.val + 1)) (k.val + 1))
    (hhomeK : ∀ c2 : Fin n, run c' = c2.val + 1 → k = c2)
    -- τ0 in the new system
    (hinqIdle0 : τ0 ≤ NCPU → g' "inq" τ0 = 0)
    (hownS0 : isWorker τ0 → ∀ c, owns g' (upd s.cpu k c' c) τ0 → g' "state" τ0 = RUNNING)
    (hrunO0 : isWorker τ0 → g' "state" τ0 = RUNNING → ∃ c, owns g' (upd s.cpu k c' c) τ0)
    (hownU0 : isWorker τ0 → ∀ a b, owns g' (upd s.cpu k c' a) τ0 → owns g' (upd s.cpu k c' b) τ0 → a = b)
    (hcrS0 : ∀ c, creating (upd s.cpu k c' c) τ0 → g' "state" τ0 = WAKING)
    (hwakO0 : isWorker τ0 → g' "state" τ0 = WAKING → ∃ c, creating (upd s.cpu k c' c) τ0)
    (hcrU0 : ∀ a b, creating (upd s.cpu k c' a) τ0 → creating (upd s.cpu k c' b) τ0 → a = b)
    (hinqS0 : isWorker τ0 → g' "inq" τ0 ≠ 0 →
              g' "state" τ0 = RUNNABLE ∨ ∃ c, inqWindow (upd s.cpu k c' c) τ0)
    (hrunnableInq0 : isWorker τ0 → g' "state" τ0 = RUNNABLE → g' "inq" τ0 ≠ 0)
    (hprep0 : isWorker τ0 → (g' "state" τ0 = RUNNING ∨ g' "state" τ0 = RUNNABLE) → prepared (ctx' τ0) τ0)
    (hctxC : ∀ c, (29 ≤ (upd s.cpu k c' c).pc ∧ (upd s.cpu k c' c).pc ≤ 31) →
               prepared (ctx' ((upd s.cpu k c' c).l "t")) ((upd s.cpu k c' c).l "t"))
    (hprepIdle0 : ∀ c : Fin n, c.val + 1 = τ0 → 2 ≤ (upd s.cpu k c' c).pc →
                    run (upd s.cpu k c' c) = τ0 ∨ prepared (ctx' τ0) τ0) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := ctx' } := by
  have hid' : ∀ c, c ≠ k → (s.cpu c).id ≠ (s.cpu k).id := by
    intro c hck heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)
  have hownO : ∀ c, c ≠ k → ∀ τ, owns g' (s.cpu c) τ ↔ owns s.g (s.cpu c) τ := by
    intro c hck τ; unfold owns switched
    simp only [hccb "prev" _ (by decide) (by decide) (hid' c hck)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hctxC, ?_, ?_, h.small⟩
  · exact forall_upd (P := fun c cp => cp.id = c.val) h.ids (by rw [hid, h.ids])
  · intro c; by_cases hck : c = k
    · subst hck; simpa [upd_apply] using hok
    · simp only [upd_apply, hck, ite_false]; exact hothers c hck
  · intro τ hτ; by_cases h0 : τ = τ0
    · subst h0; exact hinqIdle0 hτ
    · simp only [hinqG τ h0]; exact h.inqIdle τ hτ
  · intro c τ hw ho; by_cases h0 : τ = τ0
    · subst h0; exact hownS0 hw c ho
    · simp only [hstate τ h0]; by_cases hck : c = k
      · subst hck; simp [upd_apply] at ho; exact h.ownS _ _ hw ((hown τ h0 hw).1 ho)
      · simp [upd_apply, hck] at ho; exact h.ownS _ _ hw ((hownO c hck τ).1 ho)
  · intro τ hw hτ; by_cases h0 : τ = τ0
    · subst h0; exact hrunO0 hw hτ
    · simp only [hstate τ h0] at hτ
      obtain ⟨c, hc⟩ := h.runO τ hw hτ
      refine ⟨c, ?_⟩; by_cases hck : c = k
      · subst hck; simp [upd_apply]; exact (hown τ h0 hw).2 hc
      · simp [upd_apply, hck]; exact (hownO c hck τ).2 hc
  · intro a b τ hw h1 h2; by_cases h0 : τ = τ0
    · subst h0; exact hownU0 hw a b h1 h2
    · by_cases hak : a = k <;> by_cases hbk : b = k
      · exact hak.trans hbk.symm
      · subst hak; simp [upd_apply, hbk] at h1 h2
        exact h.ownU _ _ τ hw ((hown τ h0 hw).1 h1) ((hownO b hbk τ).1 h2)
      · subst hbk; simp [upd_apply, hak] at h1 h2
        exact h.ownU _ _ τ hw ((hownO a hak τ).1 h1) ((hown τ h0 hw).1 h2)
      · simp [upd_apply, hak, hbk] at h1 h2
        exact h.ownU _ _ τ hw ((hownO a hak τ).1 h1) ((hownO b hbk τ).1 h2)
  · intro c τ hc; by_cases h0 : τ = τ0
    · subst h0; exact hcrS0 c hc
    · simp only [hstate τ h0]; by_cases hck : c = k
      · subst hck; simp [upd_apply] at hc; exact h.crS _ _ ((hcr τ h0).1 hc)
      · simp [upd_apply, hck] at hc; exact h.crS _ _ hc
  · intro τ hw hτ; by_cases h0 : τ = τ0
    · subst h0; exact hwakO0 hw hτ
    · simp only [hstate τ h0] at hτ
      exact exists_upd (P := fun _ cp => creating cp τ) (h.wakO τ hw hτ) (fun hk => (hcr τ h0).2 hk)
  · intro a b τ h1 h2; by_cases h0 : τ = τ0
    · subst h0; exact hcrU0 a b h1 h2
    · by_cases hak : a = k <;> by_cases hbk : b = k
      · exact hak.trans hbk.symm
      · subst hak; simp [upd_apply, hbk] at h1 h2; exact h.crU _ _ τ ((hcr τ h0).1 h1) h2
      · subst hbk; simp [upd_apply, hak] at h1 h2; exact h.crU _ _ τ h1 ((hcr τ h0).1 h2)
      · simp [upd_apply, hak, hbk] at h1 h2; exact h.crU _ _ τ h1 h2
  · intro τ hw hτ; by_cases h0 : τ = τ0
    · subst h0; exact hinqS0 hw hτ
    · simp only [hinqG τ h0] at hτ; simp only [hstate τ h0]
      rcases h.inqS τ hw hτ with hr | ⟨c, hc⟩
      · exact Or.inl hr
      · right; exact exists_upd (P := fun _ cp => inqWindow cp τ) ⟨c, hc⟩ (fun hk => (hinqw τ h0).2 hk)
  · intro τ hw hτ; by_cases h0 : τ = τ0
    · subst h0; exact hrunnableInq0 hw hτ
    · simp only [hstate τ h0] at hτ; simp only [hinqG τ h0]; exact h.runnableInq τ hw hτ
  · intro τ hw hτ; by_cases h0 : τ = τ0
    · subst h0; exact hprep0 hw hτ
    · simp only [hstate τ h0] at hτ; simp only [hctx τ h0]; exact h.prep τ hw hτ
  · intro c hpc; by_cases h0 : c.val + 1 = τ0
    · show run (upd s.cpu k c' c) = c.val + 1 ∨ prepared (ctx' (c.val + 1)) (c.val + 1)
      rw [h0]; exact hprepIdle0 c h0 (by simpa using hpc)
    · by_cases hck : c = k
      · subst hck; simp [upd_apply] at hpc ⊢; exact hprepK hpc
      · simp only [hctx _ h0]; simp [upd_apply, hck] at hpc ⊢; exact h.prepIdle c hpc
  · intro c c2 hr
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hr; exact hhomeK c2 hr
    · simp [upd_apply, hck] at hr; exact h.idleHome _ _ hr

/-- A step that changes only CPU `k` (to `c'`) and at most `k`'s own
CCB slots, leaving `state`, `inq` and the contexts alone: the change
lemma with no thread touched (`τ0 = 0`, never a worker). -/
theorem Inv.local (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hslots : ∀ name i, i ≠ (s.cpu k).id → g' name i = s.g name i)
    (hstate : ∀ τ, g' "state" τ = s.g "state" τ)
    (hinqG : ∀ τ, g' "inq" τ = s.g "inq" τ)
    (hok : CpuOK g' c')
    (hown : ∀ τ, isWorker τ → (owns g' c' τ ↔ owns s.g (s.cpu k) τ))
    (hcr : ∀ τ, creating c' τ ↔ creating (s.cpu k) τ)
    (hinq : ∀ τ, inqWindow c' τ ↔ inqWindow (s.cpu k) τ)
    (hrun : run c' = run (s.cpu k))
    (hpc2 : 2 ≤ c'.pc → 2 ≤ (s.cpu k).pc)
    (hctxC : (29 ≤ c'.pc ∧ c'.pc ≤ 31) →
               c'.l "t" = (s.cpu k).l "t" ∧ 29 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 31) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hid' : ∀ c, c ≠ k → (s.cpu c).id ≠ (s.cpu k).id := by
    intro c hck heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)
  have hnw : ¬ isWorker 0 := by unfold isWorker NCPU; omega
  -- no CPU is ever creating thread 0: creators' t is a worker
  have hnocr : ∀ c, ¬ creating (upd s.cpu k c' c) 0 := by
    intro c hc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hc
      have := hok.tWorkerC ⟨by unfold creating at hc; omega, by unfold creating at hc; omega⟩
      rw [hc.1] at this; exact hnw this
    · simp [upd_apply, hck] at hc
      have := (h.cpu c).tWorkerC ⟨by unfold creating at hc; omega, by unfold creating at hc; omega⟩
      rw [hc.1] at this; exact hnw this
  refine Inv.change k c' g' s.ctx 0 h hid (fun name i _ _ hi => hslots name i hi)
    (fun τ _ => hstate τ) (fun τ _ => hinqG τ) (fun _ _ => rfl) hok ?_
    (fun τ _ hw => hown τ hw) (fun τ _ => hcr τ) (fun τ _ => hinq τ)
    (fun hpc => by rw [hrun]; exact h.prepIdle k (hpc2 hpc))
    (fun c2 e => by rw [hrun] at e; exact h.idleHome k c2 e)
    (fun _ => by rw [hinqG]; exact h.inqIdle 0 (by unfold NCPU; omega))
    (fun hw => absurd hw hnw) (fun hw => absurd hw hnw) (fun hw => absurd hw hnw)
    (fun c hc => absurd hc (hnocr c)) (fun hw => absurd hw hnw)
    (fun a _ ha _ => absurd ha (hnocr a))
    (fun hw => absurd hw hnw) (fun hw => absurd hw hnw) (fun hw => absurd hw hnw) ?_
    (fun c hc => by have := c.isLt; omega)
  · intro c hck
    exact CpuOK.congr (fun name _ _ => hslots name _ (hid' c hck)) (fun _ => hstate _)
      (fun _ => hstate _) (fun _ => hinqG _) (fun _ => hinqG _) (h.cpu c)
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc ⊢
      obtain ⟨ht, h1, h2⟩ := hctxC hpc
      rw [ht]; exact h.ctxC c ⟨h1, h2⟩
    · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc

/-! ## The transitions that change a thread -/

set_option hygiene false in
macro "change_start " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             have hidk := h.ids k
             have hsmall := h.small
             have hklt := k.isLt
             have hme : (s.cpu k).l "me" = (s.cpu k).id := hk.me (by omega)
             step_simp $hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
             (try simp only [hme])))

-- k's own clauses after a special step: the same closer as the local
-- case, with the facts already in context.
set_option hygiene false in
macro "k_ok " hp:ident : tactic =>
  `(tactic| (cases hk
             constructor <;> (try intro hh) <;>
               simp only [$hp:ident, run, upd_apply, Store.set_def, isWorker, NCPU, BLOCKED, RUNNING,
                          RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
               (try simp_all) <;> omega))

/-- pc 3: init stores RUNNING for this CPU's idle, `self = id + 1`. Not
a worker, so the worker clauses are untouched; other CPUs' idle and
running threads are other ids. -/
theorem Inv.init3 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 3) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := hk.initSelf ⟨by omega, by omega⟩
  have hnw : ¬ isWorker ((s.cpu k).l "self") := by unfold isWorker NCPU at *; omega
  step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
  refine Inv.change k _ _ s.ctx ((s.cpu k).l "self") h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro name i h1 _ _; simp [Store.set_def, h1]
  · intro τ hτ; simp [Store.set_def, hτ]
  · intro _ _; rfl
  · intro _ _; rfl
  · k_ok hp
  · intro c hck
    have hid' : (s.cpu c).id ≠ (s.cpu k).id := by
      intro heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)
    have hidc := h.ids c
    refine CpuOK.congr ?_ ?_ ?_ ?_ ?_ (h.cpu c)
    · intro name h1 _; simp [Store.set_def, h1]
    · intro _; simp [Store.set_def]; omega
    · intro h4
      -- run c = k's idle: impossible, idle lives on its own CPU
      have hne : run (s.cpu c) ≠ (s.cpu k).l "self" := fun e =>
        hck (h.idleHome c k (by rw [e, hself, hidk]))
      simp [Store.set_def, hne]
    · intro _; simp [Store.set_def]
    · intro _; simp [Store.set_def]
  · intro τ _ _; simp [owns, picked, switched, run, hp, Store.set_def]
  · intro τ _; simp [creating, hp]
  · intro τ _; simp [inqWindow, hp]
  · intro _; have := h.prepIdle k (by omega); simpa [run, hp, upd_apply] using this
  · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp] using e
    exact h.idleHome k c2 e'
  · intro _; exact h.inqIdle _ (by omega)
  · intro hw; exact absurd hw hnw
  · intro hw; exact absurd hw hnw
  · intro hw; exact absurd hw hnw
  · intro c hc; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, creating, hp] at hc
    · simp [upd_apply, hck] at hc
      have := h.crS c _ hc; have := h.inqIdle
      -- an idle id is never WAKING: creators' t are workers
      have hw := (h.cpu c).tWorkerC ⟨by unfold creating at hc; omega, by unfold creating at hc; omega⟩
      rw [hc.1] at hw; exact hnw hw
  · intro hw; exact absurd hw hnw
  · intro a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, creating, hp] at ha
    · simp [upd_apply, hak] at ha
      have hw := (h.cpu a).tWorkerC ⟨by unfold creating at ha; omega, by unfold creating at ha; omega⟩
      rw [ha.1] at hw; exact hnw hw
  · intro hw; exact absurd hw hnw
  · intro hw; exact absurd hw hnw
  · intro hw; exact absurd hw hnw
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc <;> omega
    · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc
  · intro c hc hpc
    by_cases hck : c = k
    · subst hck; left; simp [upd_apply, run, hp, hself]
    · exfalso; have := h.ids c; have := c.isLt; omega

/-- pc 1: init sets `self` to this CPU's idle id. The running thread
changes from 0 to the idle, which nobody else can run; no worker is
touched. -/
theorem Inv.init1 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 1) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hnw : ¬ isWorker 0 := by unfold isWorker NCPU; omega
  step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
  have hnocr : ∀ c, ¬ creating (upd s.cpu k { s.cpu k with pc := 2, l := upd (s.cpu k).l "self" ((s.cpu k).id + 1) } c) 0 := by
    intro c hc
    by_cases hck : c = k
    · subst hck; simp [upd_apply, creating] at hc
    · simp [upd_apply, hck] at hc
      have := (h.cpu c).tWorkerC ⟨by unfold creating at hc; omega, by unfold creating at hc; omega⟩
      rw [hc.1] at this; exact hnw this
  refine Inv.change k _ _ s.ctx 0 h rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ => h.inqIdle 0 (by unfold NCPU; omega))
    (fun hw => absurd hw hnw) (fun hw => absurd hw hnw) (fun hw => absurd hw hnw)
    (fun c hc => absurd hc (hnocr c)) (fun hw => absurd hw hnw)
    (fun a _ ha _ => absurd ha (hnocr a))
    (fun hw => absurd hw hnw) (fun hw => absurd hw hnw) (fun hw => absurd hw hnw) ?_
    (fun c hc => by have := c.isLt; omega)
  · cases hk
    constructor <;> (try intro hh) <;>
      simp only [hp, run, upd_apply, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
      (try simp_all) <;> omega
  · intro c hck
    exact CpuOK.congr (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (h.cpu c)
  · intro τ _ hw; simp [owns, picked, switched, run, hp, upd_apply]
    have := hk.self0 (by omega); unfold isWorker NCPU at *; omega
  · intro τ _; simp [creating, hp]
  · intro τ _; simp [inqWindow, hp]
  · intro _; left; simp [run, upd_apply, hidk]
  · intro c2 e; simp [run, upd_apply] at e; exact Fin.ext (by omega)
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc <;> omega
    · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc

set_option maxHeartbeats 8000000 in
/-- pc 25: the wake CAS. If `t` was BLOCKED it becomes WAKING with `k`
as its creator; otherwise nothing changes but `old`. -/
theorem Inv.wakeCas (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 25) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hw : isWorker ((s.cpu k).l "t") := hk.tWorkerC ⟨by omega, by omega⟩
  by_cases h0 : s.g "state" ((s.cpu k).l "t") = BLOCKED
  · -- success: t becomes WAKING, k is creating it
    have hno := h.noOther_free k _ hw (by rw [h0]; simp [BLOCKED, RUNNING]) (by rw [h0]; simp [BLOCKED, WAKING])
    have hnoOwn : ∀ c, ¬ owns s.g (s.cpu c) ((s.cpu k).l "t") := fun c ho => by
      have := h.ownS c _ hw ho; rw [h0] at this; simp [BLOCKED, RUNNING] at this
    have hnoCr : ∀ c, ¬ creating (s.cpu c) ((s.cpu k).l "t") := fun c hc => by
      have := h.crS c _ hc; rw [h0] at this; simp [BLOCKED, WAKING] at this
    -- t is on no queue: every window would own or create it
    have hinq0 : s.g "inq" ((s.cpu k).l "t") = 0 := by
      apply Classical.byContradiction; intro hnz
      rcases h.inqS _ hw hnz with hr | ⟨c, hc⟩
      · rw [h0] at hr; simp [BLOCKED, RUNNABLE] at hr
      · unfold inqWindow at hc
        rcases hc with ⟨ht, hpc⟩ | ⟨hpp, hpc⟩
        · rcases hpc with h18 | h39 | ⟨h38, hold⟩
          · exact hnoCr c ⟨ht, Or.inr ⟨by omega, by omega⟩⟩
          · exact hnoOwn c (Or.inr (Or.inl (Or.inl ⟨ht, Or.inr (Or.inl h39)⟩)))
          · exact hnoOwn c (Or.inr (Or.inl (Or.inl ⟨ht, Or.inl ⟨h38, hold⟩⟩)))
        · have hp' := (h.cpu c).pLoc ⟨by omega, by omega⟩
          exact hnoOwn c (Or.inr (Or.inr ⟨by rw [← hp', hpp], by omega, by omega, by omega⟩))
    step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
    simp only [h0, ite_true, BLOCKED]
    refine Inv.change k _ _ s.ctx ((s.cpu k).l "t") h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro name i h1 _ _; simp [Store.set_def, h1]
    · intro τ hτ; simp [Store.set_def, hτ]
    · intro _ _; rfl
    · intro _ _; rfl
    · have hrs := hk.runState (by omega); have hrk := hk.runKind (by omega)
      have hne : (s.cpu k).l "t" ≠ run (s.cpu k) := fun e => by
        rw [e, hrs] at h0; simp [BLOCKED, RUNNING] at h0
      cases hk
      constructor <;> (try intro hh) <;>
        simp only [hp, run, upd_apply, Store.set_def, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
        (try simp_all) <;> omega
    · exact h.othersOK k _ hw hno
        (fun name i h1 _ _ => by simp [Store.set_def, h1]) (fun τ hτ => by simp [Store.set_def, hτ])
        (fun _ _ => rfl)
    · intro τ _ _; simp [owns, picked, switched, run, hp, Store.set_def, upd_apply]
    · intro τ hτ; simp [creating, hp, upd_apply] <;> omega
    · intro τ hτ; simp [inqWindow, hp, upd_apply] <;> omega
    · intro _; have := h.prepIdle k (by omega); simpa [run, hp, upd_apply] using this
    · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp, upd_apply] using e
      exact h.idleHome k c2 e'
    · intro hle; unfold isWorker NCPU at *; omega
    · intro _ c ho; exfalso
      by_cases hck : c = k
      · subst hck; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ho
        have := hk.runState (by omega); unfold run at this; simp [hp] at this
        rw [ho, h0] at this; simp [BLOCKED, RUNNING] at this
      · simp [upd_apply, hck] at ho
        exact hnoOwn c (by unfold owns switched at ho ⊢; simpa [Store.set_def] using ho)
    · intro _ hs; simp [Store.set_def, RUNNING, WAKING] at hs
    · intro _ a b ha _; exfalso
      by_cases hak : a = k
      · subst hak; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ha
        have := hk.runState (by omega); unfold run at this; simp [hp] at this
        rw [ha, h0] at this; simp [BLOCKED, RUNNING] at this
      · simp [upd_apply, hak] at ha
        exact hnoOwn a (by unfold owns switched at ha ⊢; simpa [Store.set_def] using ha)
    · intro c _; simp [Store.set_def, WAKING]
    · intro _ _; exact ⟨k, by simp [upd_apply, creating, hp, BLOCKED]⟩
    · intro a b ha hb
      by_cases hak : a = k <;> by_cases hbk : b = k
      · exact hak.trans hbk.symm
      · subst hak; simp [upd_apply, hbk] at hb; exact absurd hb (hnoCr b)
      · subst hbk; simp [upd_apply, hak] at ha; exact absurd ha (hnoCr a)
      · simp [upd_apply, hak, hbk] at ha hb; exact absurd ha (hnoCr a)
    · intro _ hnz; exact absurd hinq0 hnz
    · intro _ hs; simp [Store.set_def, RUNNABLE, WAKING] at hs
    · intro _ hs; simp [Store.set_def, RUNNING, RUNNABLE, WAKING] at hs
    · intro c hpc
      by_cases hck : c = k
      · subst hck; simp [upd_apply] at hpc <;> omega
      · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc
    · intro c hc; exfalso; have := h.ids c; have := c.isLt; unfold isWorker NCPU at *; omega
  · -- failure: only `old` changes, and it is not BLOCKED
    have h0' : ¬ s.g "state" ((s.cpu k).l "t") = 0 := h0
    step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
    simp only [h0', ite_false]
    refine Inv.local k _ _ h rfl (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · cases hk
      constructor <;> (try intro hh) <;>
        simp only [hp, run, upd_apply, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
        (try simp_all) <;> omega
    · intro τ _; simp [owns, picked, switched, run, hp, upd_apply]
    · intro τ; simp [creating, hp, upd_apply, BLOCKED]; intro _; exact h0'
    · intro τ; simp [inqWindow, hp, upd_apply]
    · simp [run, hp, upd_apply]
    · intro; omega
    · intro hh; simp at hh <;> omega

set_option maxHeartbeats 8000000 in
/-- pc 52: the claim CAS. If `t` was RUNNABLE it becomes RUNNING with
`k` as its owner (picked); otherwise nothing changes but `old`. -/
theorem Inv.claimCas (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 52) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hw : isWorker ((s.cpu k).l "t") := hk.tWorkerP ⟨by omega, by omega⟩
  by_cases h2 : s.g "state" ((s.cpu k).l "t") = RUNNABLE
  · have hno := h.noOther_free k _ hw (by rw [h2]; simp [RUNNABLE, RUNNING]) (by rw [h2]; simp [RUNNABLE, WAKING])
    have hnoOwn : ∀ c, ¬ owns s.g (s.cpu c) ((s.cpu k).l "t") := fun c ho => by
      have := h.ownS c _ hw ho; rw [h2] at this; simp [RUNNABLE, RUNNING] at this
    have hnoCr : ∀ c, ¬ creating (s.cpu c) ((s.cpu k).l "t") := fun c hc => by
      have := h.crS c _ hc; rw [h2] at this; simp [RUNNABLE, WAKING] at this
    have hprep := h.prep _ hw (Or.inr h2)
    step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
    simp only [h2, ite_true, RUNNABLE]
    refine Inv.change k _ _ s.ctx ((s.cpu k).l "t") h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro name i h1 _ _; simp [Store.set_def, h1]
    · intro τ hτ; simp [Store.set_def, hτ]
    · intro _ _; rfl
    · intro _ _; rfl
    · have hrs := hk.runState (by omega); have hrk := hk.runKind (by omega)
      have hne : (s.cpu k).l "t" ≠ run (s.cpu k) := fun e => by
        rw [e, hrs] at h2; simp [RUNNABLE, RUNNING] at h2
      cases hk
      constructor <;> (try intro hh) <;>
        simp only [hp, run, upd_apply, Store.set_def, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
        (try simp_all) <;> omega
    · exact h.othersOK k _ hw hno
        (fun name i h1 _ _ => by simp [Store.set_def, h1]) (fun τ hτ => by simp [Store.set_def, hτ])
        (fun _ _ => rfl)
    · intro τ hτ _; simp [owns, picked, switched, run, hp, Store.set_def, upd_apply]; omega
    · intro τ _; simp [creating, hp, upd_apply]
    · intro τ hτ; simp [inqWindow, hp, upd_apply] <;> omega
    · intro _; have := h.prepIdle k (by omega); simpa [run, hp, upd_apply] using this
    · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp, upd_apply] using e
      exact h.idleHome k c2 e'
    · intro hle; unfold isWorker NCPU at *; omega
    · intro _ c _; simp [Store.set_def, RUNNING]
    · intro _ _; exact ⟨k, by simp [upd_apply, owns, picked, hp, RUNNABLE]⟩
    · intro _ a b ha hb
      by_cases hak : a = k <;> by_cases hbk : b = k
      · exact hak.trans hbk.symm
      · subst hak; simp [upd_apply, hbk] at hb
        exact absurd (by unfold owns switched at hb ⊢; simpa [Store.set_def] using hb) (hnoOwn b)
      · subst hbk; simp [upd_apply, hak] at ha
        exact absurd (by unfold owns switched at ha ⊢; simpa [Store.set_def] using ha) (hnoOwn a)
      · simp [upd_apply, hak, hbk] at ha hb
        exact absurd (by unfold owns switched at ha ⊢; simpa [Store.set_def] using ha) (hnoOwn a)
    · intro c hc; exfalso
      by_cases hck : c = k
      · subst hck; simp [upd_apply, creating, hp] at hc
      · simp [upd_apply, hck] at hc; exact hnoCr c hc
    · intro _ hs; simp [Store.set_def, RUNNING, WAKING] at hs
    · intro a b ha _; exfalso
      by_cases hak : a = k
      · subst hak; simp [upd_apply, creating, hp] at ha
      · simp [upd_apply, hak] at ha; exact hnoCr a ha
    · intro _ _; right; exact ⟨k, by simp [upd_apply, inqWindow, hp, RUNNABLE]⟩
    · intro _ hs; simp [Store.set_def, RUNNING, RUNNABLE] at hs
    · intro _ _; exact hprep
    · intro c hpc
      by_cases hck : c = k
      · subst hck; simp [upd_apply] at hpc <;> omega
      · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc
    · intro c hc; exfalso; have := h.ids c; have := c.isLt; unfold isWorker NCPU at *; omega
  · have h2' : ¬ s.g "state" ((s.cpu k).l "t") = 2 := h2
    step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
    simp only [h2', ite_false]
    refine Inv.local k _ _ h rfl (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · cases hk
      constructor <;> (try intro hh) <;>
        simp only [hp, run, upd_apply, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
        (try simp_all) <;> omega
    · intro τ _; simp [owns, picked, switched, run, hp, upd_apply, RUNNABLE, h2']
    · intro τ; simp [creating, hp, upd_apply]
    · intro τ; simp [inqWindow, hp, upd_apply, RUNNABLE, h2']
    · simp [run, hp, upd_apply]
    · intro; omega
    · intro hh; simp at hh <;> omega

/-- pc 28: the creator prepares `t`'s context at ENTRY with `fresh = 1`
and `t` in the locals. No state or membership changes. -/
theorem Inv.ctxinit (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hw : isWorker ((s.cpu k).l "t") := hk.tWorkerC ⟨by omega, by omega⟩
  have hcrk : creating (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hwk : s.g "state" ((s.cpu k).l "t") = WAKING := h.crS k _ hcrk
  have hf : (s.cpu k).l "fresh" = 1 := hk.fresh1 (by omega)
  step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
  refine Inv.change k _ _ _ ((s.cpu k).l "t") h rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun τ hτ => by simp [upd_apply, hτ]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · cases hk
    constructor <;> (try intro hh) <;>
      simp only [hp, run, upd_apply, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
      (try simp_all) <;> omega
  · intro c hck
    exact CpuOK.congr (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (h.cpu c)
  · intro τ _ _; simp [owns, picked, switched, run, hp]
  · intro τ hτ; simp [creating, hp]
  · intro τ hτ; simp [inqWindow, hp]
  · intro _; have := h.prepIdle k (by omega)
    rcases this with l | r
    · left; simpa [run, hp] using l
    · right; have hne : k.val + 1 ≠ (s.cpu k).l "t" := by unfold isWorker NCPU at *; omega
      simpa [upd_apply, hne] using r
  · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp] using e
    exact h.idleHome k c2 e'
  · intro hle; unfold isWorker NCPU at *; omega
  · intro _ c ho; exact h.ownS c _ hw (by
      by_cases hck : c = k
      · subst hck; simp [upd_apply, owns, picked, switched, run, hp] at ho ⊢; exact ho
      · simpa [upd_apply, hck] using ho)
  · intro _ hs; obtain ⟨c, hc⟩ := h.runO _ hw hs
    exact ⟨c, by by_cases hck : c = k
                 · subst hck; simpa [upd_apply, owns, picked, switched, run, hp] using hc
                 · simpa [upd_apply, hck] using hc⟩
  · intro _ a b ha hb
    have back : ∀ c, owns s.g (upd s.cpu k { s.cpu k with pc := 29 } c) ((s.cpu k).l "t") →
        owns s.g (s.cpu c) ((s.cpu k).l "t") := by
      intro c hc; by_cases hck : c = k
      · subst hck; simpa [upd_apply, owns, picked, switched, run, hp] using hc
      · simpa [upd_apply, hck] using hc
    exact h.ownU a b _ hw (back a ha) (back b hb)
  · intro c hc; exact h.crS c _ (by
      by_cases hck : c = k
      · subst hck; simp [upd_apply, creating, hp] at hc ⊢ <;> omega
      · simpa [upd_apply, hck] using hc)
  · intro _ _; exact ⟨k, by simp [upd_apply, creating, hp]⟩
  · intro a b ha hb
    have back : ∀ c, creating (upd s.cpu k { s.cpu k with pc := 29 } c) ((s.cpu k).l "t") →
        creating (s.cpu c) ((s.cpu k).l "t") := by
      intro c hc; by_cases hck : c = k
      · subst hck; simp [upd_apply, creating, hp] at hc ⊢ <;> omega
      · simpa [upd_apply, hck] using hc
    exact h.crU a b _ (back a ha) (back b hb)
  · intro _ hnz; rcases h.inqS _ hw hnz with hr | ⟨c, hc⟩
    · exact Or.inl hr
    · right; exact ⟨c, by by_cases hck : c = k
                          · subst hck; simp [upd_apply, inqWindow, hp] at hc
                          · simpa [upd_apply, hck] using hc⟩
  · intro _ hs; exact h.runnableInq _ hw hs
  · intro _ hs; rw [hwk] at hs; simp [WAKING, RUNNING, RUNNABLE] at hs
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc ⊢; unfold prepared ENTRY; simp [hf]; exact hk.dosw01
    · simp [upd_apply, hck] at hpc ⊢
      have hne : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := fun e =>
        hck (h.crU c k _ ⟨e, Or.inr ⟨by omega, by omega⟩⟩ hcrk)
      simp [hne]; exact h.ctxC c hpc
  · intro c hc; exfalso; have := h.ids c; have := c.isLt; unfold isWorker NCPU at *; omega

/-- A prepared context resumes as its thread. -/
theorem run_prepared {cx : Ctxt} {τ id : Nat} (hp : prepared cx τ) :
    run { pc := cx.pc, id := id, l := cx.l } = τ := by
  obtain ⟨hpc, hl, _⟩ := hp
  unfold run ENTRY at *; simp [hpc]
  rcases hl with ⟨hf, ht⟩ | ⟨hf, hs⟩
  · simp [hf, ht]
  · simp [hf, hs]

set_option maxHeartbeats 8000000 in
/-- pc 90: the switch. `cur`'s continuation is saved (self = cur,
fresh = 0, dosw = 1: prepared), `next`'s is loaded (prepared, so it
resumes at ENTRY as next). `k`'s role on cur goes from running to
switched, on next from picked to running; nothing else moves. -/
theorem Inv.switch (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 90) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hcurL : (s.cpu k).l "cur" = run (s.cpu k) := hk.curLocal ⟨by omega, by omega⟩
  have hf0 : (s.cpu k).l "fresh" = 0 := hk.fresh0 (by omega)
  have hrunself : run (s.cpu k) = (s.cpu k).l "self" := by unfold run; simp [hp]
  have hnz : (s.cpu k).l "next" ≠ 0 := hk.nextNZ (by omega)
  have hnk := hk.nextKind ⟨by omega, by omega⟩
  have hnc : (s.cpu k).l "next" ≠ (s.cpu k).l "cur" := by
    rcases hk.nextNeCur ⟨by omega, by omega⟩ with e | e
    · exact absurd e hnz
    · exact e
  have hnextSlot : s.g "next" (s.cpu k).id = (s.cpu k).l "next" := hk.nextSlot ⟨by omega, by omega⟩
  have hprevSlot : s.g "prev" (s.cpu k).id = (s.cpu k).l "cur" := hk.prevSlot ⟨by omega, by omega⟩
  have hcurRun : s.g "current" (s.cpu k).id = run (s.cpu k) := hk.curRun (Or.inl ⟨by omega, by omega⟩)
  have hrk := hk.runKind (by omega)
  have hrs := hk.runState (by omega)
  have hd1 : (s.cpu k).l "dosw" = 1 := hk.dosw1 ⟨by omega, by omega⟩
  -- next is RUNNING: a picked worker, or this idle
  have hnextRun : s.g "state" ((s.cpu k).l "next") = RUNNING := by
    rcases hnk with e | e | hw
    · exact absurd e hnz
    · rw [e]; exact hk.idleRun (by omega)
    · exact h.ownS k _ hw (Or.inr (Or.inl (Or.inr ⟨rfl, by omega, by omega⟩)))
  -- next's context is prepared
  have hnextPrep : prepared (s.ctx ((s.cpu k).l "next")) ((s.cpu k).l "next") := by
    rcases hnk with e | e | hw
    · exact absurd e hnz
    · rcases h.prepIdle k (by omega) with l | r
      · exfalso; rw [← hidk, ← e, ← hcurL] at l; exact hnc l.symm
      · rw [e, hidk]; exact r
    · exact h.prep _ hw (Or.inl hnextRun)
  have hpc91 : (s.ctx ((s.cpu k).l "next")).pc = 91 := hnextPrep.1
  -- the saved context of cur is prepared
  have hsaved : prepared { pc := 90 + 1, l := (s.cpu k).l } ((s.cpu k).l "cur") := by
    refine ⟨rfl, Or.inr ⟨hf0, ?_⟩, Or.inr hd1⟩
    rw [hcurL, hrunself]
  step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
  simp only [upd_apply, hnc, ite_false, hpc91]
  -- the new CPU runs next
  have hrun' : run { pc := 91, id := (s.cpu k).id, l := (s.ctx ((s.cpu k).l "next")).l } = (s.cpu k).l "next" := by
    have := run_prepared (id := (s.cpu k).id) hnextPrep; rwa [hpc91] at this
  have hcurW : ∀ τ, isWorker τ → (owns s.g (s.cpu k) τ ↔ (τ = (s.cpu k).l "cur" ∨ τ = (s.cpu k).l "next")) := by
    intro τ _; unfold owns picked switched; simp [hp, hcurL]; omega
  refine Inv.change k _ _ _ ((s.cpu k).l "cur") h rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun τ hτ => by simp [upd_apply, hτ]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- k's clauses at 64 with next's locals
    have hprep01 := hnextPrep.2.2
    have hfr := hnextPrep.2.1
    clear hcurW hsaved hnextPrep
    cases hk
    constructor <;> (try intro hh) <;>
      simp only [hp, hrun', upd_apply, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
      (try simp_all) <;> omega
  · intro c hck
    exact CpuOK.congr (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (h.cpu c)
  · intro τ hτ hw; rw [hcurW τ hw]
    unfold owns picked switched; simp [hrun', hprevSlot]; omega
  · intro τ _; simp [creating, hp]
  · intro τ _; simp [inqWindow, hp]
  · -- hprepK: next is this idle, or this idle's context is prepared (saved now, or before)
    intro _; rw [hrun']
    rcases hnk with e | e | hw
    · exact absurd e hnz
    · left; rw [e, hidk]
    · right
      by_cases hci : (s.cpu k).l "cur" = k.val + 1
      · rw [← hci]; simp [upd_apply]; exact hsaved
      · have hne : k.val + 1 ≠ (s.cpu k).l "cur" := fun e => hci e.symm
        simp [upd_apply, hne]
        rcases h.prepIdle k (by omega) with l | r
        · exfalso; rw [← hcurL] at l; exact hci l
        · exact r
  · intro c2 e; rw [hrun'] at e
    rcases hnk with e0 | e1 | hw
    · exact absurd e0 hnz
    · exact Fin.ext (by omega)
    · exfalso; have := c2.isLt; unfold isWorker NCPU at *; omega
  · intro hle; exact h.inqIdle _ hle
  · intro hw c _; rw [hcurL]; exact hrs
  · intro hw _; exact ⟨k, Or.inr (Or.inr ⟨by simp [upd_apply, hprevSlot], by simp [upd_apply], by simp [upd_apply], by simp [upd_apply]⟩)⟩
  · intro hw a b ha hb
    have back : ∀ c, owns s.g (upd s.cpu k { pc := 91, id := (s.cpu k).id, l := (s.ctx ((s.cpu k).l "next")).l } c) ((s.cpu k).l "cur") →
        owns s.g (s.cpu c) ((s.cpu k).l "cur") := by
      intro c hc; by_cases hck : c = k
      · subst hck; rw [hcurW _ hw]; left; rfl
      · simpa [upd_apply, hck] using hc
    exact h.ownU a b _ hw (back a ha) (back b hb)
  · intro c hc; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, creating] at hc
    · simp [upd_apply, hck] at hc
      have := h.crS c _ hc; rw [hcurL, hrs] at this; simp [RUNNING, WAKING] at this
  · intro _ hs; rw [hcurL, hrs] at hs; simp [RUNNING, WAKING] at hs
  · intro a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, creating] at ha
    · simp [upd_apply, hak] at ha
      have := h.crS a _ ha; rw [hcurL, hrs] at this; simp [RUNNING, WAKING] at this
  · intro hw hnz2; rcases h.inqS _ hw hnz2 with hr | ⟨c, hc⟩
    · exact Or.inl hr
    · right; refine ⟨c, ?_⟩
      by_cases hck : c = k
      · subst hck; exfalso; unfold inqWindow at hc; omega
      · simpa [upd_apply, hck] using hc
  · intro _ hs; rw [hcurL, hrs] at hs; simp [RUNNING, RUNNABLE] at hs
  · intro _ _; simp [upd_apply]; exact hsaved
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc <;> omega
    · simp [upd_apply, hck] at hpc ⊢
      have hne : (s.cpu c).l "t" ≠ (s.cpu k).l "cur" := fun e => by
        have := h.crS c _ ⟨e, Or.inr ⟨by omega, by omega⟩⟩
        rw [hcurL, hrs] at this; simp [RUNNING, WAKING] at this
      simp [hne]; exact h.ctxC c hpc
  · intro c hc _; right; simp [upd_apply, ← hc]; rw [hc]; exact hsaved

/-- pc 30: the creator sets `t`'s membership. `t` is WAKING, created by
`k`; the window is `k` at 18. -/
theorem Inv.createInq (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) := by
  have hcrk : creating (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hwk : s.g "state" ((s.cpu k).l "t") = WAKING := h.crS k _ hcrk
  change_start hp
  have hw : isWorker ((s.cpu k).l "t") := hk.tWorkerC ⟨by omega, by omega⟩
  have hrs : s.g "state" ((s.cpu k).l "self") = RUNNING := by
    have := hk.runState (by omega); unfold run at this; simpa [hp] using this
  refine Inv.change k _ _ s.ctx ((s.cpu k).l "t") h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro name i _ h2 _; simp [Store.set_def, h2]
  · intro _ _; rfl
  · intro τ hτ; simp [Store.set_def, hτ]
  · intro _ _; rfl
  · k_ok hp
  · exact h.othersOK k _ hw (h.noOther_creating k _ hcrk)
      (fun name i _ h2 _ => by simp [Store.set_def, h2]) (fun _ _ => rfl)
      (fun τ hτ => by simp [Store.set_def, hτ])
  · intro τ _ _; simp [owns, picked, switched, run, hp, Store.set_def]
  · intro τ hτ; simp [creating, hp] <;> omega
  · intro τ hτ; simp [inqWindow, hp] <;> omega
  · intro _; have := h.prepIdle k (by omega); simpa [run, hp, upd_apply] using this
  · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp] using e
    exact h.idleHome k c2 e'
  · intro hle; unfold isWorker NCPU at *; omega
  · intro _ c ho; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ho
      rw [ho, hwk] at hrs; simp [RUNNING, WAKING] at hrs
    · simp [upd_apply, hck] at ho
      have := h.ownS c _ hw (by unfold owns switched at ho ⊢; simpa [Store.set_def] using ho)
      rw [hwk] at this; simp [RUNNING, WAKING] at this
  · intro _ hs; simp [Store.set_def, hwk, RUNNING, WAKING] at hs
  · intro _ a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ha
      rw [ha, hwk] at hrs; simp [RUNNING, WAKING] at hrs
    · simp [upd_apply, hak] at ha
      have := h.ownS a _ hw (by unfold owns switched at ha ⊢; simpa [Store.set_def] using ha)
      rw [hwk] at this; simp [RUNNING, WAKING] at this
  · intro _ _; simpa [Store.set_def] using hwk
  · intro _ _; exact ⟨k, by simp [upd_apply, creating, hp]⟩
  · intro a b ha hb
    by_cases hak : a = k <;> by_cases hbk : b = k
    · exact hak.trans hbk.symm
    · subst hak; simp [upd_apply, hbk] at hb; exact absurd (h.crU b a _ hb hcrk) hbk
    · subst hbk; simp [upd_apply, hak] at ha; exact (h.crU a b _ ha hcrk)
    · simp [upd_apply, hak, hbk] at ha hb; exact h.crU a b _ ha hb
  · intro _ _; right; exact ⟨k, by simp [upd_apply, inqWindow, hp]⟩
  · intro _ hs; simp [Store.set_def, hwk, RUNNABLE, WAKING] at hs
  · intro _ hs; simp [Store.set_def, hwk, RUNNING, RUNNABLE, WAKING] at hs
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc ⊢; exact h.ctxC c ⟨by omega, by omega⟩
    · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc
  · intro c hc; exfalso; have := h.ids c; have := c.isLt; unfold isWorker NCPU at *; omega

/-- pc 54: the claimer clears `t`'s membership. `t` is RUNNING, owned by
`k` as picked; the role carries from 39 to 40. -/
theorem Inv.claimInq (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 54) :
    Inv (step prog s k v) := by
  have hpk : owns s.g (s.cpu k) ((s.cpu k).l "t") := Or.inr (Or.inl (Or.inl ⟨rfl, Or.inr (Or.inl hp)⟩))
  change_start hp
  have hw : isWorker ((s.cpu k).l "t") := hk.tWorkerP ⟨by omega, by omega⟩
  have hrun : s.g "state" ((s.cpu k).l "t") = RUNNING := h.ownS k _ hw hpk
  have hno := h.noOther_owned k _ hw hpk
  refine Inv.change k _ _ s.ctx ((s.cpu k).l "t") h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro name i _ h2 _; simp [Store.set_def, h2]
  · intro _ _; rfl
  · intro τ hτ; simp [Store.set_def, hτ]
  · intro _ _; rfl
  · k_ok hp
  · exact h.othersOK k _ hw hno
      (fun name i _ h2 _ => by simp [Store.set_def, h2]) (fun _ _ => rfl)
      (fun τ hτ => by simp [Store.set_def, hτ])
  · intro τ _ _; simp [owns, picked, switched, run, hp, Store.set_def]
  · intro τ _; simp [creating, hp]
  · intro τ hτ; simp [inqWindow, hp] <;> omega
  · intro _; have := h.prepIdle k (by omega); simpa [run, hp, upd_apply] using this
  · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp] using e
    exact h.idleHome k c2 e'
  · intro hle; unfold isWorker NCPU at *; omega
  · intro _ c _; exact hrun
  · intro _ _; exact ⟨k, by simp [upd_apply, owns, picked, hp]⟩
  · intro _ a b ha hb
    -- both own t in the new system; map back to the old and use uniqueness
    have back : ∀ c, owns s.g (upd s.cpu k { s.cpu k with pc := 55 } c) ((s.cpu k).l "t") →
        owns s.g (s.cpu c) ((s.cpu k).l "t") := by
      intro c hc; by_cases hck : c = k
      · subst hck; simp [upd_apply, owns, picked, switched, run, hp] at hc ⊢ <;> omega
      · simpa [upd_apply, hck] using hc
    have ha' := back a (by unfold owns switched at ha ⊢; simpa [Store.set_def] using ha)
    have hb' := back b (by unfold owns switched at hb ⊢; simpa [Store.set_def] using hb)
    exact h.ownU a b _ hw ha' hb'
  · intro c hc; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, creating, hp] at hc
    · simp [upd_apply, hck] at hc
      have := h.crS c _ hc; rw [hrun] at this; simp [RUNNING, WAKING] at this
  · intro _ hs; simp [Store.set_def, hrun, RUNNING, WAKING] at hs
  · intro a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, creating, hp] at ha
    · simp [upd_apply, hak] at ha
      have := h.crS a _ ha; rw [hrun] at this; simp [RUNNING, WAKING] at this
  · intro _ hs; exfalso; simp [Store.set_def] at hs
  · intro _ hs; simp [Store.set_def, hrun, RUNNING, RUNNABLE] at hs
  · intro _ _; exact h.prep _ hw (Or.inl hrun)
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc <;> omega
    · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc
  · intro c hc; exfalso; have := h.ids c; have := c.isLt; unfold isWorker NCPU at *; omega


/-- pc 31: the creator publishes `t` as RUNNABLE. Its creating role
ends; `t` is on the queue and nobody owns it. -/
theorem Inv.createRunnable (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 31) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hw : isWorker ((s.cpu k).l "t") := hk.tWorkerC ⟨by omega, by omega⟩
  have hcrk : creating (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hwk : s.g "state" ((s.cpu k).l "t") = WAKING := h.crS k _ hcrk
  have hme : (s.cpu k).l "me" = (s.cpu k).id := hk.me (Or.inl ⟨by omega, by omega⟩)
  have hinq : s.g "inq" ((s.cpu k).l "t") = (s.cpu k).id + 1 := hk.inqSetC hp
  have hrs : s.g "state" ((s.cpu k).l "self") = RUNNING := by
    have := hk.runState (by omega); unfold run at this; simpa [hp] using this
  have hne : (s.cpu k).l "t" ≠ (s.cpu k).l "self" := fun e => by
    rw [e, hrs] at hwk; simp [RUNNING, WAKING] at hwk
  have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  -- no other CPU owns or is creating t
  have hnoOwn : ∀ c, ¬ owns s.g (s.cpu c) ((s.cpu k).l "t") := fun c ho => by
    have := h.ownS c _ hw ho; rw [hwk] at this; simp [RUNNING, WAKING] at this
  have hnoCr : ∀ c, c ≠ k → ¬ creating (s.cpu c) ((s.cpu k).l "t") := fun c hck hc =>
    hck (h.crU c k _ hc hcrk)
  step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
  (try simp only [hme])
  refine Inv.change k _ _ s.ctx ((s.cpu k).l "t") h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro name i h1 _ _; simp [Store.set_def, h1]
  · intro τ hτ; simp [Store.set_def, hτ]
  · intro _ _; rfl
  · intro _ _; rfl
  · -- k's clauses at 19
    have hrk := hk.runKind (by omega)
    have hne' : (s.cpu k).l "t" ≠ run (s.cpu k) := by unfold run; simpa [hp] using hne
    cases hk
    constructor <;> (try intro hh) <;>
      simp only [hp, run, upd_apply, Store.set_def, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
      (try simp_all) <;> omega
  · exact h.othersOK k _ hw (h.noOther_creating k _ hcrk)
      (fun name i h1 _ hi => by simp [Store.set_def, h1]) (fun τ hτ => by simp [Store.set_def, hτ])
      (fun _ _ => rfl)
  · intro τ _ _; simp [owns, picked, switched, run, hp, Store.set_def]
  · intro τ hτ; simp [creating, hp] <;> omega
  · intro τ hτ; simp [inqWindow, hp] <;> omega
  · intro _; have := h.prepIdle k (by omega); simpa [run, hp, upd_apply] using this
  · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp] using e
    exact h.idleHome k c2 e'
  · intro hle; unfold isWorker NCPU at *; omega
  · intro _ c ho; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ho
      exact hne ho.symm
    · simp [upd_apply, hck] at ho
      apply hnoOwn c; unfold owns switched at ho ⊢; simpa [Store.set_def] using ho
  · intro _ hs; simp [Store.set_def, RUNNING, RUNNABLE] at hs
  · intro _ a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ha
      exact hne ha.symm
    · simp [upd_apply, hak] at ha
      apply hnoOwn a; unfold owns switched at ha ⊢; simpa [Store.set_def] using ha
  · intro c hc; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, creating, hp] at hc
    · simp [upd_apply, hck] at hc; exact hnoCr c hck hc
  · intro _ hs; simp [Store.set_def, RUNNABLE, WAKING] at hs
  · intro a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, creating, hp] at ha
    · simp [upd_apply, hak] at ha; exact hnoCr a hak ha
  · intro _ _; left; simp [Store.set_def, RUNNABLE]
  · intro _ _; simp [hinq]
  · intro _ _; exact h.ctxC k ⟨by omega, by omega⟩
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc <;> omega
    · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc
  · intro c hc; exfalso; have := h.ids c; have := c.isLt; unfold isWorker NCPU at *; omega

/-- pc 105: the yielder sets prev's membership. prev is RUNNING, owned
by `k` as switched; the window is `k` at 79. -/
theorem Inv.yieldInq (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 105) :
    Inv (step prog s k v) := by
  change_start hp
  have hw : isWorker (s.g "prev" (s.cpu k).id) := hk.prevWorker ⟨by omega, by omega⟩
  have hpl : (s.cpu k).l "p" = s.g "prev" (s.cpu k).id := hk.pLoc ⟨by omega, by omega⟩
  have hsw : owns s.g (s.cpu k) (s.g "prev" (s.cpu k).id) :=
    Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩)
  have hrun : s.g "state" (s.g "prev" (s.cpu k).id) = RUNNING := h.ownS k _ hw hsw
  have hno := h.noOther_owned k _ hw hsw
  rw [hpl]
  refine Inv.change k _ _ s.ctx (s.g "prev" (s.cpu k).id) h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro name i _ h2 _; simp [Store.set_def, h2]
  · intro _ _; rfl
  · intro τ hτ; simp [Store.set_def, hτ]
  · intro _ _; rfl
  · k_ok hp
  · exact h.othersOK k _ hw hno
      (fun name i _ h2 _ => by simp [Store.set_def, h2]) (fun _ _ => rfl)
      (fun τ hτ => by simp [Store.set_def, hτ])
  · intro τ _ _; simp [owns, picked, switched, run, hp, Store.set_def]
  · intro τ _; simp [creating, hp]
  · intro τ hτ; simp [inqWindow, hp, hpl] <;> omega
  · intro _; have := h.prepIdle k (by omega); simpa [run, hp, upd_apply] using this
  · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp] using e
    exact h.idleHome k c2 e'
  · intro hle; unfold isWorker NCPU at *; omega
  · intro _ c _; exact hrun
  · intro _ _; exact ⟨k, by simp [upd_apply, owns, switched, hp]⟩
  · intro _ a b ha hb
    have back : ∀ c, owns (s.g.set "inq" (s.g "prev" (s.cpu k).id) ((s.cpu k).id + 1))
        (upd s.cpu k { s.cpu k with pc := 106 } c) (s.g "prev" (s.cpu k).id) →
        owns s.g (s.cpu c) (s.g "prev" (s.cpu k).id) := by
      intro c hc; by_cases hck : c = k
      · subst hck; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at hc ⊢ <;> omega
      · simp [upd_apply, hck] at hc; unfold owns switched at hc ⊢; simpa [Store.set_def] using hc
    exact h.ownU a b _ hw (back a ha) (back b hb)
  · intro c hc; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, creating, hp] at hc
    · simp [upd_apply, hck] at hc
      have := h.crS c _ hc; rw [hrun] at this; simp [RUNNING, WAKING] at this
  · intro _ hs; simp [Store.set_def, hrun, RUNNING, WAKING] at hs
  · intro a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, creating, hp] at ha
    · simp [upd_apply, hak] at ha
      have := h.crS a _ ha; rw [hrun] at this; simp [RUNNING, WAKING] at this
  · intro _ _; right; exact ⟨k, by simp [upd_apply, inqWindow, hp, hpl]⟩
  · intro _ hs; simp [Store.set_def, hrun, RUNNING, RUNNABLE] at hs
  · intro _ _; exact h.prep _ hw (Or.inl hrun)
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc <;> omega
    · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc
  · intro c hc; exfalso; have := h.ids c; have := c.isLt; unfold isWorker NCPU at *; omega

/-- pc 106: the yielder publishes prev as RUNNABLE. `k`'s switched role
ends; prev is on the queue and nobody owns it (the thread now running
here is next, which is not prev). -/
theorem Inv.yieldRunnable (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 106) :
    Inv (step prog s k v) := by
  change_start hp
  have hw : isWorker (s.g "prev" (s.cpu k).id) := hk.prevWorker ⟨by omega, by omega⟩
  have hpl : (s.cpu k).l "p" = s.g "prev" (s.cpu k).id := hk.pLoc ⟨by omega, by omega⟩
  have hsw : owns s.g (s.cpu k) (s.g "prev" (s.cpu k).id) :=
    Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩)
  have hrun : s.g "state" (s.g "prev" (s.cpu k).id) = RUNNING := h.ownS k _ hw hsw
  have hinq : s.g "inq" ((s.cpu k).l "p") = (s.cpu k).id + 1 := hk.inqSetY hp
  have hne : (s.cpu k).l "self" ≠ s.g "prev" (s.cpu k).id := by
    have := hk.runNext ⟨by omega, by omega⟩; unfold run at this; simp [hp] at this
    rw [this]; exact (hk.prevNeNext ⟨by omega, by omega⟩).symm
  have hno := h.noOther_owned k _ hw hsw
  rw [hpl]
  refine Inv.change k _ _ s.ctx (s.g "prev" (s.cpu k).id) h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro name i h1 _ _; simp [Store.set_def, h1]
  · intro τ hτ; simp [Store.set_def, hτ]
  · intro _ _; rfl
  · intro _ _; rfl
  · have hrk := hk.runKind (by omega); have hrs := hk.runState (by omega)
    k_ok hp
  · exact h.othersOK k _ hw hno
      (fun name i h1 _ _ => by simp [Store.set_def, h1]) (fun τ hτ => by simp [Store.set_def, hτ])
      (fun _ _ => rfl)
  · intro τ hτ _; simp [owns, picked, switched, run, hp, Store.set_def] <;> omega
  · intro τ _; simp [creating, hp]
  · intro τ hτ; simp [inqWindow, hp, hpl] <;> omega
  · intro _; have := h.prepIdle k (by omega); simpa [run, hp, upd_apply] using this
  · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp] using e
    exact h.idleHome k c2 e'
  · intro hle; unfold isWorker NCPU at *; omega
  · intro _ c ho; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ho
      exact hne ho
    · simp [upd_apply, hck] at ho
      have ho' : owns s.g (s.cpu c) (s.g "prev" (s.cpu k).id) := by
        unfold owns switched at ho ⊢; simpa [Store.set_def] using ho
      exact hck (h.ownU c k _ hw ho' hsw)
  · intro _ hs; simp [Store.set_def, RUNNING, RUNNABLE] at hs
  · intro _ a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ha
      exact hne ha
    · simp [upd_apply, hak] at ha
      have ha' : owns s.g (s.cpu a) (s.g "prev" (s.cpu k).id) := by
        unfold owns switched at ha ⊢; simpa [Store.set_def] using ha
      exact hak (h.ownU a k _ hw ha' hsw)
  · intro c hc; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, creating, hp] at hc
    · simp [upd_apply, hck] at hc
      have := h.crS c _ hc; rw [hrun] at this; simp [RUNNING, WAKING] at this
  · intro _ hs; simp [Store.set_def, RUNNABLE, WAKING] at hs
  · intro a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, creating, hp] at ha
    · simp [upd_apply, hak] at ha
      have := h.crS a _ ha; rw [hrun] at this; simp [RUNNING, WAKING] at this
  · intro _ _; left; simp [Store.set_def, RUNNABLE]
  · intro _ _; rw [hpl] at hinq; simp [hinq]
  · intro _ _; exact h.prep _ hw (Or.inl hrun)
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc <;> omega
    · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc
  · intro c hc; exfalso; have := h.ids c; have := c.isLt; unfold isWorker NCPU at *; omega

/-- pc 109: the blocker publishes prev as BLOCKED. `k`'s switched role
ends; nobody owns prev, and it is on no queue (it was claimed off one
and has not been enqueued since). -/
theorem Inv.blockPublish (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 109) :
    Inv (step prog s k v) := by
  change_start hp
  have hw : isWorker (s.g "prev" (s.cpu k).id) := hk.prevWorker ⟨by omega, by omega⟩
  have hpl : (s.cpu k).l "p" = s.g "prev" (s.cpu k).id := hk.pLoc ⟨by omega, by omega⟩
  have hsw : owns s.g (s.cpu k) (s.g "prev" (s.cpu k).id) :=
    Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩)
  have hrun : s.g "state" (s.g "prev" (s.cpu k).id) = RUNNING := h.ownS k _ hw hsw
  have hne : (s.cpu k).l "self" ≠ s.g "prev" (s.cpu k).id := by
    have := hk.runNext ⟨by omega, by omega⟩; unfold run at this; simp [hp] at this
    rw [this]; exact (hk.prevNeNext ⟨by omega, by omega⟩).symm
  have hno := h.noOther_owned k _ hw hsw
  -- prev is on no queue: every membership window would make another CPU own it
  have hinq0 : s.g "inq" (s.g "prev" (s.cpu k).id) = 0 := by
    apply Classical.byContradiction; intro hnz
    rcases h.inqS _ hw hnz with hr | ⟨c, hc⟩
    · rw [hrun] at hr; simp [RUNNING, RUNNABLE] at hr
    · have hcc := h.cpu c
      unfold inqWindow at hc
      rcases hc with ⟨ht, hpc⟩ | ⟨hpp, hpc⟩
      · -- creator at 18, or claimer at 38/39: creating or picked
        rcases hpc with h18 | h39 | ⟨h38, hold⟩
        · have := h.crS c _ ⟨ht, Or.inr ⟨by omega, by omega⟩⟩; rw [hrun] at this
          simp [RUNNING, WAKING] at this
        · have := h.ownU c k _ hw (Or.inr (Or.inl (Or.inl ⟨ht, Or.inr (Or.inl h39)⟩))) hsw
          subst this; omega
        · have := h.ownU c k _ hw (Or.inr (Or.inl (Or.inl ⟨ht, Or.inl ⟨h38, hold⟩⟩))) hsw
          subst this; omega
      · have hp' := hcc.pLoc ⟨by omega, by omega⟩
        have := h.ownU c k _ hw (Or.inr (Or.inr ⟨by rw [← hp', hpp], by omega, by omega, by omega⟩)) hsw
        subst this; omega
  rw [hpl]
  refine Inv.change k _ _ s.ctx (s.g "prev" (s.cpu k).id) h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro name i h1 _ _; simp [Store.set_def, h1]
  · intro τ hτ; simp [Store.set_def, hτ]
  · intro _ _; rfl
  · intro _ _; rfl
  · have hrk := hk.runKind (by omega); have hrs := hk.runState (by omega)
    k_ok hp
  · exact h.othersOK k _ hw hno
      (fun name i h1 _ _ => by simp [Store.set_def, h1]) (fun τ hτ => by simp [Store.set_def, hτ])
      (fun _ _ => rfl)
  · intro τ hτ _; simp [owns, picked, switched, run, hp, Store.set_def] <;> omega
  · intro τ _; simp [creating, hp]
  · intro τ _; simp [inqWindow, hp]
  · intro _; have := h.prepIdle k (by omega); simpa [run, hp, upd_apply] using this
  · intro c2 e; have e' : run (s.cpu k) = c2.val + 1 := by simpa [run, hp] using e
    exact h.idleHome k c2 e'
  · intro hle; unfold isWorker NCPU at *; omega
  · intro _ c ho; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ho
      exact hne ho
    · simp [upd_apply, hck] at ho
      have ho' : owns s.g (s.cpu c) (s.g "prev" (s.cpu k).id) := by
        unfold owns switched at ho ⊢; simpa [Store.set_def] using ho
      exact hck (h.ownU c k _ hw ho' hsw)
  · intro _ hs; simp [Store.set_def, RUNNING, BLOCKED] at hs
  · intro _ a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, owns, picked, switched, run, hp, Store.set_def] at ha
      exact hne ha
    · simp [upd_apply, hak] at ha
      have ha' : owns s.g (s.cpu a) (s.g "prev" (s.cpu k).id) := by
        unfold owns switched at ha ⊢; simpa [Store.set_def] using ha
      exact hak (h.ownU a k _ hw ha' hsw)
  · intro c hc; exfalso
    by_cases hck : c = k
    · subst hck; simp [upd_apply, creating, hp] at hc
    · simp [upd_apply, hck] at hc
      have := h.crS c _ hc; rw [hrun] at this; simp [RUNNING, WAKING] at this
  · intro _ hs; simp [Store.set_def, BLOCKED, WAKING] at hs
  · intro a b ha _; exfalso
    by_cases hak : a = k
    · subst hak; simp [upd_apply, creating, hp] at ha
    · simp [upd_apply, hak] at ha
      have := h.crS a _ ha; rw [hrun] at this; simp [RUNNING, WAKING] at this
  · intro _ hnz; exact absurd hinq0 hnz
  · intro _ hs; simp [Store.set_def, BLOCKED, RUNNABLE] at hs
  · intro _ hs; simp [Store.set_def, BLOCKED, RUNNING, RUNNABLE] at hs
  · intro c hpc
    by_cases hck : c = k
    · subst hck; simp [upd_apply] at hpc <;> omega
    · simp [upd_apply, hck] at hpc ⊢; exact h.ctxC c hpc
  · intro c hc; exfalso; have := h.ids c; have := c.isLt; unfold isWorker NCPU at *; omega

/-! ## The step theorem -/

set_option hygiene false in
macro "k_facts" : tactic =>
  `(tactic| (have hk := h.cpu k
             cases hk
             have hsmall := h.small
             have hidk := h.ids k
             have hklt := k.isLt
             have hiq := h.inqIdle ((s.cpu k).l "t")))

set_option hygiene false in
macro "cpuok_closer " hp:ident : tactic =>
  `(tactic| (k_facts
             constructor <;> (try intro hh) <;>
               simp only [$hp:ident, run, upd_apply, Store.set_def, isWorker, NCPU, BLOCKED, RUNNING,
                          RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
               simp_all <;> omega))

set_option hygiene false in
macro "loop_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
             (try (have hme0 : (s.cpu k).l "me" = (s.cpu k).id := (h.cpu k).me (by omega); simp only [hme0]))
             refine Inv.local k _ _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
             first
             | (intro _ _ _; rfl)
             | (intro _; rfl)
             | (intro name i hi; simp [Store.set_def, hi]; done)
             | (intro τ; simp [Store.set_def]; done)
             | (cpuok_closer $hp)
             | (intro τ hw; simp [owns, picked, switched, run, $hp:ident, upd_apply, Store.set_def, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (intro τ hw; k_facts
                simp [owns, picked, switched, run, $hp:ident, upd_apply, Store.set_def, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at *
                (try simp_all) <;> omega)
             | (intro τ; simp [creating, $hp:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (intro τ; simp [inqWindow, $hp:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (simp [run, $hp:ident, upd_apply]; done)
             | (k_facts; simp [run, $hp:ident, upd_apply] at *; (try simp_all) <;> omega)
             | (intro τ; k_facts; simp [creating, inqWindow, $hp:ident, upd_apply, isWorker, NCPU] at *; (try simp_all) <;> omega)
             | (intro h2; simp [$hp:ident, upd_apply] at h2 ⊢; omega)
             | (intro h2; refine ⟨?_, ?_, ?_⟩ <;> simp [$hp:ident, upd_apply] at h2 ⊢ <;> omega)))

set_option hygiene false in
macro "loop_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
             (try simp only [BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at $hc:ident)
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]
             refine Inv.local k _ _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
             first
             | (intro _ _ _; rfl)
             | (intro _; rfl)
             | (cpuok_closer $hp)
             | (intro τ hw; simp [owns, picked, switched, run, $hp:ident, $hc:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (intro τ hw; k_facts
                simp [owns, picked, switched, run, $hp:ident, $hc:ident, upd_apply, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at *
                (try simp_all) <;> omega)
             | (intro τ; simp [creating, $hp:ident, $hc:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (intro τ; simp [inqWindow, $hp:ident, $hc:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (simp [run, $hp:ident, upd_apply]; done)
             | (k_facts; simp [run, $hp:ident, upd_apply] at *; (try simp_all) <;> omega)
             | (intro τ; k_facts; simp [creating, inqWindow, $hp:ident, upd_apply, isWorker, NCPU] at *; (try simp_all) <;> omega)
             | (intro h2; simp [$hp:ident, upd_apply] at h2 ⊢; omega)
             | (intro h2; refine ⟨?_, ?_, ?_⟩ <;> simp [$hp:ident, upd_apply] at h2 ⊢ <;> omega)))

set_option maxHeartbeats 40000000 in
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 119 with hp
  · loop_local hp   -- pc 0
  · exact Inv.init1 k v h hp   -- pc 1
  · loop_local hp   -- pc 2
  · exact Inv.init3 k v h hp   -- pc 3
  · loop_local hp   -- pc 4
  · loop_local hp   -- pc 5
  · loop_local hp   -- pc 6
  · loop_local hp   -- pc 7
  · loop_local hp   -- pc 8
  · by_cases hc : (s.cpu k).l "op" = 1   -- pc 9
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 10
  · by_cases hc : (s.cpu k).l "self" = (s.cpu k).l "idl"   -- pc 11
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 12
  · loop_local hp   -- pc 13
  · loop_local hp   -- pc 14
  · loop_local hp   -- pc 15
  · loop_local hp   -- pc 16
  · loop_local hp   -- pc 17
  · loop_local hp   -- pc 18
  · loop_local hp   -- pc 19
  · loop_local hp   -- pc 20
  · loop_local hp   -- pc 21
  · by_cases hc : (s.cpu k).l "more" = 1   -- pc 22
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 23
  · loop_local hp   -- pc 24
  · exact Inv.wakeCas k v h hp   -- pc 25
  · by_cases hc : (s.cpu k).l "old" = BLOCKED   -- pc 26
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 27
  · exact Inv.ctxinit k v h hp   -- pc 28
  · loop_local hp   -- pc 29
  · exact Inv.createInq k v h hp   -- pc 30
  · exact Inv.createRunnable k v h hp   -- pc 31
  · loop_local hp   -- pc 32
  · loop_local hp   -- pc 33
  · loop_local hp   -- pc 34
  · loop_local hp   -- pc 35
  · loop_local hp   -- pc 36
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- pc 37
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 38
  · loop_local hp   -- pc 39
  · loop_local hp   -- pc 40
  · loop_local hp   -- pc 41
  · loop_local hp   -- pc 42
  · loop_local hp   -- pc 43
  · by_cases hc : (s.cpu k).l "rnd" < (s.cpu k).l "lim"   -- pc 44
    · loop_branch hp hc
    · loop_branch hp hc
  · by_cases hc : (s.cpu k).l "next" = 0   -- pc 45
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 46
  · loop_local hp   -- pc 47
  · loop_local hp   -- pc 48
  · loop_local hp   -- pc 49
  · loop_local hp   -- pc 50
  · by_cases hc : (s.cpu k).l "mem" = (s.cpu k).l "pq" + 1   -- pc 51
    · loop_branch hp hc
    · loop_branch hp hc
  · exact Inv.claimCas k v h hp   -- pc 52
  · by_cases hc : (s.cpu k).l "old" = RUNNABLE   -- pc 53
    · loop_branch hp hc
    · loop_branch hp hc
  · exact Inv.claimInq k v h hp   -- pc 54
  · loop_local hp   -- pc 55
  · loop_local hp   -- pc 56
  · loop_local hp   -- pc 57
  · loop_local hp   -- pc 58
  · loop_local hp   -- pc 59
  · by_cases hc : (s.cpu k).l "rnd" = 1   -- pc 60
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 61
  · loop_local hp   -- pc 62
  · loop_local hp   -- pc 63
  · loop_local hp   -- pc 64
  · loop_local hp   -- pc 65
  · by_cases hc : (s.cpu k).l "next" = 0   -- pc 66
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 67
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- pc 68
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 69
  · loop_local hp   -- pc 70
  · by_cases hc : (s.cpu k).l "st" = YIELD   -- pc 71
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 72
  · loop_local hp   -- pc 73
  · by_cases hc : (s.cpu k).l "keep" = 1   -- pc 74
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 75
  · loop_local hp   -- pc 76
  · loop_local hp   -- pc 77
  · loop_local hp   -- pc 78
  · loop_local hp   -- pc 79
  · loop_local hp   -- pc 80
  · loop_local hp   -- pc 81
  · loop_local hp   -- pc 82
  · loop_local hp   -- pc 83
  · by_cases hc : (s.cpu k).l "dosw" = 1   -- pc 84
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 85
  · loop_local hp   -- pc 86
  · loop_local hp   -- pc 87
  · loop_local hp   -- pc 88
  · loop_local hp   -- pc 89
  · exact Inv.switch k v h hp   -- pc 90
  · by_cases hc : (s.cpu k).l "fresh" = 1   -- pc 91
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 92
  · loop_local hp   -- pc 93
  · loop_local hp   -- pc 94
  · loop_local hp   -- pc 95
  · loop_local hp   -- pc 96
  · loop_local hp   -- pc 97
  · loop_local hp   -- pc 98
  · loop_local hp   -- pc 99
  · by_cases hc : (s.cpu k).l "p" = (s.cpu k).l "idl"   -- pc 100
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 101
  · loop_local hp   -- pc 102
  · by_cases hc : (s.cpu k).l "pst" = YIELD   -- pc 103
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 104
  · exact Inv.yieldInq k v h hp   -- pc 105
  · exact Inv.yieldRunnable k v h hp   -- pc 106
  · loop_local hp   -- pc 107
  · loop_local hp   -- pc 108
  · exact Inv.blockPublish k v h hp   -- pc 109
  · loop_local hp   -- pc 110
  · loop_local hp   -- pc 111
  · by_cases hc : (s.cpu k).l "lk" = 0   -- pc 112
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 113
  · loop_local hp   -- pc 114
  · loop_local hp   -- pc 115
  · loop_local hp   -- pc 116
  · loop_local hp   -- pc 117
  · loop_local hp   -- pc 118
  · step_halted prog prog_eq h (s.cpu k).pc

/-! ## The theorems -/

theorem inv_reach {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init hn) (fun s k v hs => inv_step s k v hs) h

/-- A thread whose context is on a CPU (past init) is RUNNING. -/
theorem context_running {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : 4 ≤ (s.cpu c).pc) : s.g "state" (run (s.cpu c)) = RUNNING :=
  (inv_reach hn h).context_running c hpc

/-- A worker has at most one owner: the CPU running its context, the
CPU that claimed it and has not yet switched to it, or the CPU that
switched away from it and has not yet published that. -/
theorem owner_unique {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c c' : Fin n)
    (τ : Nat) (hw : isWorker τ) (h1 : owns s.g (s.cpu c) τ) (h2 : owns s.g (s.cpu c') τ) : c = c' :=
  (inv_reach hn h).owner_unique c c' τ hw h1 h2

/-- A CPU whose `current` names a thread has that thread RUNNING. -/
theorem current_running {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hne : s.g "current" c.val ≠ 0) : s.g "state" (s.g "current" c.val) = RUNNING :=
  (inv_reach hn h).current_running c hne

/-- Preemption is off (count exactly 1) at the switch. -/
theorem preempt_one_at_switch {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 90) : s.g "pcount" c.val = 1 :=
  (inv_reach hn h).preempt_one_at_switch c hpc

/-- A CPU's idle thread is RUNNING and on no queue. -/
theorem idle_honest {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : 6 ≤ (s.cpu c).pc) : s.g "state" (c.val + 1) = RUNNING ∧ s.g "inq" (c.val + 1) = 0 :=
  (inv_reach hn h).idle_honest c hpc

/-- info: 'Scheduler.Loop.context_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_running

/-- info: 'Scheduler.Loop.owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_unique

/-- info: 'Scheduler.Loop.current_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms current_running

/-- info: 'Scheduler.Loop.preempt_one_at_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preempt_one_at_switch

/-- info: 'Scheduler.Loop.idle_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idle_honest

/-! ## Emitting C

`schedule` and `sched_finish` are printed; `initCpu` and the test
body are the harness. The three abstract bodies print as the calls
their text names (module docstring), the ghost statements print
nothing, and `inq` has no C. The printer's entry point is
scheduler/loop_gen.lean. -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "current" then s!"{i}->current"
    else if g = "pcount" then s!"{i}->preempt_count"
    else if g = "prev" then s!"{i}->prev"
    else if g = "prevst" then s!"{i}->prev_state"
    else if g = "next" then s!"{i}->next"
    else if g = "idle" then s!"{i}->idle"
    else if g = "need_resched" then s!"{i}->need_resched"
    else if g = "slice" then s!"{i}->slice"
    else if g = "blk" then s!"{i}->block_lock"
    else s!"{g}[{i}]"   -- inq is never printed: it lives in call bodies
  prim    := fun p => if p = "sq_serve" then "corelock_serve(SQ_LOCK(lk))" else s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "cur" ∨ x = "idl" ∨ x = "next" ∨ x = "p" ∨ x = "n" then "struct thread *"
                        else if x = "me" then "struct ccb *" else "uint64_t"
  wordType  := fun x => if x = "current" ∨ x = "prev" ∨ x = "next" ∨ x = "idle" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "state" ∨ x = "inq" then "struct thread *"
                        else if x = "current" ∨ x = "pcount" ∨ x = "prev" ∨ x = "prevst" ∨ x = "next" ∨
                                x = "idle" ∨ x = "need_resched" ∨ x = "slice" ∨ x = "blk" then "struct ccb *"
                        else "uint64_t"
def scheduleFn : Fn :=
  { name := "schedule", params := "uint64_t st", paramNames := ["st"], body := schedule ENTRY,
    extraLocals := ["nc"] }
def finishFn : Fn := { name := "sched_finish", params := "void", body := finish }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/loop.lean by `lake build loop_gen`.
 * Do not edit. The Lean file holds the scheduler loop with contexts
 * and switches in the model, the proofs that publication is late (a
 * saved continuation is never RUNNING-less), that a RUNNING thread has
 * one owner, that current names a RUNNING thread, that the preemption
 * count is 1 at the switch and that idle is honest, and the printer
 * that produced this text. sched_pick, sched_enqueue_home and
 * wakelist_drain are the proved modules this loop composes; their
 * bodies are abstracted in the proofs (see the Lean file).
 */
#include <stdint.h>
#include \"scheduler/sched.h\"
#include \"scheduler/loop_prims.h\"
"

end Scheduler.Loop
