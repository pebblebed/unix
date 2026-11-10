-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop
import scheduler.runqueue
import scheduler.wakelist

/-!
# scheduler/whole.lean

PLAN.md, 7b: the scheduler loop with the real bodies inlined. A draft:
the program only, not yet a lakefile root. It is the concrete side of
7b: the program the C is, which a simulation theorem is to relate to
scheduler/loop.lean's abstract one, each real body proved to the
contract the loop needs of it (PLAN.md, 7b, has the parts; this
module was begun under the earlier route, one invariant over this
program, and is kept as what either route is about).

scheduler/loop.lean proves `schedule` and `sched_finish` against three
abstract bodies (a membership word for the queues, a local arrival for
the wake list). Here the same loop runs the bodies the C has:

* `sched_pick(q)` is scheduler/runqueue.lean's `pick`: the queue's
  core lock, the scan of the levels, the pop, the claim.
* `sched_enqueue_home(t)` is scheduler/runqueue.lean's `enqueue` on
  the thread's home queue at its priority; which queue (this CPU's
  stealable or pinned one) and which level are the thread record's in
  the C (scheduler/sched.c, `home_queue`, `t->prio`, trusted) and a
  `choose` here.
* `wakelist_drain()` is scheduler/wakelist.lean's `drain`, with the
  home enqueue inlined where that module has its state store.

The bodies are those modules' statements with their locals renamed
(`Stmt.ren`), since the model has one namespace of locals per CPU and
the three modules chose theirs apart, and the wake list's `head` and
`next` words renamed too (loop.lean has a per-CPU `next`, and the
words are one namespace as well): `enqueueR`, `pickR`, `pushR` and
`drain_is` below.

What the loop's test gains. loop.lean's abstract drain was "any
number of arrivals", each the wake compare-and-swap, a prepared
context and the enqueue, all by the draining CPU: it folded a remote
waker's compare-and-swap and push into the drain. With the real drain
that fold is gone, so the test has the two ways a thread becomes
runnable as the C has them: an arrival here (scheduler/sched.c,
`make_runnable_here`: the compare-and-swap and the home enqueue by one
CPU) and a wake to another CPU (the compare-and-swap, then
`wakelist_push`), the context prepared at the compare-and-swap in
both, as loop.lean's.
-/

set_option warningAsError true

namespace Scheduler.Whole
open Model

/-! ## Renaming a statement's locals and words -/

def Expr.ren (f : String → String) : Expr → Expr
  | .lit n => .lit n
  | .var x => .var (f x)
  | .add a b => .add (Expr.ren f a) (Expr.ren f b)
  | .mul a b => .mul (Expr.ren f a) (Expr.ren f b)
  | .cpu => .cpu
  | .sym s v => .sym s v
  | .mod a b => .mod (Expr.ren f a) (Expr.ren f b)
  | .sub a b => .sub (Expr.ren f a) (Expr.ren f b)

def Ref.ren (f w : String → String) (r : Ref) : Ref :=
  { name := w r.name, idx := r.idx.map (Expr.ren f) }

def Cond.ren (f : String → String) : Cond → Cond
  | .tt => .tt
  | .eq a b => .eq (Expr.ren f a) (Expr.ren f b)
  | .ne a b => .ne (Expr.ren f a) (Expr.ren f b)
  | .lt a b => .lt (Expr.ren f a) (Expr.ren f b)
  | .and a b => .and (Cond.ren f a) (Cond.ren f b)
  | .or a b => .or (Cond.ren f a) (Cond.ren f b)

/-- Rename a statement's locals by `f` and its shared words by `w`. -/
def Stmt.ren (f w : String → String) : Stmt → Stmt
  | .skip => .skip
  | .seq a b => .seq (Stmt.ren f w a) (Stmt.ren f w b)
  | .assign x e => .assign (f x) (Expr.ren f e)
  | .load x r => .load (f x) (Ref.ren f w r)
  | .store r e => .store (Ref.ren f w r) (Expr.ren f e)
  | .fetchAdd x r e => .fetchAdd (f x) (Ref.ren f w r) (Expr.ren f e)
  | .cas x r a b => .cas (f x) (Ref.ren f w r) (Expr.ren f a) (Expr.ren f b)
  | .xchg x r e => .xchg (f x) (Ref.ren f w r) (Expr.ren f e)
  | .choose x b => .choose (f x) (Expr.ren f b)
  | .ite c t e => .ite (Cond.ren f c) (Stmt.ren f w t) (Stmt.ren f w e)
  | .«while» c b => .«while» (Cond.ren f c) (Stmt.ren f w b)
  | .label n => .label n
  | .prim n => .prim n
  | .fence => .fence
  | .switch a b => .switch (Expr.ren f a) (Expr.ren f b)
  | .ctxinit t pc => .ctxinit (Expr.ren f t) pc
  | .call txt b => .call txt (Stmt.ren f w b)
  | .ghost b => .ghost (Stmt.ren f w b)
  | .block b => .block (Stmt.ren f w b)
  | .ret => .ret

/-! ## The real bodies, in the loop's namespace -/

/-- The home enqueue's locals: the thread `et`, its queue `eq`, its
level `ep`. -/
def renE : String → String
  | "t" => "et" | "q" => "eq" | "p" => "ep" | "i" => "ei" | "hh" => "eh" | "tl" => "el"
  | "tk" => "ek" | "sv" => "es" | x => x

/-- The pick's locals: the queue is the loop's candidate `q` and the
thread taken is the loop's `next`. -/
def renP : String → String
  | "t" => "next" | "p" => "pp" | "i" => "pi" | "tk" => "pk" | "sv" => "ps" | x => x

def enqueueR : Stmt := Stmt.ren renE id Scheduler.RunQueue.enqueue
def pickR : Stmt := Stmt.ren renP id Scheduler.RunQueue.pick

/-- `sched_enqueue_home(x)`: the trusted glue's choice of queue and
level (scheduler/sched.c), then the real enqueue. -/
def enqueueHome (x : String) : Stmt :=
  .seq (.assign "et" (.var x))
  (.seq (.choose "ep" (.lit Scheduler.RunQueue.NPRIO))
  (.seq (.choose "pin" (.lit 2))
  (.seq (.ite (.eq (.var "pin") (.lit 1))
          (.assign "eq" (.add .cpu Scheduler.Loop.cMAXCPUS))
          (.assign "eq" .cpu))
        enqueueR)))

/-- The wake list's two words under names of their own: loop.lean has
a per-CPU `next` (the thread being switched to), and the model's
words are one namespace. -/
def renWW : String → String
  | "next" => "wnext" | "head" => "whead" | x => x

def wheadOf (d : Expr) : Ref := Ref.at "whead" d
def wnextOf (t : Expr) : Ref := Ref.at "wnext" t

/-- scheduler/wakelist.lean's drain with the enqueue a parameter: the
chain's cursor is `wc` and the link read `wn` here. -/
def drainWith (enq : Stmt) : Stmt :=
  .seq (.xchg "wc" (wheadOf .cpu) Scheduler.WakeList.cNONE)
       (.«while» (.ne (.var "wc") Scheduler.WakeList.cNONE)
         (.seq (.load "wn" (wnextOf (.var "wc")))
         (.seq (.«while» (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" Scheduler.WakeList.PENDING))
                 (.load "wn" (wnextOf (.var "wc"))))
         (.seq (.call "sched_enqueue_home(cur)" enq)
               (.assign "wc" (.var "wn"))))))

def renD : String → String
  | "cur" => "wc" | "nxt" => "wn" | x => x

/-- The drain is wakelist.lean's, its state store the abstract enqueue. -/
theorem drain_is :
    drainWith (.store (Scheduler.WakeList.stateOf (.var "wc")) (.lit Scheduler.WakeList.RUNNABLE)) =
      Stmt.ren renD renWW Scheduler.WakeList.drain := rfl

def drainR : Stmt := drainWith (enqueueHome "wc")

/-- `wakelist_push(t, d)`, wakelist.lean's, the old head in `wp`. -/
def pushR : Stmt :=
  Stmt.ren (fun x => if x = "prev" then "wp" else x) renWW Scheduler.WakeList.push

/-! ## The program -/

open Scheduler.Loop in
/-- An arrival here (scheduler/sched.c, `make_runnable_here`): win the
wake compare-and-swap, prepare the context at ENTRY with `t` and
`fresh = 1` in its locals, enqueue the thread on its home queue. -/
def arriveHere (entry : Nat) : Stmt :=
  .seq (.choose "t" (.lit NWORK))
  (.seq (.assign "t" (.add (.var "t") (.lit (NCPU + 1))))
  (.seq (.cas "old" (stateOf (.var "t")) (.lit Threads.BLOCKED) (.lit Threads.WAKING))
        (.ite (.eq (.var "old") (.lit Threads.BLOCKED))
          (.seq (.ghost (.assign "fresh" (.lit 1)))
          (.seq (.ctxinit (.var "t") entry)
          (.seq (.ghost (.assign "fresh" (.lit 0)))
                (.call "sched_enqueue_home(t)" (enqueueHome "t")))))
          .skip)))

open Scheduler.Loop in
/-- A wake to CPU `d`: the same compare-and-swap and context, then
the push onto `d`'s wake list, whose drain does the enqueue. -/
def wakeRemote (entry : Nat) : Stmt :=
  .seq (.choose "t" (.lit NWORK))
  (.seq (.assign "t" (.add (.var "t") (.lit (NCPU + 1))))
  (.seq (.choose "d" (.lit NCPU))
  (.seq (.cas "old" (stateOf (.var "t")) (.lit Threads.BLOCKED) (.lit Threads.WAKING))
        (.ite (.eq (.var "old") (.lit Threads.BLOCKED))
          (.seq (.ghost (.assign "fresh" (.lit 1)))
          (.seq (.ctxinit (.var "t") entry)
          (.seq (.ghost (.assign "fresh" (.lit 0)))
                (.call "wakelist_push(t, d)" pushR))))
          .skip))))

open Scheduler.Loop in
/-- loop.lean's `select`, the pick the real one. The number of CPUs
online is any number here, where loop.lean loads a word nothing
stores: its abstract pick chose its queue freely, so the candidate
`q` did not matter there; the real pick takes from `q`, and a steal
is reached only if `nc` can be more than zero. -/
def select : Stmt :=
  .seq (.call "nc = smp_online()" (.choose "nc" (.lit (NCPU + 1))))
  (.seq (.assign "lim" (.lit 2))
  (.seq (.ite (.eq (.var "cur") (.var "idl")) (.assign "lim" (.add (.var "nc") (.lit 1))) .skip)
  (.seq (.assign "next" cNONE)
  (.seq (.assign "q" (.add (.var "me") cMAXCPUS))
  (.seq (.assign "off" (.lit 1))
  (.seq (.assign "rnd" (.lit 0))
        (.«while» (.lt (.var "rnd") (.var "lim"))
          (.seq (.ite (.eq (.var "next") cNONE) (.call "next = sched_pick(q)" pickR) .skip)
          (.seq (.assign "rnd" (.add (.var "rnd") (.lit 1)))
                (.ite (.eq (.var "rnd") (.lit 1))
                  (.assign "q" (.var "me"))
                  (.seq (.assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")))
                        (.assign "off" (.add (.var "off") (.lit 1))))))))))))))

open Scheduler.Loop in
/-- loop.lean's `finish`, the yield's enqueue the real one. -/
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
                  (.call "sched_enqueue_home(p)" (enqueueHome "p")))
            (.seq (.store (curOf (.var "me")) cNONE)
            (.seq (.store (stateOf (.var "p")) cBLOCKED)
            (.seq (.store (curOf (.var "me")) (.var "n"))
            (.seq (.load "lk" (blkOf (.var "me")))
                  (.ite (.ne (.var "lk") (.lit 0))
                    (.seq (.store (blkOf (.var "me")) (.lit 0)) (.prim "sq_serve"))
                    .skip)))))))
        (.store (pcntOf (.var "me")) (.lit 0))))))))

open Scheduler.Loop in
/-- loop.lean's `schedule`, the drain, the select and the finish the
real ones. -/
def schedule : Stmt :=
  .seq (.assign "me" .cpu)
  (.seq (.store (pcntOf (.var "me")) (.lit 1))
  (.seq (.load "cur" (curOf (.var "me")))
  (.seq (.load "idl" (idleOf (.var "me")))
  (.seq (.call "wakelist_drain()" drainR)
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

open Scheduler.Loop in
/-- The body of the forever loop: an arrival here, a wake to another
CPU, or neither; then yield, or block (idle never blocks; a blocker
may record a sleep-queue lock), through `schedule`. -/
def body (entry : Nat) : Stmt :=
  .seq (.choose "ev" (.lit 3))
  (.seq (.ite (.eq (.var "ev") (.lit 1)) (arriveHere entry)
          (.ite (.eq (.var "ev") (.lit 2)) (wakeRemote entry) .skip))
  (.seq (.choose "op" (.lit 2))
  (.seq (.assign "st" (.lit YIELD))
  (.seq (.ite (.eq (.var "op") (.lit 1))
          (.seq (.load "idl" (idleOf .cpu))
                (.ite (.eq (.var "self") (.var "idl")) .skip
                  (.seq (.assign "st" (.lit BLOCK))
                  (.seq (.choose "sq" (.lit NSQ))
                        (.store (blkOf .cpu) (.var "sq"))))))
          .skip)
        schedule))))

/-- ENTRY: the pc of the instruction after the switch, where a new
context begins; `entry_is` below fixes it against the listing. -/
def ENTRY : Nat := 177

def test : Stmt := .seq Scheduler.Loop.initCpu (.«while» .tt (body ENTRY))
def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
/-- The program as a literal, so pcs can be named in the invariant. -/
def progL : List Instr :=
    [
      .assign "me" .cpu,   -- 0
      .assign "self" (.add .cpu (.lit 1)),   -- 1
      .assign "fresh" (.lit 0),   -- 2
      .store (Ref.at "state" (.var "self")) (.lit 1),   -- 3
      .store (Ref.at "current" (.var "me")) (.var "self"),   -- 4
      .store (Ref.at "idle" (.var "me")) (.var "self"),   -- 5
      .br .tt 229,   -- 6
      .choose "ev" (.lit 3),   -- 7
      .br (.eq (.var "ev") (.lit 1)) 44,   -- 8
      .choose "t" (.lit 8),   -- 9
      .assign "t" (.add (.var "t") (.lit 5)),   -- 10
      .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 11
      .br (.eq (.var "old") (.lit 0)) 43,   -- 12
      .assign "fresh" (.lit 1),   -- 13
      .ctxinit (.var "t") 177,   -- 14
      .assign "fresh" (.lit 0),   -- 15
      .assign "et" (.var "t"),   -- 16
      .choose "ep" (.lit 4),   -- 17
      .choose "pin" (.lit 2),   -- 18
      .br (.eq (.var "pin") (.lit 1)) 22,   -- 19
      .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 20
      .jmp 23,   -- 21
      .assign "eq" .cpu,   -- 22
      .prim "preempt_disable",   -- 23
      .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 24
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 25
      .br (.ne (.var "es") (.var "ek")) 30,   -- 26
      .prim "pause",   -- 27
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 28
      .jmp 26,   -- 29
      .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 30
      .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 31
      .load "eh" (Ref.at "qhead" (.var "ei")),   -- 32
      .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 36,   -- 33
      .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 34
      .jmp 38,   -- 35
      .load "el" (Ref.at "qtail" (.var "ei")),   -- 36
      .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 37
      .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 38
      .store (Ref.at "state" (.var "et")) (.lit 2),   -- 39
      .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 40
      .prim "preempt_enable",   -- 41
      .jmp 43,   -- 42
      .jmp 58,   -- 43
      .br (.eq (.var "ev") (.lit 2)) 58,   -- 44
      .choose "t" (.lit 8),   -- 45
      .assign "t" (.add (.var "t") (.lit 5)),   -- 46
      .choose "d" (.lit 4),   -- 47
      .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 48
      .br (.eq (.var "old") (.lit 0)) 57,   -- 49
      .assign "fresh" (.lit 1),   -- 50
      .ctxinit (.var "t") 177,   -- 51
      .assign "fresh" (.lit 0),   -- 52
      .store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65),   -- 53
      .xchg "wp" (Ref.at "whead" (.var "d")) (.var "t"),   -- 54
      .store (Ref.at "wnext" (.var "t")) (.var "wp"),   -- 55
      .jmp 57,   -- 56
      .jmp 58,   -- 57
      .choose "op" (.lit 2),   -- 58
      .assign "st" (.lit 1),   -- 59
      .br (.eq (.var "op") (.lit 1)) 68,   -- 60
      .load "idl" (Ref.at "idle" .cpu),   -- 61
      .br (.eq (.var "self") (.var "idl")) 64,   -- 62
      .jmp 67,   -- 63
      .assign "st" (.lit 2),   -- 64
      .choose "sq" (.lit 3),   -- 65
      .store (Ref.at "blk" .cpu) (.var "sq"),   -- 66
      .jmp 68,   -- 67
      .assign "me" .cpu,   -- 68
      .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 69
      .load "cur" (Ref.at "current" (.var "me")),   -- 70
      .load "idl" (Ref.at "idle" (.var "me")),   -- 71
      .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 72
      .br (.ne (.var "wc") (.sym "THREAD_NONE" 0)) 106,   -- 73
      .load "wn" (Ref.at "wnext" (.var "wc")),   -- 74
      .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 78,   -- 75
      .load "wn" (Ref.at "wnext" (.var "wc")),   -- 76
      .jmp 75,   -- 77
      .assign "et" (.var "wc"),   -- 78
      .choose "ep" (.lit 4),   -- 79
      .choose "pin" (.lit 2),   -- 80
      .br (.eq (.var "pin") (.lit 1)) 84,   -- 81
      .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 82
      .jmp 85,   -- 83
      .assign "eq" .cpu,   -- 84
      .prim "preempt_disable",   -- 85
      .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 86
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 87
      .br (.ne (.var "es") (.var "ek")) 92,   -- 88
      .prim "pause",   -- 89
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 90
      .jmp 88,   -- 91
      .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 92
      .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 93
      .load "eh" (Ref.at "qhead" (.var "ei")),   -- 94
      .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 98,   -- 95
      .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 96
      .jmp 100,   -- 97
      .load "el" (Ref.at "qtail" (.var "ei")),   -- 98
      .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 99
      .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 100
      .store (Ref.at "state" (.var "et")) (.lit 2),   -- 101
      .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 102
      .prim "preempt_enable",   -- 103
      .assign "wc" (.var "wn"),   -- 104
      .jmp 73,   -- 105
      .choose "nc" (.lit 5),   -- 106
      .assign "lim" (.lit 2),   -- 107
      .br (.eq (.var "cur") (.var "idl")) 111,   -- 108
      .assign "lim" (.add (.var "nc") (.lit 1)),   -- 109
      .jmp 111,   -- 110
      .assign "next" (.sym "THREAD_NONE" 0),   -- 111
      .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 112
      .assign "off" (.lit 1),   -- 113
      .assign "rnd" (.lit 0),   -- 114
      .br (.lt (.var "rnd") (.var "lim")) 152,   -- 115
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 145,   -- 116
      .prim "preempt_disable",   -- 117
      .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 118
      .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 119
      .br (.ne (.var "ps") (.var "pk")) 124,   -- 120
      .prim "pause",   -- 121
      .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 122
      .jmp 120,   -- 123
      .assign "pp" (.lit 0),   -- 124
      .assign "next" (.sym "THREAD_NONE" 0),   -- 125
      .br (.lt (.var "pp") (.lit 4)) 135,   -- 126
      .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 127
      .load "next" (Ref.at "qhead" (.var "pi")),   -- 128
      .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 133,   -- 129
      .assign "lvl" (.var "pp"),   -- 130
      .assign "pp" (.lit 4),   -- 131
      .jmp 134,   -- 132
      .assign "pp" (.add (.var "pp") (.lit 1)),   -- 133
      .jmp 126,   -- 134
      .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 139,   -- 135
      .load "nx" (Ref.at "qnext" (.var "next")),   -- 136
      .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 137
      .jmp 139,   -- 138
      .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 142,   -- 139
      .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 140
      .jmp 142,   -- 141
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 142
      .prim "preempt_enable",   -- 143
      .jmp 145,   -- 144
      .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 145
      .br (.eq (.var "rnd") (.lit 1)) 149,   -- 146
      .assign "q" (.var "me"),   -- 147
      .jmp 151,   -- 148
      .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 149
      .assign "off" (.add (.var "off") (.lit 1)),   -- 150
      .jmp 115,   -- 151
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 169,   -- 152
      .assign "keep" (.lit 0),   -- 153
      .br (.eq (.var "cur") (.var "idl")) 157,   -- 154
      .assign "keep" (.lit 1),   -- 155
      .jmp 157,   -- 156
      .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 160,   -- 157
      .assign "keep" (.lit 1),   -- 158
      .jmp 160,   -- 159
      .br (.eq (.var "keep") (.lit 1)) 166,   -- 160
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 161
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 162
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 163
      .assign "dosw" (.lit 0),   -- 164
      .jmp 168,   -- 165
      .assign "next" (.var "idl"),   -- 166
      .assign "dosw" (.lit 1),   -- 167
      .jmp 170,   -- 168
      .assign "dosw" (.lit 1),   -- 169
      .br (.eq (.var "dosw") (.lit 1)) 228,   -- 170
      .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 171
      .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 172
      .store (Ref.at "next" (.var "me")) (.var "next"),   -- 173
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 174
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 175
      .switch (.var "cur") (.var "next"),   -- 176
      .br (.eq (.var "fresh") (.lit 1)) 181,   -- 177
      .assign "self" (.var "t"),   -- 178
      .assign "fresh" (.lit 0),   -- 179
      .jmp 181,   -- 180
      .assign "me" .cpu,   -- 181
      .load "p" (Ref.at "prev" (.var "me")),   -- 182
      .load "pst" (Ref.at "prevst" (.var "me")),   -- 183
      .load "n" (Ref.at "next" (.var "me")),   -- 184
      .load "idl" (Ref.at "idle" (.var "me")),   -- 185
      .br (.eq (.var "p") (.var "idl")) 189,   -- 186
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 187
      .jmp 226,   -- 188
      .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 218,   -- 189
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 190
      .assign "et" (.var "p"),   -- 191
      .choose "ep" (.lit 4),   -- 192
      .choose "pin" (.lit 2),   -- 193
      .br (.eq (.var "pin") (.lit 1)) 197,   -- 194
      .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 195
      .jmp 198,   -- 196
      .assign "eq" .cpu,   -- 197
      .prim "preempt_disable",   -- 198
      .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 199
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 200
      .br (.ne (.var "es") (.var "ek")) 205,   -- 201
      .prim "pause",   -- 202
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 203
      .jmp 201,   -- 204
      .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 205
      .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 206
      .load "eh" (Ref.at "qhead" (.var "ei")),   -- 207
      .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 211,   -- 208
      .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 209
      .jmp 213,   -- 210
      .load "el" (Ref.at "qtail" (.var "ei")),   -- 211
      .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 212
      .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 213
      .store (Ref.at "state" (.var "et")) (.lit 2),   -- 214
      .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 215
      .prim "preempt_enable",   -- 216
      .jmp 226,   -- 217
      .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 218
      .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 219
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 220
      .load "lk" (Ref.at "blk" (.var "me")),   -- 221
      .br (.ne (.var "lk") (.lit 0)) 226,   -- 222
      .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 223
      .prim "sq_serve",   -- 224
      .jmp 226,   -- 225
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 226
      .jmp 228,   -- 227
      .jmp 6   -- 228
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 229 := by decide

set_option maxRecDepth 100000 in
/-- ENTRY is the instruction after the one switch. -/
theorem entry_is : prog[ENTRY - 1]? = some (.switch (.var "cur") (.var "next")) := by decide

end Scheduler.Whole
