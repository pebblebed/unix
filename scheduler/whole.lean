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

/-! ## The program

The loop's statements are scheduler/loop.lean's own, the ones
scheduler/loop.c is printed from, with the bodies of their calls
replaced (`Stmt.recall`): nothing of the loop is restated here. -/

/-- Replace the bodies of a statement's calls: `f` is given a call's
text and its body, itself already treated. -/
def Stmt.recall (f : String → Stmt → Stmt) : Stmt → Stmt
  | .seq a b => .seq (Stmt.recall f a) (Stmt.recall f b)
  | .ite c t e => .ite c (Stmt.recall f t) (Stmt.recall f e)
  | .«while» c b => .«while» c (Stmt.recall f b)
  | .call txt b => .call txt (f txt (Stmt.recall f b))
  | .ghost b => .ghost (Stmt.recall f b)
  | .block b => .block (Stmt.recall f b)
  | s => s

open Scheduler.Loop in
/-- A wake to CPU `d`: the compare-and-swap and the prepared context
of an arrival, then the push onto `d`'s wake list, whose drain does
the enqueue. -/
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

/-- Any number of wakes to other CPUs, at the point of the loop where
loop.lean has its arrivals. -/
def wakes (entry : Nat) : Stmt :=
  .seq (.choose "more" (.lit 2))
       (.«while» (.eq (.var "more") (.lit 1))
         (.seq (wakeRemote entry) (.choose "more" (.lit 2))))

/-- The real bodies, by the call's text. `wakelist_drain()` is
loop.lean's arrivals (its abstract drain, whose enqueue is a call and
so becomes the real one: scheduler/sched.c's `make_runnable_here`),
then the wakes to other CPUs, then the real drain: the test's events
stay where loop.lean has them, and the drain is the C's. The number
of CPUs online is any number, where loop.lean loads a word nothing
stores: its abstract pick chose its queue freely, so the candidate
`q` did not matter there; the real pick takes from `q`, and a steal
is reached only if the count can be more than zero. -/
def bodies (entry : Nat) (txt : String) (b : Stmt) : Stmt :=
  if txt = "next = sched_pick(q)" then pickR
  else if txt = "sched_enqueue_home(t)" then enqueueHome "t"
  else if txt = "sched_enqueue_home(p)" then enqueueHome "p"
  else if txt = "wakelist_drain()" then .seq b (.seq (wakes entry) drainR)
  else if txt = "nc = smp_online()" then .choose "nc" (.lit (Scheduler.Loop.NCPU + 1))
  else b

/-- The first stage's bodies: the real queues, the loop's own
arrivals. The drain keeps loop.lean's body, whose arrival now ends in
the real home enqueue (`Stmt.recall` treats the body first), so the
only difference from loop.lean's test is the queue: heads, links and
a core lock where loop.lean has a membership word. The wake list is
the second stage (`bodies`). -/
def bodiesQ (txt : String) (b : Stmt) : Stmt :=
  if txt = "next = sched_pick(q)" then pickR
  else if txt = "sched_enqueue_home(t)" then enqueueHome "t"
  else if txt = "sched_enqueue_home(p)" then enqueueHome "p"
  else b

/-- ENTRY: the pc of the instruction after the switch, where a new
context begins; `entry_is` below fixes it against the listing. -/
def ENTRY : Nat := 180

/-- What every CPU in the proof runs: loop.lean's test, the real
bodies in its calls. -/
def test : Stmt :=
  .seq Scheduler.Loop.initCpu
    (.«while» .tt (Stmt.recall (bodies ENTRY) (Scheduler.Loop.body ENTRY)))
def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
/-- The program as a literal, so pcs can be named. -/
def progL : List Instr :=
    [
      .assign "me" .cpu,   -- 0
      .assign "self" (.add .cpu (.lit 1)),   -- 1
      .assign "fresh" (.lit 0),   -- 2
      .store (Ref.at "state" (.var "self")) (.lit 1),   -- 3
      .store (Ref.at "current" (.var "me")) (.var "self"),   -- 4
      .store (Ref.at "idle" (.var "me")) (.var "self"),   -- 5
      .br .tt 232,   -- 6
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
      .br (.eq (.var "more") (.lit 1)) 59,   -- 22
      .choose "t" (.lit 8),   -- 23
      .assign "t" (.add (.var "t") (.lit 5)),   -- 24
      .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 25
      .br (.eq (.var "old") (.lit 0)) 57,   -- 26
      .assign "fresh" (.lit 1),   -- 27
      .ctxinit (.var "t") 180,   -- 28
      .assign "fresh" (.lit 0),   -- 29
      .assign "et" (.var "t"),   -- 30
      .choose "ep" (.lit 4),   -- 31
      .choose "pin" (.lit 2),   -- 32
      .br (.eq (.var "pin") (.lit 1)) 36,   -- 33
      .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 34
      .jmp 37,   -- 35
      .assign "eq" .cpu,   -- 36
      .prim "preempt_disable",   -- 37
      .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 38
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 39
      .br (.ne (.var "es") (.var "ek")) 44,   -- 40
      .prim "pause",   -- 41
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 42
      .jmp 40,   -- 43
      .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 44
      .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 45
      .load "eh" (Ref.at "qhead" (.var "ei")),   -- 46
      .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 50,   -- 47
      .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 48
      .jmp 52,   -- 49
      .load "el" (Ref.at "qtail" (.var "ei")),   -- 50
      .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 51
      .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 52
      .store (Ref.at "state" (.var "et")) (.lit 2),   -- 53
      .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 54
      .prim "preempt_enable",   -- 55
      .jmp 57,   -- 56
      .choose "more" (.lit 2),   -- 57
      .jmp 22,   -- 58
      .choose "more" (.lit 2),   -- 59
      .br (.eq (.var "more") (.lit 1)) 75,   -- 60
      .choose "t" (.lit 8),   -- 61
      .assign "t" (.add (.var "t") (.lit 5)),   -- 62
      .choose "d" (.lit 4),   -- 63
      .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 64
      .br (.eq (.var "old") (.lit 0)) 73,   -- 65
      .assign "fresh" (.lit 1),   -- 66
      .ctxinit (.var "t") 180,   -- 67
      .assign "fresh" (.lit 0),   -- 68
      .store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65),   -- 69
      .xchg "wp" (Ref.at "whead" (.var "d")) (.var "t"),   -- 70
      .store (Ref.at "wnext" (.var "t")) (.var "wp"),   -- 71
      .jmp 73,   -- 72
      .choose "more" (.lit 2),   -- 73
      .jmp 60,   -- 74
      .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 75
      .br (.ne (.var "wc") (.sym "THREAD_NONE" 0)) 109,   -- 76
      .load "wn" (Ref.at "wnext" (.var "wc")),   -- 77
      .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 81,   -- 78
      .load "wn" (Ref.at "wnext" (.var "wc")),   -- 79
      .jmp 78,   -- 80
      .assign "et" (.var "wc"),   -- 81
      .choose "ep" (.lit 4),   -- 82
      .choose "pin" (.lit 2),   -- 83
      .br (.eq (.var "pin") (.lit 1)) 87,   -- 84
      .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 85
      .jmp 88,   -- 86
      .assign "eq" .cpu,   -- 87
      .prim "preempt_disable",   -- 88
      .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 89
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 90
      .br (.ne (.var "es") (.var "ek")) 95,   -- 91
      .prim "pause",   -- 92
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 93
      .jmp 91,   -- 94
      .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 95
      .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 96
      .load "eh" (Ref.at "qhead" (.var "ei")),   -- 97
      .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 101,   -- 98
      .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 99
      .jmp 103,   -- 100
      .load "el" (Ref.at "qtail" (.var "ei")),   -- 101
      .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 102
      .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 103
      .store (Ref.at "state" (.var "et")) (.lit 2),   -- 104
      .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 105
      .prim "preempt_enable",   -- 106
      .assign "wc" (.var "wn"),   -- 107
      .jmp 76,   -- 108
      .choose "nc" (.lit 5),   -- 109
      .assign "lim" (.lit 2),   -- 110
      .br (.eq (.var "cur") (.var "idl")) 114,   -- 111
      .assign "lim" (.add (.var "nc") (.lit 1)),   -- 112
      .jmp 114,   -- 113
      .assign "next" (.sym "THREAD_NONE" 0),   -- 114
      .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 115
      .assign "off" (.lit 1),   -- 116
      .assign "rnd" (.lit 0),   -- 117
      .br (.lt (.var "rnd") (.var "lim")) 155,   -- 118
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 148,   -- 119
      .prim "preempt_disable",   -- 120
      .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 121
      .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 122
      .br (.ne (.var "ps") (.var "pk")) 127,   -- 123
      .prim "pause",   -- 124
      .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 125
      .jmp 123,   -- 126
      .assign "pp" (.lit 0),   -- 127
      .assign "next" (.sym "THREAD_NONE" 0),   -- 128
      .br (.lt (.var "pp") (.lit 4)) 138,   -- 129
      .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 130
      .load "next" (Ref.at "qhead" (.var "pi")),   -- 131
      .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 136,   -- 132
      .assign "lvl" (.var "pp"),   -- 133
      .assign "pp" (.lit 4),   -- 134
      .jmp 137,   -- 135
      .assign "pp" (.add (.var "pp") (.lit 1)),   -- 136
      .jmp 129,   -- 137
      .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 142,   -- 138
      .load "nx" (Ref.at "qnext" (.var "next")),   -- 139
      .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 140
      .jmp 142,   -- 141
      .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 145,   -- 142
      .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 143
      .jmp 145,   -- 144
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 145
      .prim "preempt_enable",   -- 146
      .jmp 148,   -- 147
      .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 148
      .br (.eq (.var "rnd") (.lit 1)) 152,   -- 149
      .assign "q" (.var "me"),   -- 150
      .jmp 154,   -- 151
      .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 152
      .assign "off" (.add (.var "off") (.lit 1)),   -- 153
      .jmp 118,   -- 154
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 172,   -- 155
      .assign "keep" (.lit 0),   -- 156
      .br (.eq (.var "cur") (.var "idl")) 160,   -- 157
      .assign "keep" (.lit 1),   -- 158
      .jmp 160,   -- 159
      .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 163,   -- 160
      .assign "keep" (.lit 1),   -- 161
      .jmp 163,   -- 162
      .br (.eq (.var "keep") (.lit 1)) 169,   -- 163
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 164
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 165
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 166
      .assign "dosw" (.lit 0),   -- 167
      .jmp 171,   -- 168
      .assign "next" (.var "idl"),   -- 169
      .assign "dosw" (.lit 1),   -- 170
      .jmp 173,   -- 171
      .assign "dosw" (.lit 1),   -- 172
      .br (.eq (.var "dosw") (.lit 1)) 231,   -- 173
      .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 174
      .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 175
      .store (Ref.at "next" (.var "me")) (.var "next"),   -- 176
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 177
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 178
      .switch (.var "cur") (.var "next"),   -- 179
      .br (.eq (.var "fresh") (.lit 1)) 184,   -- 180
      .assign "self" (.var "t"),   -- 181
      .assign "fresh" (.lit 0),   -- 182
      .jmp 184,   -- 183
      .assign "me" .cpu,   -- 184
      .load "p" (Ref.at "prev" (.var "me")),   -- 185
      .load "pst" (Ref.at "prevst" (.var "me")),   -- 186
      .load "n" (Ref.at "next" (.var "me")),   -- 187
      .load "idl" (Ref.at "idle" (.var "me")),   -- 188
      .br (.eq (.var "p") (.var "idl")) 192,   -- 189
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 190
      .jmp 229,   -- 191
      .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 221,   -- 192
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 193
      .assign "et" (.var "p"),   -- 194
      .choose "ep" (.lit 4),   -- 195
      .choose "pin" (.lit 2),   -- 196
      .br (.eq (.var "pin") (.lit 1)) 200,   -- 197
      .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 198
      .jmp 201,   -- 199
      .assign "eq" .cpu,   -- 200
      .prim "preempt_disable",   -- 201
      .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 202
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 203
      .br (.ne (.var "es") (.var "ek")) 208,   -- 204
      .prim "pause",   -- 205
      .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 206
      .jmp 204,   -- 207
      .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 208
      .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 209
      .load "eh" (Ref.at "qhead" (.var "ei")),   -- 210
      .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 214,   -- 211
      .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 212
      .jmp 216,   -- 213
      .load "el" (Ref.at "qtail" (.var "ei")),   -- 214
      .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 215
      .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 216
      .store (Ref.at "state" (.var "et")) (.lit 2),   -- 217
      .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 218
      .prim "preempt_enable",   -- 219
      .jmp 229,   -- 220
      .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 221
      .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 222
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 223
      .load "lk" (Ref.at "blk" (.var "me")),   -- 224
      .br (.ne (.var "lk") (.lit 0)) 229,   -- 225
      .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 226
      .prim "sq_serve",   -- 227
      .jmp 229,   -- 228
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 229
      .jmp 231,   -- 230
      .jmp 6   -- 231
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 232 := by decide

set_option maxRecDepth 100000 in
/-- ENTRY is the instruction after the one switch. -/
theorem entry_is : prog[ENTRY - 1]? = some (.switch (.var "cur") (.var "next")) := by decide

/-! ## The first stage: the real queues only -/

/-- ENTRY in the first stage's program; `entryQ_is` fixes it. -/
def ENTRYQ : Nat := 130

/-- loop.lean's test with the real queue bodies in its calls. -/
def testQ : Stmt :=
  .seq Scheduler.Loop.initCpu
    (.«while» .tt (Stmt.recall bodiesQ (Scheduler.Loop.body ENTRYQ)))
def progQ : List Instr := compile testQ 0

set_option maxRecDepth 16000 in
/-- The first stage's program as a literal. -/
def progQL : List Instr :=
  [
    .assign "me" .cpu,   -- 0
    .assign "self" (.add .cpu (.lit 1)),   -- 1
    .assign "fresh" (.lit 0),   -- 2
    .store (Ref.at "state" (.var "self")) (.lit 1),   -- 3
    .store (Ref.at "current" (.var "me")) (.var "self"),   -- 4
    .store (Ref.at "idle" (.var "me")) (.var "self"),   -- 5
    .br .tt 182,   -- 6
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
    .br (.eq (.var "more") (.lit 1)) 59,   -- 22
    .choose "t" (.lit 8),   -- 23
    .assign "t" (.add (.var "t") (.lit 5)),   -- 24
    .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 25
    .br (.eq (.var "old") (.lit 0)) 57,   -- 26
    .assign "fresh" (.lit 1),   -- 27
    .ctxinit (.var "t") 130,   -- 28
    .assign "fresh" (.lit 0),   -- 29
    .assign "et" (.var "t"),   -- 30
    .choose "ep" (.lit 4),   -- 31
    .choose "pin" (.lit 2),   -- 32
    .br (.eq (.var "pin") (.lit 1)) 36,   -- 33
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 34
    .jmp 37,   -- 35
    .assign "eq" .cpu,   -- 36
    .prim "preempt_disable",   -- 37
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 38
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 39
    .br (.ne (.var "es") (.var "ek")) 44,   -- 40
    .prim "pause",   -- 41
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 42
    .jmp 40,   -- 43
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 44
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 45
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 46
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 50,   -- 47
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 48
    .jmp 52,   -- 49
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 50
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 51
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 52
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 53
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 54
    .prim "preempt_enable",   -- 55
    .jmp 57,   -- 56
    .choose "more" (.lit 2),   -- 57
    .jmp 22,   -- 58
    .choose "nc" (.lit 5),   -- 59
    .assign "lim" (.lit 2),   -- 60
    .br (.eq (.var "cur") (.var "idl")) 64,   -- 61
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 62
    .jmp 64,   -- 63
    .assign "next" (.sym "THREAD_NONE" 0),   -- 64
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 65
    .assign "off" (.lit 1),   -- 66
    .assign "rnd" (.lit 0),   -- 67
    .br (.lt (.var "rnd") (.var "lim")) 105,   -- 68
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 98,   -- 69
    .prim "preempt_disable",   -- 70
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 71
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 72
    .br (.ne (.var "ps") (.var "pk")) 77,   -- 73
    .prim "pause",   -- 74
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 75
    .jmp 73,   -- 76
    .assign "pp" (.lit 0),   -- 77
    .assign "next" (.sym "THREAD_NONE" 0),   -- 78
    .br (.lt (.var "pp") (.lit 4)) 88,   -- 79
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 80
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 81
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 86,   -- 82
    .assign "lvl" (.var "pp"),   -- 83
    .assign "pp" (.lit 4),   -- 84
    .jmp 87,   -- 85
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 86
    .jmp 79,   -- 87
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 92,   -- 88
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 89
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 90
    .jmp 92,   -- 91
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 95,   -- 92
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 93
    .jmp 95,   -- 94
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 95
    .prim "preempt_enable",   -- 96
    .jmp 98,   -- 97
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 98
    .br (.eq (.var "rnd") (.lit 1)) 102,   -- 99
    .assign "q" (.var "me"),   -- 100
    .jmp 104,   -- 101
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 102
    .assign "off" (.add (.var "off") (.lit 1)),   -- 103
    .jmp 68,   -- 104
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 122,   -- 105
    .assign "keep" (.lit 0),   -- 106
    .br (.eq (.var "cur") (.var "idl")) 110,   -- 107
    .assign "keep" (.lit 1),   -- 108
    .jmp 110,   -- 109
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 113,   -- 110
    .assign "keep" (.lit 1),   -- 111
    .jmp 113,   -- 112
    .br (.eq (.var "keep") (.lit 1)) 119,   -- 113
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 114
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 115
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 116
    .assign "dosw" (.lit 0),   -- 117
    .jmp 121,   -- 118
    .assign "next" (.var "idl"),   -- 119
    .assign "dosw" (.lit 1),   -- 120
    .jmp 123,   -- 121
    .assign "dosw" (.lit 1),   -- 122
    .br (.eq (.var "dosw") (.lit 1)) 181,   -- 123
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 124
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 125
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 126
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 127
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 128
    .switch (.var "cur") (.var "next"),   -- 129
    .br (.eq (.var "fresh") (.lit 1)) 134,   -- 130
    .assign "self" (.var "t"),   -- 131
    .assign "fresh" (.lit 0),   -- 132
    .jmp 134,   -- 133
    .assign "me" .cpu,   -- 134
    .load "p" (Ref.at "prev" (.var "me")),   -- 135
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 136
    .load "n" (Ref.at "next" (.var "me")),   -- 137
    .load "idl" (Ref.at "idle" (.var "me")),   -- 138
    .br (.eq (.var "p") (.var "idl")) 142,   -- 139
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 140
    .jmp 179,   -- 141
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 171,   -- 142
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 143
    .assign "et" (.var "p"),   -- 144
    .choose "ep" (.lit 4),   -- 145
    .choose "pin" (.lit 2),   -- 146
    .br (.eq (.var "pin") (.lit 1)) 150,   -- 147
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 148
    .jmp 151,   -- 149
    .assign "eq" .cpu,   -- 150
    .prim "preempt_disable",   -- 151
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 152
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 153
    .br (.ne (.var "es") (.var "ek")) 158,   -- 154
    .prim "pause",   -- 155
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 156
    .jmp 154,   -- 157
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 158
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 159
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 160
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 164,   -- 161
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 162
    .jmp 166,   -- 163
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 164
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 165
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 166
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 167
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 168
    .prim "preempt_enable",   -- 169
    .jmp 179,   -- 170
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 171
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 172
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 173
    .load "lk" (Ref.at "blk" (.var "me")),   -- 174
    .br (.ne (.var "lk") (.lit 0)) 179,   -- 175
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 176
    .prim "sq_serve",   -- 177
    .jmp 179,   -- 178
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 179
    .jmp 181,   -- 180
    .jmp 6   -- 181
  ]

set_option maxRecDepth 100000 in
theorem progQ_eq : progQ = progQL := by decide

set_option maxRecDepth 100000 in
theorem progQ_length : progQ.length = 182 := by decide

set_option maxRecDepth 100000 in
/-- The switch is the instruction before ENTRYQ. -/
theorem entryQ_is : progQ[ENTRYQ - 1]? = some (.switch (.var "cur") (.var "next")) := by decide

end Scheduler.Whole
