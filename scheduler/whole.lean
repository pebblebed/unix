-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop
import scheduler.runqueue
import scheduler.wakelist

/-!
# scheduler/whole.lean

PLAN.md, 7b: the scheduler loop with the real bodies inlined. A draft:
the program only, not yet a lakefile root; the invariant and the step
theorem are the milestone's remaining stages (PLAN.md, 7b).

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
the three modules chose theirs apart; `pick_is`, `enqueue_is` and
`drain_is` below say so.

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

/-! ## Renaming a statement's locals -/

def Expr.ren (f : String → String) : Expr → Expr
  | .lit n => .lit n
  | .var x => .var (f x)
  | .add a b => .add (Expr.ren f a) (Expr.ren f b)
  | .mul a b => .mul (Expr.ren f a) (Expr.ren f b)
  | .cpu => .cpu
  | .sym s v => .sym s v
  | .mod a b => .mod (Expr.ren f a) (Expr.ren f b)
  | .sub a b => .sub (Expr.ren f a) (Expr.ren f b)

def Ref.ren (f : String → String) (r : Ref) : Ref :=
  { name := r.name, idx := r.idx.map (Expr.ren f) }

def Cond.ren (f : String → String) : Cond → Cond
  | .tt => .tt
  | .eq a b => .eq (Expr.ren f a) (Expr.ren f b)
  | .ne a b => .ne (Expr.ren f a) (Expr.ren f b)
  | .lt a b => .lt (Expr.ren f a) (Expr.ren f b)
  | .and a b => .and (Cond.ren f a) (Cond.ren f b)
  | .or a b => .or (Cond.ren f a) (Cond.ren f b)

def Stmt.ren (f : String → String) : Stmt → Stmt
  | .skip => .skip
  | .seq a b => .seq (Stmt.ren f a) (Stmt.ren f b)
  | .assign x e => .assign (f x) (Expr.ren f e)
  | .load x r => .load (f x) (Ref.ren f r)
  | .store r e => .store (Ref.ren f r) (Expr.ren f e)
  | .fetchAdd x r e => .fetchAdd (f x) (Ref.ren f r) (Expr.ren f e)
  | .cas x r a b => .cas (f x) (Ref.ren f r) (Expr.ren f a) (Expr.ren f b)
  | .xchg x r e => .xchg (f x) (Ref.ren f r) (Expr.ren f e)
  | .choose x b => .choose (f x) (Expr.ren f b)
  | .ite c t e => .ite (Cond.ren f c) (Stmt.ren f t) (Stmt.ren f e)
  | .«while» c b => .«while» (Cond.ren f c) (Stmt.ren f b)
  | .label n => .label n
  | .prim n => .prim n
  | .fence => .fence
  | .switch a b => .switch (Expr.ren f a) (Expr.ren f b)
  | .ctxinit t pc => .ctxinit (Expr.ren f t) pc
  | .call txt b => .call txt (Stmt.ren f b)
  | .ghost b => .ghost (Stmt.ren f b)
  | .block b => .block (Stmt.ren f b)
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

def enqueueR : Stmt := Stmt.ren renE Scheduler.RunQueue.enqueue
def pickR : Stmt := Stmt.ren renP Scheduler.RunQueue.pick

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

/-- scheduler/wakelist.lean's drain with the enqueue a parameter: the
chain's cursor is `wc` and the link read `wn` here. -/
def drainWith (enq : Stmt) : Stmt :=
  .seq (.xchg "wc" (Scheduler.WakeList.headOf .cpu) Scheduler.WakeList.cNONE)
       (.«while» (.ne (.var "wc") Scheduler.WakeList.cNONE)
         (.seq (.load "wn" (Scheduler.WakeList.nextOf (.var "wc")))
         (.seq (.«while» (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" Scheduler.WakeList.PENDING))
                 (.load "wn" (Scheduler.WakeList.nextOf (.var "wc"))))
         (.seq (.call "sched_enqueue_home(cur)" enq)
               (.assign "wc" (.var "wn"))))))

def renD : String → String
  | "cur" => "wc" | "nxt" => "wn" | x => x

/-- The drain is wakelist.lean's, its state store the abstract enqueue. -/
theorem drain_is :
    drainWith (.store (Scheduler.WakeList.stateOf (.var "wc")) (.lit Scheduler.WakeList.RUNNABLE)) =
      Stmt.ren renD Scheduler.WakeList.drain := rfl

def drainR : Stmt := drainWith (enqueueHome "wc")

/-- `wakelist_push(t, d)`, wakelist.lean's, the old head in `wp`. -/
def pushR : Stmt := Stmt.ren (fun x => if x = "prev" then "wp" else x) Scheduler.WakeList.push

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
/-- loop.lean's `select`, the pick the real one. -/
def select : Stmt :=
  .seq (.call "nc = smp_online()" (.load "nc" online))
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

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 229 := by decide

set_option maxRecDepth 100000 in
/-- ENTRY is the instruction after the one switch. -/
theorem entry_is : prog[ENTRY - 1]? = some (.switch (.var "cur") (.var "next")) := by decide

end Scheduler.Whole
