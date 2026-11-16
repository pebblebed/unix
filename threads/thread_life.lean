-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import model.Chain
import model.Sim
import scheduler.loop_step

/-!
# threads/thread_life.lean

The life of a thread's record after thread_exit: the exit path, the
zombie list and the reaper's pass, as a proved program emitted as
threads/thread_life.c (`thread_exit`, `thread_reap`). The theorems
are in threads/thread_life_thm.lean: a record reaches thread_free
only after its thread's final switch-out is published, when it is on
no run queue, owned by no CPU and in no wake, and it reaches it once.

What is modelled. Every CPU runs scheduler/loop.lean's test program
with three things added, and every thread's context runs it too.

* Before a thread chooses to yield or block it may make one pass of
  the reaper, `thread_reap()`: take the flag `reap_busy` by exchange
  or return; if `reaping`, the list a pass took and did not finish,
  is empty, take the zombie list by exchange and store it there;
  then, while the head's state word reads BLOCKED, unlink it (its
  link becomes `reaping`) and hand it to thread_free; release the
  flag. It never waits: a head that is not yet BLOCKED ends the pass,
  and the reaper's loop (thread_alloc.c, trusted) yields and calls
  again, which here is a later iteration of the test.
* A thread that is not idle and is about to block may instead exit,
  `thread_exit()`: mask, read `current`, mark the thread exited (a
  ghost word, `dead`), push it on the zombie list by one exchange of
  the head, which cannot lose, and store its link, the head exchanged
  out, after (PLAN.md, X12d: the wake list's push, scheduler/
  wakelist.lean; until then a compare-and-swap in a loop whose trips
  no constant bounded), store "no lock" in ccb.block_lock and call
  schedule(SCHED_BLOCK), whose statement is inlined: this is a
  second copy of loop.lean's `schedule`, pcs 59..159. Between the
  exchange and the link's store the thread is on the list and its
  link is not the word: threads/thread_life_inv.lean's `nxK`. Six
  ghost assignments follow the store (pcs 49 to 54, no C): the push
  was eight instructions and is two, and the families over this
  program and over threads/life2.lean's name their instructions by
  pc.
* thread_free's effect on this model is one store, `dead := 0`: the
  record may be made a thread again (in loop.lean a creation and a
  wake are the same arrival). Its other effects are on state this
  module does not model: it zeroes the record (the state word stays
  BLOCKED, the link is dead since the zombie is unlinked) and pushes
  it on the thread cache under the core lock tcache.

The scheduler's side is not proved again. `sim` is a forward
simulation (model/Sim.lean) of this program onto loop.lean's: with
this module's five words and eleven locals dropped and pcs mapped by
`phi`, every step is no step of loop.lean's program (thread_reap, the
push) or one step of it (everything else; the exit's `st` and `sq`
are loop.lean's own block with the lock chosen 0). So
`Scheduler.Loop.Inv` holds of every state reached here (`sched_inv`,
from scheduler/loop_step.lean's `inv_reach`), and the lifetime
invariant (threads/thread_life_inv.lean) is proved with these of its
clauses in hand, each a field of `Sched` there:

* a thread whose context is on a CPU is RUNNING (`runState`: late
  publication), and it is that CPU's idle thread or a worker;
* a RUNNING worker has exactly one owner, the CPU running its
  context, the CPU that claimed it, or the CPU that switched from it
  and has not yet published it (`ownS`, `ownU`);
* a thread whose wake has won and is not finished is WAKING (`crS`);
* a worker on a run queue is RUNNABLE or in one of three windows,
  each of which makes it WAKING or RUNNING (`inqS`);
* the per-CPU clauses that say what `current`, `prev`, `prevst` and
  sched_finish's loaded copies hold, and that the context a switch
  resumes begins after the switch (`swEntry`).

Through loop.lean's own account (its docstring) these are theorems
of the program with the real pick, enqueue, push and drain in the
calls: scheduler/whole_thm.lean. A thread on a wake list or a
drainer's chain is WAKING there (`listed_waking`), so "BLOCKED"
below is also "on no wake list".

What is assumed: the discipline `Allowed`
(threads/thread_life_step.lean), a restriction of the schedules as
in concurrency/xcall_irq.lean. loop.lean's arrival stands for every
creation and every wake in the kernel, of any thread it chooses; the
discipline is that

* the thread an arrival names has not exited unrecycled, and
* a thread an arrival is aimed at does not begin its exit until that
  arrival's compare-and-swap is made.

In the kernel: a wake is made by whoever holds a thread's enrolment
(a sleep queue: scheduler/sleepq.lean; a turnstile:
concurrency/turnstile_step.lean, `fifos` and `wake_finds_blocked`,
the thread a wake pops is one that enrolled; a callout: its own
thread, time/handoff.lean), and a creation names a record
thread_alloc returned. A thread that calls thread_exit is enrolled
nowhere (the discipline of its callers: scheduler/sched.h) and its
record is not in the cache before thread_free. Neither statement is
a theorem over these programs together: the sleep queues, the
turnstile and the cache are proved or trusted in their own modules,
and what joins them to this one is the state word and this
discipline. That a turnstile chain holds no exited thread, and that
the turnstile a record is recycled with is its own and idle, is this
discipline read at turnstile_step.lean's `fifos` and `ownership`,
not a theorem here; thread_free checks the second as it runs and
panics. Without the discipline the theorem is false:
threads/thread_life_sim.py's lax mode recycles a RUNNABLE thread.

Also not proved: that thread_exit does not return. schedule
(SCHED_BLOCK) switches when the caller is not idle; the model puts a
thread_exit that returned in a loop after the panic, exited and
never recycled, so the lifetime theorems do not rest on it (the
simulator never reaches it).

Assumptions beyond the model: as for scheduler/loop.lean (one
continuation per CPU until the program switches: thread_exit masks
interrupts; ctx_switch is `switch`); sequential consistency (the
program has loop.lean's plain stores and three of its own, to
`reaping` under the flag and to the link of a thread just pushed,
which no chain reads as the word until it is stored; the x86-TSO
form is threads/life2_tso.lean's, of that program); no wrap; and
the trusted C
around the emitted functions (arch/x86_64/INVARIANTS.md,
"threads/thread_alloc.c"): thread_free as above, and a reaper that
calls thread_reap and holds no reference to a zombie between calls.

This file is the program and the simulation; the invariant is
thread_life_inv.lean, its step theorem thread_life_step.lean, the
theorems thread_life_thm.lean, the printer thread_life_gen.lean.
-/

set_option warningAsError true

namespace Threads.Life
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU NWORK NTHREADS YIELD BLOCK NSQ cNONE cBLOCKED stateOf curOf blkOf
  idleOf initCpu schedule isWorker)

/-! ## The program -/

def deadOf (t : Expr) : Ref := Ref.at "dead" t
def rnextOf (t : Expr) : Ref := Ref.at "reap_next" t
def cBLOCK : Expr := .sym "SCHED_BLOCK" BLOCK

/-- Six instructions of no C after the push, so that the pcs behind
it stand where they stood when it was a loop of eight. -/
def pad : Stmt :=
  .seq (.assign "xseen" (.var "xold"))
  (.seq (.assign "xseen" (.var "xold"))
  (.seq (.assign "xseen" (.var "xold"))
  (.seq (.assign "xseen" (.var "xold"))
  (.seq (.assign "xseen" (.var "xold"))
        (.assign "xseen" (.var "xold"))))))

/-- `thread_exit()`. -/
def threadExit (entry : Nat) : Stmt :=
  .seq (.prim "intr_disable")
  (.seq (.load "xt" (curOf .cpu))
  (.seq (.ghost (.store (deadOf (.var "xt")) (.lit 1)))
  (.seq (.xchg "xold" "zombies" (.var "xt"))
  (.seq (.store (rnextOf (.var "xt")) (.var "xold"))
  (.seq (.ghost pad)
  (.seq (.assign "st" cBLOCK)
  (.seq (.assign "sq" (.lit 0))
  (.seq (.store (blkOf .cpu) (.var "sq"))
  (.seq (.label "no sleep-queue lock is held across this switch")
  (.seq (.call "schedule(st)" (schedule entry))
  (.seq (.prim "thread_exit_returned")
        (.«while» .tt .skip))))))))))))

/-- `thread_reap()`. -/
def threadReap : Stmt :=
  .block
  (.seq (.xchg "rb" "reap_busy" (.lit 1))
  (.seq (.assign "rmore" (.lit 1))
  (.seq (.ite (.ne (.var "rb") (.lit 0)) .ret .skip)
  (.seq (.load "rz" "reaping")
  (.seq (.ite (.eq (.var "rz") cNONE)
          (.seq (.xchg "rz" "zombies" cNONE) (.store "reaping" (.var "rz")))
          .skip)
  (.seq (.assign "rgo" (.lit 1))
  (.seq (.«while» (.and (.eq (.var "rgo") (.lit 1)) (.ne (.var "rz") cNONE))
          (.seq (.load "rseen" (stateOf (.var "rz")))
                (.ite (.eq (.var "rseen") cBLOCKED)
                  (.seq (.load "rn" (rnextOf (.var "rz")))
                  (.seq (.store "reaping" (.var "rn"))
                  (.seq (.call "thread_free(rz)" (.store (deadOf (.var "rz")) (.lit 0)))
                        (.assign "rz" (.var "rn")))))
                  (.assign "rgo" (.lit 0)))))
  (.seq (.assign "rmore" (.lit 0))
  (.seq (.ite (.ne (.var "rz") cNONE) (.assign "rmore" (.lit 1)) .skip)
        (.store "reap_busy" (.lit 0)))))))))))

/-- The body of the forever loop. -/
def body (entry : Nat) : Stmt :=
  .block
  (.seq (.choose "role" (.lit 2))
  (.seq (.ite (.eq (.var "role") (.lit 1)) (.call "thread_reap()" threadReap) .skip)
  (.seq (.choose "op" (.lit 2))
  (.seq (.assign "st" (.lit YIELD))
  (.seq (.ite (.eq (.var "op") (.lit 1))
          (.seq (.load "idl" (idleOf .cpu))
                (.ite (.eq (.var "self") (.var "idl")) .skip
                  (.seq (.choose "ex" (.lit 2))
                        (.ite (.and (.eq (.var "ex") (.lit 1))
                                    (.ne (.var "self") (.add .cpu (.lit 1))))
                          (.seq (threadExit entry) .ret)
                          (.seq (.assign "st" (.lit BLOCK))
                          (.seq (.choose "sq" (.lit NSQ))
                                (.store (blkOf .cpu) (.var "sq"))))))))
          .skip)
        (schedule entry))))))

def ENTRY : Nat := 243

def test : Stmt := .seq initCpu (.«while» .tt (body ENTRY))
def prog : List Instr := compile test 0

/-- The flat program, as a literal: what the tables below are checked
against and what threads/thread_life_sim.py reads. -/
def progL : List Instr :=
    [
      .assign "me" .cpu,   -- 0
      .assign "self" (.add .cpu (.lit 1)),   -- 1
      .assign "fresh" (.lit 0),   -- 2
      .store (Ref.at "state" (.var "self")) (.lit 1),   -- 3
      .store (Ref.at "current" (.var "me")) (.var "self"),   -- 4
      .store (Ref.at "idle" (.var "me")) (.var "self"),   -- 5
      .br .tt 271,   -- 6
      .choose "role" (.lit 2),   -- 7
      .br (.eq (.var "role") (.lit 1)) 36,   -- 8
      .xchg "rb" (Ref.scalar "reap_busy") (.lit 1),   -- 9
      .assign "rmore" (.lit 1),   -- 10
      .br (.ne (.var "rb") (.lit 0)) 14,   -- 11
      .jmp 35,   -- 12
      .jmp 14,   -- 13
      .load "rz" (Ref.scalar "reaping"),   -- 14
      .br (.eq (.var "rz") (.sym "THREAD_NONE" 0)) 19,   -- 15
      .xchg "rz" (Ref.scalar "zombies") (.sym "THREAD_NONE" 0),   -- 16
      .store (Ref.scalar "reaping") (.var "rz"),   -- 17
      .jmp 19,   -- 18
      .assign "rgo" (.lit 1),   -- 19
      .br (.and (.eq (.var "rgo") (.lit 1)) (.ne (.var "rz") (.sym "THREAD_NONE" 0))) 30,   -- 20
      .load "rseen" (Ref.at "state" (.var "rz")),   -- 21
      .br (.eq (.var "rseen") (.sym "THREAD_BLOCKED" 0)) 28,   -- 22
      .load "rn" (Ref.at "reap_next" (.var "rz")),   -- 23
      .store (Ref.scalar "reaping") (.var "rn"),   -- 24
      .store (Ref.at "dead" (.var "rz")) (.lit 0),   -- 25
      .assign "rz" (.var "rn"),   -- 26
      .jmp 29,   -- 27
      .assign "rgo" (.lit 0),   -- 28
      .jmp 20,   -- 29
      .assign "rmore" (.lit 0),   -- 30
      .br (.ne (.var "rz") (.sym "THREAD_NONE" 0)) 34,   -- 31
      .assign "rmore" (.lit 1),   -- 32
      .jmp 34,   -- 33
      .store (Ref.scalar "reap_busy") (.lit 0),   -- 34
      .jmp 36,   -- 35
      .choose "op" (.lit 2),   -- 36
      .assign "st" (.lit 1),   -- 37
      .br (.eq (.var "op") (.lit 1)) 169,   -- 38
      .load "idl" (Ref.at "idle" .cpu),   -- 39
      .br (.eq (.var "self") (.var "idl")) 42,   -- 40
      .jmp 168,   -- 41
      .choose "ex" (.lit 2),   -- 42
      .br (.and (.eq (.var "ex") (.lit 1)) (.ne (.var "self") (.add .cpu (.lit 1)))) 165,   -- 43
      .prim "intr_disable",   -- 44
      .load "xt" (Ref.at "current" .cpu),   -- 45
      .store (Ref.at "dead" (.var "xt")) (.lit 1),   -- 46
      .xchg "xold" (Ref.scalar "zombies") (.var "xt"),   -- 47
      .store (Ref.at "reap_next" (.var "xt")) (.var "xold"),   -- 48
      .assign "xseen" (.var "xold"),   -- 49
      .assign "xseen" (.var "xold"),   -- 50
      .assign "xseen" (.var "xold"),   -- 51
      .assign "xseen" (.var "xold"),   -- 52
      .assign "xseen" (.var "xold"),   -- 53
      .assign "xseen" (.var "xold"),   -- 54
      .assign "st" (.sym "SCHED_BLOCK" 2),   -- 55
      .assign "sq" (.lit 0),   -- 56
      .store (Ref.at "blk" .cpu) (.var "sq"),   -- 57
      .label "no sleep-queue lock is held across this switch",   -- 58
      .assign "me" .cpu,   -- 59
      .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 60
      .load "cur" (Ref.at "current" (.var "me")),   -- 61
      .load "idl" (Ref.at "idle" (.var "me")),   -- 62
      .choose "more" (.lit 2),   -- 63
      .br (.eq (.var "more") (.lit 1)) 77,   -- 64
      .choose "t" (.lit 8),   -- 65
      .assign "t" (.add (.var "t") (.lit 5)),   -- 66
      .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 67
      .br (.eq (.var "old") (.lit 0)) 75,   -- 68
      .assign "fresh" (.lit 1),   -- 69
      .ctxinit (.var "t") 243,   -- 70
      .assign "fresh" (.lit 0),   -- 71
      .store (Ref.at "inq" (.var "t")) (.add (.var "me") (.lit 1)),   -- 72
      .store (Ref.at "state" (.var "t")) (.lit 2),   -- 73
      .jmp 75,   -- 74
      .choose "more" (.lit 2),   -- 75
      .jmp 64,   -- 76
      .choose "nc" (.lit 5),   -- 77
      .assign "lim" (.lit 2),   -- 78
      .br (.eq (.var "cur") (.var "idl")) 82,   -- 79
      .assign "lim" (.add (.var "nc") (.lit 1)),   -- 80
      .jmp 82,   -- 81
      .assign "next" (.sym "THREAD_NONE" 0),   -- 82
      .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 83
      .assign "off" (.lit 1),   -- 84
      .assign "rnd" (.lit 0),   -- 85
      .br (.lt (.var "rnd") (.var "lim")) 108,   -- 86
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 101,   -- 87
      .assign "next" (.sym "THREAD_NONE" 0),   -- 88
      .choose "pt" (.lit 12),   -- 89
      .assign "pt" (.add (.var "pt") (.lit 1)),   -- 90
      .choose "pq" (.lit 4),   -- 91
      .load "mem" (Ref.at "inq" (.var "pt")),   -- 92
      .br (.eq (.var "mem") (.add (.var "pq") (.lit 1))) 100,   -- 93
      .cas "old" (Ref.at "state" (.var "pt")) (.lit 2) (.lit 1),   -- 94
      .br (.eq (.var "old") (.lit 2)) 99,   -- 95
      .store (Ref.at "inq" (.var "pt")) (.lit 0),   -- 96
      .assign "next" (.var "pt"),   -- 97
      .jmp 99,   -- 98
      .jmp 100,   -- 99
      .jmp 101,   -- 100
      .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 101
      .br (.eq (.var "rnd") (.lit 1)) 105,   -- 102
      .assign "q" (.var "me"),   -- 103
      .jmp 107,   -- 104
      .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 105
      .assign "off" (.add (.var "off") (.lit 1)),   -- 106
      .jmp 86,   -- 107
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 125,   -- 108
      .assign "keep" (.lit 0),   -- 109
      .br (.eq (.var "cur") (.var "idl")) 113,   -- 110
      .assign "keep" (.lit 1),   -- 111
      .jmp 113,   -- 112
      .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 116,   -- 113
      .assign "keep" (.lit 1),   -- 114
      .jmp 116,   -- 115
      .br (.eq (.var "keep") (.lit 1)) 122,   -- 116
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 117
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 118
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 119
      .assign "dosw" (.lit 0),   -- 120
      .jmp 124,   -- 121
      .assign "next" (.var "idl"),   -- 122
      .assign "dosw" (.lit 1),   -- 123
      .jmp 126,   -- 124
      .assign "dosw" (.lit 1),   -- 125
      .br (.eq (.var "dosw") (.lit 1)) 160,   -- 126
      .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 127
      .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 128
      .store (Ref.at "next" (.var "me")) (.var "next"),   -- 129
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 130
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 131
      .switch (.var "cur") (.var "next"),   -- 132
      .br (.eq (.var "fresh") (.lit 1)) 137,   -- 133
      .assign "self" (.var "t"),   -- 134
      .assign "fresh" (.lit 0),   -- 135
      .jmp 137,   -- 136
      .assign "me" .cpu,   -- 137
      .load "p" (Ref.at "prev" (.var "me")),   -- 138
      .load "pst" (Ref.at "prevst" (.var "me")),   -- 139
      .load "n" (Ref.at "next" (.var "me")),   -- 140
      .load "idl" (Ref.at "idle" (.var "me")),   -- 141
      .br (.eq (.var "p") (.var "idl")) 145,   -- 142
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 143
      .jmp 158,   -- 144
      .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 150,   -- 145
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 146
      .store (Ref.at "inq" (.var "p")) (.add (.var "me") (.lit 1)),   -- 147
      .store (Ref.at "state" (.var "p")) (.lit 2),   -- 148
      .jmp 158,   -- 149
      .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 150
      .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 151
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 152
      .load "lk" (Ref.at "blk" (.var "me")),   -- 153
      .br (.ne (.var "lk") (.lit 0)) 158,   -- 154
      .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 155
      .prim "sq_serve",   -- 156
      .jmp 158,   -- 157
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 158
      .jmp 160,   -- 159
      .prim "thread_exit_returned",   -- 160
      .br .tt 163,   -- 161
      .jmp 161,   -- 162
      .jmp 270,   -- 163
      .jmp 168,   -- 164
      .assign "st" (.lit 2),   -- 165
      .choose "sq" (.lit 3),   -- 166
      .store (Ref.at "blk" .cpu) (.var "sq"),   -- 167
      .jmp 169,   -- 168
      .assign "me" .cpu,   -- 169
      .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 170
      .load "cur" (Ref.at "current" (.var "me")),   -- 171
      .load "idl" (Ref.at "idle" (.var "me")),   -- 172
      .choose "more" (.lit 2),   -- 173
      .br (.eq (.var "more") (.lit 1)) 187,   -- 174
      .choose "t" (.lit 8),   -- 175
      .assign "t" (.add (.var "t") (.lit 5)),   -- 176
      .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 177
      .br (.eq (.var "old") (.lit 0)) 185,   -- 178
      .assign "fresh" (.lit 1),   -- 179
      .ctxinit (.var "t") 243,   -- 180
      .assign "fresh" (.lit 0),   -- 181
      .store (Ref.at "inq" (.var "t")) (.add (.var "me") (.lit 1)),   -- 182
      .store (Ref.at "state" (.var "t")) (.lit 2),   -- 183
      .jmp 185,   -- 184
      .choose "more" (.lit 2),   -- 185
      .jmp 174,   -- 186
      .choose "nc" (.lit 5),   -- 187
      .assign "lim" (.lit 2),   -- 188
      .br (.eq (.var "cur") (.var "idl")) 192,   -- 189
      .assign "lim" (.add (.var "nc") (.lit 1)),   -- 190
      .jmp 192,   -- 191
      .assign "next" (.sym "THREAD_NONE" 0),   -- 192
      .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 193
      .assign "off" (.lit 1),   -- 194
      .assign "rnd" (.lit 0),   -- 195
      .br (.lt (.var "rnd") (.var "lim")) 218,   -- 196
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 211,   -- 197
      .assign "next" (.sym "THREAD_NONE" 0),   -- 198
      .choose "pt" (.lit 12),   -- 199
      .assign "pt" (.add (.var "pt") (.lit 1)),   -- 200
      .choose "pq" (.lit 4),   -- 201
      .load "mem" (Ref.at "inq" (.var "pt")),   -- 202
      .br (.eq (.var "mem") (.add (.var "pq") (.lit 1))) 210,   -- 203
      .cas "old" (Ref.at "state" (.var "pt")) (.lit 2) (.lit 1),   -- 204
      .br (.eq (.var "old") (.lit 2)) 209,   -- 205
      .store (Ref.at "inq" (.var "pt")) (.lit 0),   -- 206
      .assign "next" (.var "pt"),   -- 207
      .jmp 209,   -- 208
      .jmp 210,   -- 209
      .jmp 211,   -- 210
      .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 211
      .br (.eq (.var "rnd") (.lit 1)) 215,   -- 212
      .assign "q" (.var "me"),   -- 213
      .jmp 217,   -- 214
      .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 215
      .assign "off" (.add (.var "off") (.lit 1)),   -- 216
      .jmp 196,   -- 217
      .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 235,   -- 218
      .assign "keep" (.lit 0),   -- 219
      .br (.eq (.var "cur") (.var "idl")) 223,   -- 220
      .assign "keep" (.lit 1),   -- 221
      .jmp 223,   -- 222
      .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 226,   -- 223
      .assign "keep" (.lit 1),   -- 224
      .jmp 226,   -- 225
      .br (.eq (.var "keep") (.lit 1)) 232,   -- 226
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 227
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 228
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 229
      .assign "dosw" (.lit 0),   -- 230
      .jmp 234,   -- 231
      .assign "next" (.var "idl"),   -- 232
      .assign "dosw" (.lit 1),   -- 233
      .jmp 236,   -- 234
      .assign "dosw" (.lit 1),   -- 235
      .br (.eq (.var "dosw") (.lit 1)) 270,   -- 236
      .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 237
      .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 238
      .store (Ref.at "next" (.var "me")) (.var "next"),   -- 239
      .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 240
      .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 241
      .switch (.var "cur") (.var "next"),   -- 242
      .br (.eq (.var "fresh") (.lit 1)) 247,   -- 243
      .assign "self" (.var "t"),   -- 244
      .assign "fresh" (.lit 0),   -- 245
      .jmp 247,   -- 246
      .assign "me" .cpu,   -- 247
      .load "p" (Ref.at "prev" (.var "me")),   -- 248
      .load "pst" (Ref.at "prevst" (.var "me")),   -- 249
      .load "n" (Ref.at "next" (.var "me")),   -- 250
      .load "idl" (Ref.at "idle" (.var "me")),   -- 251
      .br (.eq (.var "p") (.var "idl")) 255,   -- 252
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 253
      .jmp 268,   -- 254
      .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 260,   -- 255
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 256
      .store (Ref.at "inq" (.var "p")) (.add (.var "me") (.lit 1)),   -- 257
      .store (Ref.at "state" (.var "p")) (.lit 2),   -- 258
      .jmp 268,   -- 259
      .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 260
      .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 261
      .store (Ref.at "current" (.var "me")) (.var "n"),   -- 262
      .load "lk" (Ref.at "blk" (.var "me")),   -- 263
      .br (.ne (.var "lk") (.lit 0)) 268,   -- 264
      .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 265
      .prim "sq_serve",   -- 266
      .jmp 268,   -- 267
      .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 268
      .jmp 270,   -- 269
      .jmp 6   -- 270
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by
  decide

set_option maxRecDepth 16000 in
theorem prog_length : progL.length = 271 := by decide

/-! ## The map onto the scheduler loop -/

/-- A concrete pc as a pc of scheduler/loop.lean's program. -/
def phi (p : Nat) : Nat :=
  if p ≤ 6 then p else if p ≤ 36 then 7 else if p ≤ 41 then p - 29 else if p ≤ 55 then 13
  else if p ≤ 159 then p - 42 else if p ≤ 163 then 118 else if p = 164 then 16
  else if p ≤ 269 then p - 152 else if p = 270 then 118 else 119

/-- The words of this module; every other word is the scheduler's. -/
def keepW (w : String) : Bool :=
  !(w == "dead" || w == "zombies" || w == "reap_next" || w == "reaping" || w == "reap_busy")

/-- The locals of this module; every other local is the scheduler's. -/
def keepL (x : String) : Bool :=
  !(x == "role" || x == "rb" || x == "rmore" || x == "rz" || x == "rgo" || x == "rseen" ||
    x == "rn" || x == "ex" || x == "xt" || x == "xold" || x == "xseen")

def rm : RMap := { keepW := keepW, keepL := keepL, φ := phi }

def allAt (f : Nat → Instr → Bool) (ps : List Nat) : Bool :=
  ps.all fun p => match progL[p]? with
    | some i => f p i
    | none => false

theorem allAt_mem {f : Nat → Instr → Bool} {ps : List Nat} (h : allAt f ps = true) {p : Nat}
    (hp : p ∈ ps) : ∃ ins, prog[p]? = some ins ∧ f p ins = true := by
  have := List.all_eq_true.1 h p hp
  rw [prog_eq]
  cases hq : progL[p]? with
  | none => rw [hq] at this; simp at this
  | some ins => rw [hq] at this; exact ⟨ins, rfl, this⟩

/-- The pcs with no step of the scheduler's: thread_reap, the exit's
push, the return that does not happen. -/
def Spcs : List Nat := List.range' 7 29 ++ List.range' 42 13 ++ [160, 161, 162, 163, 164]

/-- The pcs that are the scheduler's instruction. -/
def Mpcs : List Nat :=
  List.range' 0 7 ++ List.range' 36 6 ++ [57, 58] ++ List.range' 59 11 ++ List.range' 71 61 ++
  List.range' 133 27 ++ List.range' 165 15 ++ List.range' 181 61 ++ List.range' 243 28

set_option maxRecDepth 100000 in
theorem tblS : allAt (stutterOK rm) Spcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tblM : allAt (matchOK rm Scheduler.Loop.prog) Mpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every pc is in a class or argued by name: the exit's `st` and
`sq` (55, 56), the two preparations (70, 180), the two switches. -/
theorem cover : ∀ p, p < 271 →
    p ∈ Spcs ∨ p ∈ Mpcs ∨ p = 55 ∨ p = 56 ∨ p = 70 ∨ p = 180 ∨ p = 132 ∨ p = 242 := by
  decide +kernel

/-! ## The simulation

Every state of this program is, with its own words and locals
dropped and its pcs mapped by `phi`, a state of scheduler/loop.lean's
program (model/Sim.lean). So the scheduler's invariant holds of it,
and nothing of loop.lean is proved again. -/

variable {n : Nat}

/-- The instruction writes kept words and kept locals only. -/
def writesKept (m : RMap) : Instr → Bool
  | .assign x _ | .load x _ | .choose x _ => m.keepL x
  | .store r _ => m.keepW r.name
  | .fetchAdd x r _ | .xchg x r _ | .cas x r _ _ => m.keepL x && m.keepW r.name
  | _ => true

/-- A state in which every dropped word and local is 0. -/
structure Clean (m : RMap) (s : Sys n) : Prop where
  g : m.store s.g = s.g
  l : ∀ k, m.locals (s.cpu k).l = (s.cpu k).l
  x : ∀ t, m.locals (s.ctx t).l = (s.ctx t).l

theorem Clean.proj {m : RMap} {s : Sys n} (h : Clean m s) : m.projS s = s := by
  refine Sys.ext' h.g ?_ ?_
  · funext k; exact Cpu.ext' rfl rfl (h.l k)
  · funext t; show ({ pc := (s.ctx t).pc, l := m.locals (s.ctx t).l } : Ctxt) = s.ctx t
    rw [h.x t]

theorem clean_init (m : RMap) : Clean m (init n) where
  g := by funext w i; simp [RMap.store, init]
  l := fun k => by funext x; simp [RMap.locals, init]
  x := fun t => by funext x; simp [RMap.locals, init]

theorem locals_upd_fix {m : RMap} {l : String → Nat} (h : m.locals l = l) {x : String}
    (hx : m.keepL x = true) (v : Nat) : m.locals (upd l x v) = upd l x v := by
  rw [m.locals_upd_kept hx, h]

theorem store_set_fix {m : RMap} {g : Store} (h : m.store g = g) {w : String}
    (hw : m.keepW w = true) (i v : Nat) : m.store (g.set w i v) = g.set w i v := by
  rw [m.store_set_kept hw, h]

/-- A program that writes kept state only keeps a state clean. -/
theorem clean_step {m : RMap} {P : List Instr}
    (hP : ∀ (p : Nat) (ins : Instr), P[p]? = some ins → writesKept m ins = true)
    {s : Sys n} (h : Clean m s) (k : Fin n) (v : Nat) : Clean m (step P s k v) := by
  cases hi : P[(s.cpu k).pc]? with
  | none => rw [step_none hi]; exact h
  | some ins =>
    have hw := hP _ _ hi
    have hl := h.l k
    by_cases hpl : ins.plain = true
    · rw [step_plain hi hpl]
      refine ⟨?_, ?_, h.x⟩
      · show m.store (execInstr s.g (s.cpu k) v ins).1 = _
        cases ins <;> simp only [execInstr, writesKept, Bool.and_eq_true] at hw ⊢ <;>
          first
          | exact h.g
          | exact store_set_fix h.g hw _ _
          | exact store_set_fix h.g hw.2 _ _
          | (split
             · exact store_set_fix h.g hw.2 _ _
             · exact h.g)
      · intro j
        by_cases hjk : j = k
        · subst hjk
          simp only [upd_same]
          cases ins <;> simp only [execInstr, writesKept, Bool.and_eq_true] at hw ⊢ <;>
            first
            | exact hl
            | exact locals_upd_fix hl hw _
            | exact locals_upd_fix hl hw.1 _
        · simp only [upd_ne _ _ _ _ hjk]; exact h.l j
    · cases ins <;> simp [Instr.plain] at hpl
      case switch sv ld =>
        have hx' : ∀ t, m.locals (upd s.ctx (sv.eval (s.cpu k))
            { pc := (s.cpu k).pc + 1, l := (s.cpu k).l } t).l =
            (upd s.ctx (sv.eval (s.cpu k)) { pc := (s.cpu k).pc + 1, l := (s.cpu k).l } t).l := by
          intro t
          by_cases ht : t = sv.eval (s.cpu k)
          · subst ht; simp only [upd_same]; exact hl
          · simp only [upd_ne _ _ _ _ ht]; exact h.x t
        simp only [step, hi]
        refine ⟨h.g, ?_, hx'⟩
        intro j
        by_cases hjk : j = k
        · subst hjk; simp only [upd_same]; exact hx' _
        · simp only [upd_ne _ _ _ _ hjk]; exact h.l j
      case ctxinit t p0 =>
        simp only [step, hi]
        refine ⟨h.g, ?_, ?_⟩
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp only [upd_same]; exact hl
          · simp only [upd_ne _ _ _ _ hjk]; exact h.l j
        · intro τ
          by_cases ht : τ = t.eval (s.cpu k)
          · subst ht; simp only [upd_same]; exact hl
          · simp only [upd_ne _ _ _ _ ht]; exact h.x τ

theorem clean_reach {m : RMap} {P : List Instr}
    (hP : ∀ (p : Nat) (ins : Instr), P[p]? = some ins → writesKept m ins = true)
    {s : Sys n} (h : Reach P (init n) s) : Clean m s :=
  Reach.inv (clean_init m) (fun _ k v hc => clean_step hP hc k v) h

set_option maxRecDepth 100000 in
theorem loop_writes : Scheduler.Loop.prog.all (writesKept rm) = true := by decide +kernel

theorem loop_clean {a : Sys n} (h : Reach Scheduler.Loop.prog (init n) a) : rm.projS a = a := by
  refine (clean_reach (m := rm) ?_ h).proj
  intro p ins hp
  exact List.all_eq_true.1 loop_writes ins (List.mem_of_getElem? hp)

/-- An assignment against an abstract instruction that gives the
same local the same value and falls through: the exit's `st`, a
named constant here and a literal there, and its `sq`, which is 0
here and any lock there. -/
theorem assign_rel (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v v' : Nat}
    {x : String} {e : Expr} {insA : Instr} (he : m.absS c = m.projS a)
    (h : Pc[(c.cpu k).pc]? = some (.assign x e)) (hA : Pa[(a.cpu k).pc]? = some insA)
    (hpl : insA.plain = true) (hx : m.keepL x = true)
    (hex : execInstr a.g (a.cpu k) v' insA =
      (a.g, { (a.cpu k) with pc := (a.cpu k).pc + 1, l := upd (a.cpu k).l x (e.eval (c.cpu k)) }))
    (hφ : m.φ ((c.cpu k).pc + 1) = m.φ (c.cpu k).pc + 1) :
    m.absS (step Pc c k v) = m.projS (step Pa a k v') := by
  rw [step_plain h rfl, step_plain hA hpl, hex]
  refine Sys.ext' ?_ ?_ ?_
  · show m.store c.g = m.store a.g
    exact rel_g m he
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, upd_same, execInstr]
      refine Cpu.ext' ?_ ?_ ?_
      · show m.φ ((c.cpu i).pc + 1) = (a.cpu i).pc + 1
        rw [hφ, rel_pc m he i]
      · exact (rel_id m he i).symm
      · show m.locals (upd (c.cpu i).l x _) = m.locals (upd (a.cpu i).l x _)
        rw [m.locals_upd_kept hx, m.locals_upd_kept hx, rel_locals m he i]
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik]; exact rel_cpu m he i
  · funext t; exact rel_ctx m he t

theorem loop_at {p : Nat} {ins : Instr} (h : Scheduler.Loop.prog[p]? = some ins) {a : Sys n}
    {k : Fin n} (hp : (a.cpu k).pc = p) : Scheduler.Loop.prog[(a.cpu k).pc]? = some ins := by
  rw [hp]; exact h

/-- One step of this program is no step or one step of the scheduler
loop's. -/
theorem sim_step {c a : Sys n} (he : rm.absS c = rm.projS a) (k : Fin n) (v : Nat) :
    ∃ a', (a' = a ∨ ∃ v', a' = step Scheduler.Loop.prog a k v') ∧
      rm.absS (step prog c k v) = rm.projS a' := by
  have hpc := rel_pc rm he k
  by_cases hlt : (c.cpu k).pc < 271
  · rcases cover _ hlt with h | h | h | h | h | h | h | h
    · obtain ⟨ins, hins, hs⟩ := allAt_mem tblS h
      exact ⟨a, Or.inl rfl, stutter_rel rm he hins hs⟩
    · obtain ⟨ins, hins, hm⟩ := allAt_mem tblM h
      obtain ⟨insA, hA, hk⟩ := matchOK_abs hm
      exact ⟨_, Or.inr ⟨v, rfl⟩, match_rel rm he hins hm (loop_at hA hpc) hk⟩
    · have hins : prog[(c.cpu k).pc]? = some (.assign "st" (.sym "SCHED_BLOCK" 2)) := by
        rw [h, prog_eq]; rfl
      have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.assign "st" (.lit 2)) :=
        loop_at (p := 13) (by decide +kernel) (by rw [hpc, h]; rfl)
      exact ⟨_, Or.inr ⟨0, rfl⟩, assign_rel rm he hins hA rfl rfl rfl (by rw [h]; rfl)⟩
    · have hins : prog[(c.cpu k).pc]? = some (.assign "sq" (.lit 0)) := by
        rw [h, prog_eq]; rfl
      have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.choose "sq" (.lit 3)) :=
        loop_at (p := 14) (by decide +kernel) (by rw [hpc, h]; rfl)
      exact ⟨_, Or.inr ⟨0, rfl⟩, assign_rel rm he hins hA rfl rfl rfl (by rw [h]; rfl)⟩
    · have hins : prog[(c.cpu k).pc]? = some (.ctxinit (.var "t") 243) := by
        rw [h, prog_eq]; rfl
      have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.ctxinit (.var "t") 91) :=
        loop_at (p := 28) (by decide +kernel) (by rw [hpc, h]; rfl)
      exact ⟨_, Or.inr ⟨v, rfl⟩, ctxinit_rel rm he hins hA rfl rfl (by rw [h]; rfl)⟩
    · have hins : prog[(c.cpu k).pc]? = some (.ctxinit (.var "t") 243) := by
        rw [h, prog_eq]; rfl
      have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.ctxinit (.var "t") 91) :=
        loop_at (p := 28) (by decide +kernel) (by rw [hpc, h]; rfl)
      exact ⟨_, Or.inr ⟨v, rfl⟩, ctxinit_rel rm he hins hA rfl rfl (by rw [h]; rfl)⟩
    · have hins : prog[(c.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
        rw [h, prog_eq]; rfl
      have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) :=
        loop_at (p := 90) (by decide +kernel) (by rw [hpc, h]; rfl)
      exact ⟨_, Or.inr ⟨v, rfl⟩, switch_rel rm he hins hA rfl rfl (by rw [h]; rfl)⟩
    · have hins : prog[(c.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
        rw [h, prog_eq]; rfl
      have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) :=
        loop_at (p := 90) (by decide +kernel) (by rw [hpc, h]; rfl)
      exact ⟨_, Or.inr ⟨v, rfl⟩, switch_rel rm he hins hA rfl rfl (by rw [h]; rfl)⟩
  · have hnone : prog[(c.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
    exact ⟨a, Or.inl rfl, by rw [step_none hnone]; exact he⟩

/-- The abstraction of a reachable state is a state the scheduler
loop reaches. -/
theorem sim {s : Sys n} (h : Reach prog (init n) s) :
    Reach Scheduler.Loop.prog (init n) (rm.absS s) := by
  have key : ∃ a, Reach Scheduler.Loop.prog (init n) a ∧ rm.absS s = rm.projS a := by
    refine sim_reach (Rel := fun c a => rm.absS c = rm.projS a) ?_ ?_ h
    · refine Sys.ext' rfl ?_ ?_
      · funext i; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, init, rm, phi]
      · funext t; simp [RMap.absS, RMap.projS, RMap.absT, RMap.projT, init, rm, phi]
    · intro c a k v _ ha hrel
      obtain ⟨a', ha', he'⟩ := sim_step hrel k v
      rcases ha' with rfl | ⟨v', rfl⟩
      · exact ⟨_, ha, he'⟩
      · exact ⟨_, Reach.next k v' ha, he'⟩
  obtain ⟨a, ha, he⟩ := key
  rw [he, loop_clean ha]; exact ha

/-- The scheduler's invariant, of this program's states. -/
theorem sched_inv {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) :
    Scheduler.Loop.Inv (rm.absS s) :=
  Scheduler.Loop.inv_reach hn (sim h)

end Threads.Life
