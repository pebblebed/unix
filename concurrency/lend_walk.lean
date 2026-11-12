-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics
import concurrency.corelock
import concurrency.lend

/-!
# concurrency/lend_walk.lean

Lending's walk (PLAN.md, "Lending", (b)): a thread about to sleep on
a lock lends its level to the lock's owner, and if that owner is
itself asleep on another lock, raises it there and lends to that
lock's owner, and so on along the chain of blocked owners.

A CHECKPOINT (HACKING.md): this file states the program, its listing
(`prog_eq`) and that it has no plain store (`prog_storeFree`), and
nothing else. No invariant and no theorem about the walk yet.
concurrency/lend_walk_sim.py runs the program on random schedules
and checks what the invariant will state; that is evidence, not
proof. Owed, in this order: the invariant and its step theorem;
termination within NLOCKS hops; the lock order (a chain lock is
waited for only while holding chains of lower index, at most two
held); what a finished walk leaves true at each hop.

    lend_walk(l, p)   the caller is enrolled on lock l at level p and
                      holds l's chain lock, which it keeps to its
                      sleep. At each hop x, starting at l, under x's
                      chain lock: read the owner of x; none, stop.
                      lend_inherit(turnstile of x, owner, p); if it
                      refuses, the turnstile still lends to an owner
                      that has cleared the owner word and not yet
                      reached its lend_waive, and a thread has taken
                      the lock since: lend_waive, then lend_inherit
                      again (lend_walk_sim.py found the case). Read
                      the lock the owner sleeps on; none, stop.
                      Release x's chain unless it is l's, take that
                      lock's chain, and under it: if the owner still
                      sleeps there at a level worse than p, move it
                      to level p (turnstile_change_pri) and go on
                      from that lock; otherwise stop.

So the walk holds its caller's chain throughout and at most one more:
the hop's. The hop's chain is released before the next is taken, not
after. Nothing is lost by the gap: each hop's facts are read again
under that hop's own chain lock, and a level lent to a thread that
has moved on in the meantime is given back by its release
(lend_waive), under the same chain lock that lent it.

The order of two reads is the design, and the simulator fails
without it. A blocker writes `on[self]` before it reads its own
effective priority from the counts (lend_epri), and a lender adds to
the owner's counts (lend_inherit) before it reads `on[owner]`. So of
a thread going to sleep and a thread lending to it, one sees the
other: the sleeper enrols at the level lent, or the lender finds it
enrolled and raises it. All four are read-modify-writes or loads
after one; the program has no plain store.

The world around the walk is a test's: locks 1..NLOCKS in rank
order, a thread taking only locks above those it holds (so a thread
asleep on a lock holds only lower ones, and the walk's chain indexes
ascend: adaptive.h's classes give the kernel's locks this order);
lock l's chain and turnstile are l; a release clears the owner and
then, under the chain lock, calls lend_waive and wakes every sleeper
(the adaptive lock wakes one, and the others' claim on the next
owner is "Priority is lent"'s third case, not this module's). The
turnstile's queue is its level word alone: turnstile_change_pri is
the exchange of `tpri` here and turnstile2.lean's body in the
kernel. lend_inherit, lend_waive and lend_epri are lend.lean's
bodies, inlined by `call`.
-/

set_option warningAsError true

namespace Concurrency.LendWalk
open Model

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def WAKING   : Nat := 3
/-- Threads are 1..NTHREADS, one per CPU. -/
def NTHREADS : Nat := 4
def NT1 : Nat := NTHREADS + 1
/-- Locks are 1..NLOCKS, in rank order: a thread takes only a lock
numbered above every lock it holds. Lock `l`'s chain is `l`, and its
turnstile is turnstile `l`. -/
def NLOCKS : Nat := 3
def NPRIO : Nat := Concurrency.Lend.NPRIO

def cNONE : Expr := .sym "THREAD_NONE" 0

def ownerOf (l : Expr) : Ref := Ref.at "owner" l
def belowOf (l : Expr) : Ref := Ref.at "below" l
def onOf (t : Expr) : Ref := Ref.at "on" t
def tpriOf (t : Expr) : Ref := Ref.at "tpri" t
def baseOf (t : Expr) : Ref := Ref.at "base" t
def stateOf (t : Expr) : Ref := Ref.at "state" t
def lkNext (c : Expr) : Ref := Ref.at "lk_next" c
def lkOwner (c : Expr) : Ref := Ref.at "lk_owner" c

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- Chain `ch`'s lock, concurrency/corelock.lean inlined. -/
def chainAcquire : Stmt :=
  .call "corelock_acquire(SQ_LOCK(ch))"
    (Concurrency.CoreLock.acquire (lkNext (.var "ch")) (lkOwner (.var "ch")) "tk" "sv")
def chainRelease : Stmt :=
  .call "corelock_release(SQ_LOCK(ch))" (Concurrency.CoreLock.release (lkOwner (.var "ch")))

/-- Release the chain of the hop the walk stands at, unless it is the
caller's own, which the caller keeps. -/
def dropHop : Stmt :=
  .ite (.ne (.var "x") (.var "l")) (.seq (.assign "ch" (.var "x")) chainRelease) .skip

/-- `lend_walk(l, p)`: the caller is enrolled on lock `l` at level
`p` and holds `l`'s chain lock, which it keeps. Lend `p` to the owner
of `l`; if that owner is itself asleep on a lock, at a level worse
than `p`, move it to level `p` there and lend `p` to that lock's
owner; and so on. -/
def walk : Stmt := .block (seqs [
  .assign "x" (.var "l"),
  .«while» .tt (seqs [
    .load "o" (ownerOf (.var "x")),
    .ite (.eq (.var "o") cNONE) (.seq dropHop .ret) .skip,
    .assign "ts" (.var "x"),
    .assign "t" (.var "o"),
    .call "ok = lend_inherit(ts, t, p)" Concurrency.Lend.inherit,
    .ite (.eq (.var "ok") (.lit 0))
      (seqs [.call "lend_waive(ts)" Concurrency.Lend.waive,
             .assign "t" (.var "o"),
             .call "ok = lend_inherit(ts, t, p)" Concurrency.Lend.inherit])
      .skip,
    .load "l2" (onOf (.var "o")),
    dropHop,
    .ite (.eq (.var "l2") (.lit 0)) .ret .skip,
    .assign "ch" (.var "l2"),
    chainAcquire,
    .load "m" (onOf (.var "o")),
    .ite (.ne (.var "m") (.var "l2")) (.seq chainRelease .ret) .skip,
    .load "q" (tpriOf (.var "o")),
    .ite (.lt (.var "p") (.var "q")) .skip (.seq chainRelease .ret),
    .call "turnstile_change_pri(l2, o, p)" (.xchg "_" (tpriOf (.var "o")) (.var "p")),
    .assign "x" (.var "l2")])])

/-- The block path around the walk, abstracted: enrol (the `on` word
first, then the level, read from the counts after it), walk, publish
BLOCKED, serve the chain lock, sleep until woken. The woken thread
clears its own `on` word before it runs on. In the kernel the pop
has cleared it already, under the chain lock, before the wake; that
is the turnstile's to prove (turnstile2), and this exchange stands
for it here, so that this module's invariant can say "a thread whose
`on` word names a lock is in its block path" without the pop's
proof. -/
def blockOn : Stmt := seqs [
  .xchg "_" (onOf (.var "self")) (.var "l"),
  .assign "t" (.var "self"),
  .load "b" (baseOf (.var "self")),
  .call "r = lend_epri(t, b)" Concurrency.Lend.scan,
  .assign "p" (.var "r"),
  .xchg "_" (tpriOf (.var "self")) (.var "p"),
  walk,
  .xchg "_" (stateOf (.var "self")) (.lit BLOCKED),
  .assign "ch" (.var "l"),
  chainRelease,
  .load "st" (stateOf (.var "self")),
  .«while» (.eq (.var "st") (.lit BLOCKED))
    (.seq (.prim "pause") (.load "st" (stateOf (.var "self")))),
  .xchg "_" (onOf (.var "self")) (.lit 0),
  .xchg "_" (stateOf (.var "self")) (.lit RUNNING)]

/-- Record a lock taken: it goes on top of the thread's stack. -/
def push : Stmt :=
  .seq (.xchg "_" (belowOf (.var "l")) (.var "top")) (.assign "top" (.var "l"))

/-- Take lock `l`, above every lock held, or block on it. -/
def take : Stmt := seqs [
  .cas "old" (ownerOf (.var "l")) cNONE (.var "self"),
  .ite (.eq (.var "old") cNONE) push (seqs [
    .assign "ch" (.var "l"),
    chainAcquire,
    .cas "old" (ownerOf (.var "l")) cNONE (.var "self"),
    .ite (.eq (.var "old") cNONE) (.seq chainRelease push) blockOn])]

/-- Release the top lock: clear the owner, then under the chain lock
stop its turnstile lending and wake every thread asleep on it. The
lock below it on the stack is read while the lock is still held: the
word is the next owner's once the owner word is clear. -/
def release : Stmt := seqs [
  .assign "l" (.var "top"),
  .load "nb" (belowOf (.var "l")),
  .xchg "_" (ownerOf (.var "l")) cNONE,
  .assign "ch" (.var "l"),
  chainAcquire,
  .assign "ts" (.var "l"),
  .call "lend_waive(ts)" Concurrency.Lend.waive,
  .assign "w" (.lit 1),
  .«while» (.lt (.var "w") (.lit NT1)) (seqs [
    .load "m" (onOf (.var "w")),
    .ite (.eq (.var "m") (.var "l"))
      (.seq (.xchg "_" (onOf (.var "w")) (.lit 0))
            (.cas "wo" (stateOf (.var "w")) (.lit BLOCKED) (.lit WAKING)))
      .skip,
    .assign "w" (.add (.var "w") (.lit 1))]),
  chainRelease,
  .assign "top" (.var "nb")]

/-- What every CPU in the proof runs, forever: its thread, of some
base priority, takes a lock above those it holds, blocking and
walking if it is held, or releases the last lock it took. -/
def test : Stmt :=
  seqs [
    .assign "self" (.add .cpu (.lit 1)),
    .choose "p" (.lit NPRIO),
    .xchg "_" (baseOf (.var "self")) (.var "p"),
    .xchg "_" (stateOf (.var "self")) (.lit RUNNING),
    .«while» .tt (seqs [
      .choose "op" (.lit 2),
      .ite (.eq (.var "op") (.lit 0))
        (seqs [.choose "l" (.lit NLOCKS),
               .assign "l" (.add (.var "l") (.lit 1)),
               .ite (.lt (.var "top") (.var "l")) take .skip])
        (.ite (.eq (.var "top") (.lit 0)) .skip release)])]

def prog : List Instr := compile test 0

set_option maxRecDepth 20000 in
theorem prog_length : prog.length = 188 := by decide

set_option maxRecDepth 20000 in
theorem prog_eq : prog =
    [
      .assign "self" (.add .cpu (.lit 1)),   -- 0
      .choose "p" (.lit 4),   -- 1
      .xchg "_" (Ref.at "base" (.var "self")) (.var "p"),   -- 2
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3
      .br .tt 188,   -- 4
      .choose "op" (.lit 2),   -- 5
      .br (.eq (.var "op") (.lit 0)) 152,   -- 6
      .choose "l" (.lit 3),   -- 7
      .assign "l" (.add (.var "l") (.lit 1)),   -- 8
      .br (.lt (.var "top") (.var "l")) 151,   -- 9
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 10
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 15,   -- 11
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 12
      .assign "top" (.var "l"),   -- 13
      .jmp 150,   -- 14
      .assign "ch" (.var "l"),   -- 15
      .prim "preempt_disable",   -- 16
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 17
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 18
      .br (.ne (.var "sv") (.var "tk")) 23,   -- 19
      .prim "pause",   -- 20
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 21
      .jmp 19,   -- 22
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 23
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 30,   -- 24
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 25
      .prim "preempt_enable",   -- 26
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 27
      .assign "top" (.var "l"),   -- 28
      .jmp 150,   -- 29
      .xchg "_" (Ref.at "on" (.var "self")) (.var "l"),   -- 30
      .assign "t" (.var "self"),   -- 31
      .load "b" (Ref.at "base" (.var "self")),   -- 32
      .assign "q" (.lit 0),   -- 33
      .br (.lt (.var "q") (.var "b")) 43,   -- 34
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 35
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 36
      .br (.ne (.var "bk") (.var "ln")) 41,   -- 37
      .assign "r" (.var "q"),   -- 38
      .jmp 44,   -- 39
      .jmp 41,   -- 40
      .assign "q" (.add (.var "q") (.lit 1)),   -- 41
      .jmp 34,   -- 42
      .assign "r" (.var "b"),   -- 43
      .assign "p" (.var "r"),   -- 44
      .xchg "_" (Ref.at "tpri" (.var "self")) (.var "p"),   -- 45
      .assign "x" (.var "l"),   -- 46
      .br .tt 139,   -- 47
      .load "o" (Ref.at "owner" (.var "x")),   -- 48
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 57,   -- 49
      .br (.ne (.var "x") (.var "l")) 55,   -- 50
      .assign "ch" (.var "x"),   -- 51
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 52
      .prim "preempt_enable",   -- 53
      .jmp 55,   -- 54
      .jmp 139,   -- 55
      .jmp 57,   -- 56
      .assign "ts" (.var "x"),   -- 57
      .assign "t" (.var "o"),   -- 58
      .load "i" (Ref.at "inh" (.var "ts")),   -- 59
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 64,   -- 60
      .assign "ok" (.lit 0),   -- 61
      .jmp 77,   -- 62
      .jmp 64,   -- 63
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 69,   -- 64
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 65
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 66
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 67
      .jmp 75,   -- 68
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 69
      .br (.lt (.var "p") (.var "e")) 75,   -- 70
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 71
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 72
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 73
      .jmp 75,   -- 74
      .prim "lend_changed",   -- 75
      .assign "ok" (.lit 1),   -- 76
      .br (.eq (.var "ok") (.lit 0)) 107,   -- 77
      .load "i" (Ref.at "inh" (.var "ts")),   -- 78
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 82,   -- 79
      .jmp 87,   -- 80
      .jmp 82,   -- 81
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 82
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 83
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1),   -- 84
      .assign "t" (.var "i"),   -- 85
      .prim "lend_changed",   -- 86
      .assign "t" (.var "o"),   -- 87
      .load "i" (Ref.at "inh" (.var "ts")),   -- 88
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 93,   -- 89
      .assign "ok" (.lit 0),   -- 90
      .jmp 106,   -- 91
      .jmp 93,   -- 92
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 98,   -- 93
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 94
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 95
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 96
      .jmp 104,   -- 97
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 98
      .br (.lt (.var "p") (.var "e")) 104,   -- 99
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 100
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 101
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 102
      .jmp 104,   -- 103
      .prim "lend_changed",   -- 104
      .assign "ok" (.lit 1),   -- 105
      .jmp 107,   -- 106
      .load "l2" (Ref.at "on" (.var "o")),   -- 107
      .br (.ne (.var "x") (.var "l")) 113,   -- 108
      .assign "ch" (.var "x"),   -- 109
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 110
      .prim "preempt_enable",   -- 111
      .jmp 113,   -- 112
      .br (.eq (.var "l2") (.lit 0)) 116,   -- 113
      .jmp 139,   -- 114
      .jmp 116,   -- 115
      .assign "ch" (.var "l2"),   -- 116
      .prim "preempt_disable",   -- 117
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 118
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 119
      .br (.ne (.var "sv") (.var "tk")) 124,   -- 120
      .prim "pause",   -- 121
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 122
      .jmp 120,   -- 123
      .load "m" (Ref.at "on" (.var "o")),   -- 124
      .br (.ne (.var "m") (.var "l2")) 130,   -- 125
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 126
      .prim "preempt_enable",   -- 127
      .jmp 139,   -- 128
      .jmp 130,   -- 129
      .load "q" (Ref.at "tpri" (.var "o")),   -- 130
      .br (.lt (.var "p") (.var "q")) 133,   -- 131
      .jmp 136,   -- 132
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 133
      .prim "preempt_enable",   -- 134
      .jmp 139,   -- 135
      .xchg "_" (Ref.at "tpri" (.var "o")) (.var "p"),   -- 136
      .assign "x" (.var "l2"),   -- 137
      .jmp 47,   -- 138
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 139
      .assign "ch" (.var "l"),   -- 140
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 141
      .prim "preempt_enable",   -- 142
      .load "st" (Ref.at "state" (.var "self")),   -- 143
      .br (.eq (.var "st") (.lit 0)) 148,   -- 144
      .prim "pause",   -- 145
      .load "st" (Ref.at "state" (.var "self")),   -- 146
      .jmp 144,   -- 147
      .xchg "_" (Ref.at "on" (.var "self")) (.lit 0),   -- 148
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 149
      .jmp 151,   -- 150
      .jmp 187,   -- 151
      .br (.eq (.var "top") (.lit 0)) 154,   -- 152
      .jmp 187,   -- 153
      .assign "l" (.var "top"),   -- 154
      .load "nb" (Ref.at "below" (.var "l")),   -- 155
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 156
      .assign "ch" (.var "l"),   -- 157
      .prim "preempt_disable",   -- 158
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 159
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 160
      .br (.ne (.var "sv") (.var "tk")) 165,   -- 161
      .prim "pause",   -- 162
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 163
      .jmp 161,   -- 164
      .assign "ts" (.var "l"),   -- 165
      .load "i" (Ref.at "inh" (.var "ts")),   -- 166
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 170,   -- 167
      .jmp 175,   -- 168
      .jmp 170,   -- 169
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 170
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 171
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1),   -- 172
      .assign "t" (.var "i"),   -- 173
      .prim "lend_changed",   -- 174
      .assign "w" (.lit 1),   -- 175
      .br (.lt (.var "w") (.lit 5)) 184,   -- 176
      .load "m" (Ref.at "on" (.var "w")),   -- 177
      .br (.eq (.var "m") (.var "l")) 182,   -- 178
      .xchg "_" (Ref.at "on" (.var "w")) (.lit 0),   -- 179
      .cas "wo" (Ref.at "state" (.var "w")) (.lit 0) (.lit 3),   -- 180
      .jmp 182,   -- 181
      .assign "w" (.add (.var "w") (.lit 1)),   -- 182
      .jmp 176,   -- 183
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 184
      .prim "preempt_enable",   -- 185
      .assign "top" (.var "nb"),   -- 186
      .jmp 4   -- 187
    ] := by
  decide

set_option maxRecDepth 20000 in
/-- Every write is a read-modify-write. -/
theorem prog_storeFree : storeFree prog = true := by decide

end Concurrency.LendWalk
