-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.corelock
import threads.threads_max

/-!
# threads/thread_alloc.lean

The thread cache (threads/INVARIANTS.md, "Thread cache", "Creation
never blocks"; thread.h): the units no thread is using, a list under
the core lock tcache, with thread_alloc and thread_free around it.
Written in `model/Lang.lean`; this module is the program,
thread_alloc_list.lean the list as a chain, thread_alloc_inv.lean
the invariant and the three sections as sequential runs,
thread_alloc_step.lean the step theorem and the theorems,
thread_alloc_cap.lean the cap on live threads (the count's
invariant), thread_alloc_tso.lean the same under x86-TSO and
thread_alloc_gen.lean the printer of `thread_alloc.c`.

The structure. A record `t` (a `struct thread *` in the C, a number
here, 0 THREAD_NONE) has one word the cache writes: `cnext[t]`, the
C's `reap_next`. `chead` is the first cached unit and `cfree` their
count; `clive` (`thread_live`) is the number of live threads, the
records handed out and not yet taken back. All four are under the
core lock `(lk_next, lk_owner)`, the
ticket lock of concurrency/corelock.lean inlined by `call` (class
tcache, concurrency/LOCKORDER).

    thread_cache_push(t)   unit `t` joins the cache.
    thread_cache_pop()     the first cached unit leaves it, its link
                           cleared; THREAD_NONE when there is none.
    thread_live_take()     one more live thread, unless there are
                           `thread_cap`; answers the count it read.
    thread_live_drop()     one live thread fewer.
    thread_alloc()         a place among the live threads, or
                           THREAD_NONE at the cap; then a popped
                           unit; when there is none and the caller
                           may block (`thread_may_block()`), a new
                           one (`thread_unit_new()`, which takes the
                           slab's lock and the stack cache's); with
                           none, the place given back and
                           THREAD_NONE. A record is given its tid.
    thread_free(t)         the unit is reset (`thread_unit_reset`:
                           the record zeroed, its turnstile checked
                           idle) and pushed, and its place dropped;
                           a count for the boot harness.

What the model takes for the trusted calls. `thread_unit_new()` is
`unitNew`: a record no one has (`born[u]` 0, a ghost) becomes its
caller's in one compare-and-swap, or none does. That is the slab's
`objects_disjoint` (memory_management/slab_alloc/slab_thm.lean) and
the stack cache's and the frame allocator's like statements read as a
specification; no theorem joins the programs. `thread_may_block()`
is a `choose`; `thread_unit_reset` and `thread_unit_name` write no
word of the cache and are nothing here. There is no bad path: a
caller at the cap, or one that may not block or cannot be given
memory with the cache empty, is answered THREAD_NONE, as the test's
caller is, and goes on with no record. (Until 2026-11-15 the second
kind stopped in a primitive, `thread_cache_empty`; the kernel's own
creators now stop in scheduler/sched.c's thread_new instead, and
clone answers EAGAIN.)

The record's link is not the cache's alone. While a record is out of
the cache its `reap_next` is the zombie list's: thread_exit pushes an
exited thread through it (threads/thread_life.lean, `rnextOf`). So
the test's holder writes a chosen value to its record's link before
it frees it, and the cache's proof is of sections that touch no
record in another's hand (thread_alloc_inv.lean).

The cap. The C compares the count with the word `thread_cap`
(threads/thread.h), which the boot CPU stores once, before any
thread is made and before another CPU starts, and nothing writes
again (threads/thread_alloc_unit.c, thread_cap_init, trusted:
arch/x86_64/INVARIANTS.md). A word that no step of the program
writes is the program's parameter, as a slot arena's count is
(vm/slot_arena.lean): `prog cap` is the program whose compare is
with `cap`, printed as `thread_cap`, and every theorem of this
family is of every `cap`, the number read by no proof. The boot
keeps the word at or below THREADS_MAX (threads/threads_max.lean),
the compile-time maximum the other modules' statements name.
threads/life2.lean's program takes `take` and `allocCap`, the
statements at that maximum, under the names they had.

The test program. Every CPU, forever, one of two things. It makes a
unit and caches it, which is thread_cache_init's loop. Or it is a
thread's life as the cache sees it: thread_alloc, then, if it was
given a record, a write to the record's link, then thread_free of
exactly that record. A CPU has at most one record in hand. The
number of CPUs is any, so the CPUs in the second arm are as many
live threads as there are; thread_alloc_cap.lean counts them.

The interface with the lifetime theorem (threads/thread_life_thm.lean).
That module proves that a record reaches thread_free only after its
thread's final switch-out is published, on neither the zombie list
nor the reaper's, with one CPU there (`recycle_published`,
`recycle_unlisted`), and assumes of this one that an exiting thread's
record "is not in the cache before thread_free". This module's side:
a record handed out is in one hand and not on the cache until that
hand pushes it (`handed_once`, `cache_ok`), given that thread_free is
called with a record its caller holds, once, which is
`recycle_unlisted`'s statement of the reaper. Of a run: a record in
a hand stays in it through every step of every CPU until its
holder's push enters its section (`hand_kept`), and a record that
comes into a hand is in no other (`hand_new`), so no `thread_alloc`
returns a record between its hand-out and its holder's `thread_free`.
No program has both; what joins them is these statements.

A `call`'s text names the function whose body is the inlined
statement (model/Lang.lean).

Assumptions beyond the model. The count's `nf - 1` is a
natural-number subtraction here and the C's wraps; it is taken from a
count that is the length of a list with a unit on it (`Stable`), so
it does not; the live count's `nl - 1` is of a count of at least one
(thread_alloc_cap.lean, `drop_real`), and its `nl + 1` stays at or
below the cap. That `thread_cap` is not written while the program
runs is by reading. The semantics is sequentially consistent: the cache's
three words are plain stores under the lock and a record's link is
its holder's to store outside it, so the x86-TSO form is the
footprint form of model/DRF.lean, thread_alloc_tso.lean. One thread
per CPU, as for the core lock.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Alloc
open Model

/-! ## Constants and the program -/

/-- No thread (threads/thread.h). -/
def cNONE : Expr := .sym "THREAD_NONE" 0
/-- The records of the test: 1 to NREC. -/
def NREC : Nat := 64

def lkNext : Ref := Ref.scalar "lk_next"
def lkOwner : Ref := Ref.scalar "lk_owner"
def headR : Ref := Ref.scalar "chead"
def nfreeR : Ref := Ref.scalar "cfree"
def reapedR : Ref := Ref.scalar "reaped"
/-- The live threads' count (`thread_live`), under the lock. -/
def liveR : Ref := Ref.scalar "clive"
/-- The compile-time maximum as a cap (threads/threads_max.lean;
thread.h): threads/life2.lean's instance. -/
def cMAX : Expr := .sym "THREADS_MAX" THREADS_MAX
/-- The cap the boot fixed: the C's word `thread_cap`, the program's
parameter here. -/
def cCAP (cap : Nat) : Expr := .sym "thread_cap" cap
def nextOf (t : Expr) : Ref := Ref.at "cnext" t
def bornOf (t : Expr) : Ref := Ref.at "born" t

def acquire : Stmt := Concurrency.CoreLock.acquire lkNext lkOwner "tk" "sv"
def release : Stmt := Concurrency.CoreLock.release lkOwner

/-- A sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

/-- `cache_push(t)`: unit `t` joins the cache. -/
def push : Stmt := seqs
  [ .call "corelock_acquire(&thread_cache_lock)" acquire,
    .load "h" headR,
    .store (nextOf (.var "t")) (.var "h"),
    .store headR (.var "t"),
    .load "nf" nfreeR,
    .store nfreeR (.add (.var "nf") (.lit 1)),
    .call "corelock_release(&thread_cache_lock)" release ]

/-- `cache_pop()`: the cache's first unit leaves it, or THREAD_NONE. -/
def pop : Stmt := seqs
  [ .call "corelock_acquire(&thread_cache_lock)" acquire,
    .load "t" headR,
    .ite (.ne (.var "t") cNONE) (seqs
      [ .load "h" (nextOf (.var "t")),
        .store headR (.var "h"),
        .store (nextOf (.var "t")) cNONE,
        .load "nf" nfreeR,
        .store nfreeR (.sub (.var "nf") (.lit 1)) ]) .skip,
    .call "corelock_release(&thread_cache_lock)" release ]

/-- `unit_new()` to the cache: a record no one has becomes `u`'s, in
one step, or none does (memory is short). -/
def unitNew : Stmt := seqs
  [ .choose "u" (.lit NREC),
    .assign "u" (.add (.var "u") (.lit 1)),
    .cas "ub" (bornOf (.var "u")) (.lit 0) (.lit 1),
    .ite (.eq (.var "ub") (.lit 0)) (.assign "t" (.var "u")) .skip ]

/-- `thread_live_take()`: one more live thread, unless there are as
many as the cap `c`. The count read is returned: the caller has its
place when it is below the cap. -/
def takeOf (c : Expr) : Stmt := seqs
  [ .call "corelock_acquire(&thread_cache_lock)" acquire,
    .load "nl" liveR,
    .ite (.lt (.var "nl") c) (.store liveR (.add (.var "nl") (.lit 1))) .skip,
    .call "corelock_release(&thread_cache_lock)" release ]

/-- The take at the compile-time maximum. -/
def take : Stmt := takeOf cMAX

/-- `thread_live_drop()`: one live thread fewer. -/
def drop : Stmt := seqs
  [ .call "corelock_acquire(&thread_cache_lock)" acquire,
    .load "nl" liveR,
    .store liveR (.sub (.var "nl") (.lit 1)),
    .call "corelock_release(&thread_cache_lock)" release ]

/-- `thread_alloc()`: a place among the live threads first, or
THREAD_NONE at the cap; then a unit from the cache; when the cache
is empty, a new one if the caller may block. With no unit the place
is given back and the answer is THREAD_NONE. threads/life2.lean's
program is built from this at the compile-time maximum (`allocCap`)
and `freeCap` (as it was, until 2026-11-15, from the allocation
before the cap, which then went). -/
def allocOf (c : Expr) : Stmt := seqs
  [ .call "nl = thread_live_take()" (takeOf c),
    .ite (.lt (.var "nl") c) (seqs
      [ .call "t = thread_cache_pop()" pop,
        .ite (.eq (.var "t") cNONE) (seqs
          [ .call "mb = thread_may_block()" (.choose "mb" (.lit 2)),
            .ite (.ne (.var "mb") (.lit 0))
              (seqs [ .label "refill", .call "t = thread_unit_new()" unitNew ]) .skip ]) .skip,
        .ite (.eq (.var "t") cNONE) (.call "thread_live_drop()" drop) .skip ])
      (.assign "t" cNONE),
    .ite (.ne (.var "t") cNONE) (.call "thread_unit_name(t)" .skip) .skip ]

/-- `thread_alloc()` at the compile-time maximum. -/
def allocCap : Stmt := allocOf cMAX

/-- `thread_free(t)`: the unit of a published zombie goes back, and
its place among the live threads with it. -/
def freeCap : Stmt := seqs
  [ .call "thread_unit_reset(t)" .skip,
    .call "thread_cache_push(t)" push,
    .call "thread_live_drop()" drop,
    .fetchAdd "_" reapedR (.lit 1) ]

/-- What every CPU in the proof runs, forever, the cap `cap`. -/
def test (cap : Nat) : Stmt :=
  .«while» .tt (seqs
    [ .choose "op" (.lit 2),
      .ite (.eq (.var "op") (.lit 0))
        -- a unit made and cached: thread_cache_init's
        (seqs
          [ .assign "t" cNONE,
            .call "t = thread_unit_new()" unitNew,
            .ite (.ne (.var "t") cNONE) (.call "thread_cache_push(t)" push) .skip ])
        -- a thread's life: its record handed out, its link the
        -- zombie list's, the record recycled
        (seqs
          [ .call "t = thread_alloc()" (allocOf (cCAP cap)),
            .ite (.ne (.var "t") cNONE) (seqs
              [ .label "live",
                .choose "x" (.lit 18446744073709551616),
                .store (nextOf (.var "t")) (.var "x"),
                .call "thread_free(t)" freeCap ]) .skip ]) ])

def prog (cap : Nat) : List Instr := compile (test cap) 0

set_option maxRecDepth 8000 in
/-- The flat form, so pcs can be named. The boot's push is 11 to 24
(its section 18 to 23); `thread_alloc` 27 to 86 (the take's section
34 to 38, the pop's 48 to 56, the refill 61 to 68, the drop of a
place no unit was found for 71 to 81, its section 78 to 80);
`thread_free` 91 to 116 (its push's section 98 to 103, its drop's
112 to 114). -/
theorem prog_eq (cap : Nat) : prog cap =
    [
      .br .tt 119,   -- 0
      .choose "op" (.lit 2),   -- 1
      .br (.eq (.var "op") (.lit 0)) 27,   -- 2
      .assign "t" (.sym "THREAD_NONE" 0),   -- 3
      .choose "u" (.lit 64),   -- 4
      .assign "u" (.add (.var "u") (.lit 1)),   -- 5
      .cas "ub" (Ref.at "born" (.var "u")) (.lit 0) (.lit 1),   -- 6
      .br (.eq (.var "ub") (.lit 0)) 10,   -- 7
      .assign "t" (.var "u"),   -- 8
      .jmp 10,   -- 9
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 26,   -- 10
      .prim "preempt_disable",   -- 11
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 12
      .load "sv" (Ref.scalar "lk_owner"),   -- 13
      .br (.ne (.var "sv") (.var "tk")) 18,   -- 14
      .prim "pause",   -- 15
      .load "sv" (Ref.scalar "lk_owner"),   -- 16
      .jmp 14,   -- 17
      .load "h" (Ref.scalar "chead"),   -- 18
      .store (Ref.at "cnext" (.var "t")) (.var "h"),   -- 19
      .store (Ref.scalar "chead") (.var "t"),   -- 20
      .load "nf" (Ref.scalar "cfree"),   -- 21
      .store (Ref.scalar "cfree") (.add (.var "nf") (.lit 1)),   -- 22
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 23
      .prim "preempt_enable",   -- 24
      .jmp 26,   -- 25
      .jmp 118,   -- 26
      .prim "preempt_disable",   -- 27
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 28
      .load "sv" (Ref.scalar "lk_owner"),   -- 29
      .br (.ne (.var "sv") (.var "tk")) 34,   -- 30
      .prim "pause",   -- 31
      .load "sv" (Ref.scalar "lk_owner"),   -- 32
      .jmp 30,   -- 33
      .load "nl" (Ref.scalar "clive"),   -- 34
      .br (.lt (.var "nl") (.sym "thread_cap" cap)) 38,   -- 35
      .store (Ref.scalar "clive") (.add (.var "nl") (.lit 1)),   -- 36
      .jmp 38,   -- 37
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 38
      .prim "preempt_enable",   -- 39
      .br (.lt (.var "nl") (.sym "thread_cap" cap)) 84,   -- 40
      .prim "preempt_disable",   -- 41
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 42
      .load "sv" (Ref.scalar "lk_owner"),   -- 43
      .br (.ne (.var "sv") (.var "tk")) 48,   -- 44
      .prim "pause",   -- 45
      .load "sv" (Ref.scalar "lk_owner"),   -- 46
      .jmp 44,   -- 47
      .load "t" (Ref.scalar "chead"),   -- 48
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 56,   -- 49
      .load "h" (Ref.at "cnext" (.var "t")),   -- 50
      .store (Ref.scalar "chead") (.var "h"),   -- 51
      .store (Ref.at "cnext" (.var "t")) (.sym "THREAD_NONE" 0),   -- 52
      .load "nf" (Ref.scalar "cfree"),   -- 53
      .store (Ref.scalar "cfree") (.sub (.var "nf") (.lit 1)),   -- 54
      .jmp 56,   -- 55
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 56
      .prim "preempt_enable",   -- 57
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 70,   -- 58
      .choose "mb" (.lit 2),   -- 59
      .br (.ne (.var "mb") (.lit 0)) 69,   -- 60
      .label "refill",   -- 61
      .choose "u" (.lit 64),   -- 62
      .assign "u" (.add (.var "u") (.lit 1)),   -- 63
      .cas "ub" (Ref.at "born" (.var "u")) (.lit 0) (.lit 1),   -- 64
      .br (.eq (.var "ub") (.lit 0)) 68,   -- 65
      .assign "t" (.var "u"),   -- 66
      .jmp 68,   -- 67
      .jmp 69,   -- 68
      .jmp 70,   -- 69
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 83,   -- 70
      .prim "preempt_disable",   -- 71
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 72
      .load "sv" (Ref.scalar "lk_owner"),   -- 73
      .br (.ne (.var "sv") (.var "tk")) 78,   -- 74
      .prim "pause",   -- 75
      .load "sv" (Ref.scalar "lk_owner"),   -- 76
      .jmp 74,   -- 77
      .load "nl" (Ref.scalar "clive"),   -- 78
      .store (Ref.scalar "clive") (.sub (.var "nl") (.lit 1)),   -- 79
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 80
      .prim "preempt_enable",   -- 81
      .jmp 83,   -- 82
      .jmp 85,   -- 83
      .assign "t" (.sym "THREAD_NONE" 0),   -- 84
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 87,   -- 85
      .jmp 87,   -- 86
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 118,   -- 87
      .label "live",   -- 88
      .choose "x" (.lit 18446744073709551616),   -- 89
      .store (Ref.at "cnext" (.var "t")) (.var "x"),   -- 90
      .prim "preempt_disable",   -- 91
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 92
      .load "sv" (Ref.scalar "lk_owner"),   -- 93
      .br (.ne (.var "sv") (.var "tk")) 98,   -- 94
      .prim "pause",   -- 95
      .load "sv" (Ref.scalar "lk_owner"),   -- 96
      .jmp 94,   -- 97
      .load "h" (Ref.scalar "chead"),   -- 98
      .store (Ref.at "cnext" (.var "t")) (.var "h"),   -- 99
      .store (Ref.scalar "chead") (.var "t"),   -- 100
      .load "nf" (Ref.scalar "cfree"),   -- 101
      .store (Ref.scalar "cfree") (.add (.var "nf") (.lit 1)),   -- 102
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 103
      .prim "preempt_enable",   -- 104
      .prim "preempt_disable",   -- 105
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 106
      .load "sv" (Ref.scalar "lk_owner"),   -- 107
      .br (.ne (.var "sv") (.var "tk")) 112,   -- 108
      .prim "pause",   -- 109
      .load "sv" (Ref.scalar "lk_owner"),   -- 110
      .jmp 108,   -- 111
      .load "nl" (Ref.scalar "clive"),   -- 112
      .store (Ref.scalar "clive") (.sub (.var "nl") (.lit 1)),   -- 113
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 114
      .prim "preempt_enable",   -- 115
      .fetchAdd "_" (Ref.scalar "reaped") (.lit 1),   -- 116
      .jmp 118,   -- 117
      .jmp 0   -- 118
    ] := by
  simp only [prog, test, compile, compileAt, seqs, pop, push, takeOf, drop, unitNew, allocOf,
    freeCap, acquire, release,
    Concurrency.CoreLock.acquire, Concurrency.CoreLock.release, Concurrency.CoreLock.serve,
    cNONE, cCAP, NREC, headR, nfreeR, reapedR, liveR, nextOf, bornOf, lkNext, lkOwner,
    List.length_cons, List.length_nil, List.length_append, List.cons_append, List.nil_append,
    List.append_nil, Nat.reduceAdd]

end Threads.Alloc
