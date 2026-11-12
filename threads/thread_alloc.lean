-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.corelock

/-!
# threads/thread_alloc.lean

The thread cache (threads/INVARIANTS.md, "Thread cache", "Creation
never blocks"; thread.h): the units no thread is using, a list under
the core lock tcache, with thread_alloc and thread_free around it.
Written in `model/Lang.lean`; this module is the program,
thread_alloc_list.lean the list as a chain, thread_alloc_inv.lean
the invariant and the three sections as sequential runs,
thread_alloc_step.lean the step theorem and the theorems,
thread_alloc_tso.lean the same under x86-TSO and
thread_alloc_gen.lean the printer of `thread_alloc.c`.

The structure. A record `t` (a `struct thread *` in the C, a number
here, 0 THREAD_NONE) has one word the cache writes: `cnext[t]`, the
C's `reap_next`. `chead` is the first cached unit and `cfree` their
count, all three under the core lock `(lk_next, lk_owner)`, the
ticket lock of concurrency/corelock.lean inlined by `call` (class
tcache, concurrency/LOCKORDER).

    thread_cache_push(t)   unit `t` joins the cache.
    thread_cache_pop()     the first cached unit leaves it, its link
                           cleared; THREAD_NONE when there is none.
    thread_alloc()         a popped unit; when there is none and the
                           caller may block (`thread_may_block()`),
                           a new one (`thread_unit_new()`, which
                           takes the slab's lock and the stack
                           cache's); with none, the bad path. The
                           record is given its tid.
    thread_free(t)         the unit is reset (`thread_unit_reset`:
                           the record zeroed, its turnstile checked
                           idle) and pushed; a count for the boot
                           harness.

What the model takes for the trusted calls. `thread_unit_new()` is
`unitNew`: a record no one has (`born[u]` 0, a ghost) becomes its
caller's in one compare-and-swap, or none does. That is the slab's
`objects_disjoint` (memory_management/slab_alloc/slab_thm.lean) and
the stack cache's and the frame allocator's like statements read as a
specification; no theorem joins the programs. `thread_may_block()`
is a `choose`; `thread_unit_reset` and `thread_unit_name` write no
word of the cache and are nothing here. `thread_cache_empty`, the
bad path, does not return in the C (thread_alloc_prims.h) and is a
no-op here, on a live path: a caller that may not block, or cannot
be given memory, with the cache empty. The model's caller goes on
with no record; every state the C reaches is one the model reaches.

The record's link is not the cache's alone. While a record is out of
the cache its `reap_next` is the zombie list's: thread_exit pushes an
exited thread through it (threads/thread_life.lean, `rnextOf`). So
the test's holder writes a chosen value to its record's link before
it frees it, and the cache's proof is of sections that touch no
record in another's hand (thread_alloc_inv.lean).

The test program. Every CPU, forever, one of two things. It makes a
unit and caches it, which is thread_cache_init's loop. Or it is a
thread's life as the cache sees it: thread_alloc, then, if it was
given a record, a write to the record's link, then thread_free of
exactly that record. A CPU has at most one record in hand.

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
it does not. The semantics is sequentially consistent: the cache's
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

/-- `thread_alloc()`: a unit from the cache; when the cache is empty,
a new one if the caller may block. With none, the bad path. -/
def alloc : Stmt := seqs
  [ .call "t = thread_cache_pop()" pop,
    .ite (.eq (.var "t") cNONE) (seqs
      [ .call "mb = thread_may_block()" (.choose "mb" (.lit 2)),
        .ite (.ne (.var "mb") (.lit 0))
          (seqs [ .label "refill", .call "t = thread_unit_new()" unitNew ]) .skip ]) .skip,
    .ite (.eq (.var "t") cNONE) (.prim "thread_cache_empty") .skip,
    .call "thread_unit_name(t)" .skip ]

/-- `thread_free(t)`: the unit of a published zombie goes back. -/
def free : Stmt := seqs
  [ .call "thread_unit_reset(t)" .skip,
    .call "thread_cache_push(t)" push,
    .fetchAdd "_" reapedR (.lit 1) ]

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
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
          [ .call "t = thread_alloc()" alloc,
            .ite (.ne (.var "t") cNONE) (seqs
              [ .label "live",
                .choose "x" (.lit 18446744073709551616),
                .store (nextOf (.var "t")) (.var "x"),
                .call "thread_free(t)" free ]) .skip ]) ])

def prog : List Instr := compile test 0

set_option maxRecDepth 8000 in
/-- The flat form, so pcs can be named. The boot's push is 11 to 24
(its section 18 to 23), `thread_alloc` 27 to 58 (the pop's section 34
to 42, the refill 47 to 54), `thread_free` 63 to 77 (its push's
section 70 to 75). -/
theorem prog_eq : prog =
    [
      .br .tt 80,   -- 0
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
      .jmp 79,   -- 26
      .prim "preempt_disable",   -- 27
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 28
      .load "sv" (Ref.scalar "lk_owner"),   -- 29
      .br (.ne (.var "sv") (.var "tk")) 34,   -- 30
      .prim "pause",   -- 31
      .load "sv" (Ref.scalar "lk_owner"),   -- 32
      .jmp 30,   -- 33
      .load "t" (Ref.scalar "chead"),   -- 34
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 42,   -- 35
      .load "h" (Ref.at "cnext" (.var "t")),   -- 36
      .store (Ref.scalar "chead") (.var "h"),   -- 37
      .store (Ref.at "cnext" (.var "t")) (.sym "THREAD_NONE" 0),   -- 38
      .load "nf" (Ref.scalar "cfree"),   -- 39
      .store (Ref.scalar "cfree") (.sub (.var "nf") (.lit 1)),   -- 40
      .jmp 42,   -- 41
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 42
      .prim "preempt_enable",   -- 43
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 56,   -- 44
      .choose "mb" (.lit 2),   -- 45
      .br (.ne (.var "mb") (.lit 0)) 55,   -- 46
      .label "refill",   -- 47
      .choose "u" (.lit 64),   -- 48
      .assign "u" (.add (.var "u") (.lit 1)),   -- 49
      .cas "ub" (Ref.at "born" (.var "u")) (.lit 0) (.lit 1),   -- 50
      .br (.eq (.var "ub") (.lit 0)) 54,   -- 51
      .assign "t" (.var "u"),   -- 52
      .jmp 54,   -- 53
      .jmp 55,   -- 54
      .jmp 56,   -- 55
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 59,   -- 56
      .prim "thread_cache_empty",   -- 57
      .jmp 59,   -- 58
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 79,   -- 59
      .label "live",   -- 60
      .choose "x" (.lit 18446744073709551616),   -- 61
      .store (Ref.at "cnext" (.var "t")) (.var "x"),   -- 62
      .prim "preempt_disable",   -- 63
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 64
      .load "sv" (Ref.scalar "lk_owner"),   -- 65
      .br (.ne (.var "sv") (.var "tk")) 70,   -- 66
      .prim "pause",   -- 67
      .load "sv" (Ref.scalar "lk_owner"),   -- 68
      .jmp 66,   -- 69
      .load "h" (Ref.scalar "chead"),   -- 70
      .store (Ref.at "cnext" (.var "t")) (.var "h"),   -- 71
      .store (Ref.scalar "chead") (.var "t"),   -- 72
      .load "nf" (Ref.scalar "cfree"),   -- 73
      .store (Ref.scalar "cfree") (.add (.var "nf") (.lit 1)),   -- 74
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 75
      .prim "preempt_enable",   -- 76
      .fetchAdd "_" (Ref.scalar "reaped") (.lit 1),   -- 77
      .jmp 79,   -- 78
      .jmp 0   -- 79
    ] := by
  decide

end Threads.Alloc
