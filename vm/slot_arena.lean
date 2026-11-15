-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.corelock

/-!
# vm/slot_arena.lean

The slot arena (vm/INVARIANTS.md, "Slot arena"; vm/slot_arena.h): a
fixed stretch of the kernel virtual area cut into equal slots, the
free ones on a list through an index array, under one core lock. The
thread cache's shape (threads/thread_alloc.lean), with the record a
slot of the stretch. Written in `model/Lang.lean`; this module is the
program, vm/slot_arena_inv.lean the list and the two sections as
sequential runs, vm/slot_arena_step.lean the invariant, the step
theorem and the theorems, vm/slot_arena_tso.lean the same under
x86-TSO and vm/slot_arena_gen.lean the printer of `slot_arena.c`.

The instance. An arena `a` (a `struct slot_arena *` in the C) has a
base address, a slot's size in bytes and a count of slots, set
before it is shared and never written again (vm/slot_arena_table.c,
slot_arena_init, trusted). They are the program's parameters
(`Arena`), printed as the fields `a->base`, `a->size`, `a->count`:
every theorem is of every instance, the count included. A slot is a
number, 1 to the count; 0 is no slot, SLOT_NONE. Its address is
`base + (slot - 1) * size`.

The words, under the core lock `(lk_next, lk_owner)`, the ticket
lock of concurrency/corelock.lean inlined by `call` (class
slotarena, concurrency/LOCKORDER): `sa_head` (`a->head`) the first
free slot; `sa_next[i]` (`a->next[i]`) the slot after free slot `i`;
`sa_in[i]` (`a->in[i]`) 1 while slot `i` is on the list, 0 while it
is out.

    slot_arena_alloc(a)     the list's first slot, taken off it and
                            marked out; SLOT_NONE when the list is
                            empty. A pop.
    slot_arena_free(a, i)   slot `i` back on the list's front and
                            marked in. A push. Of a slot that is not
                            a slot of the arena, or not out, it is the
                            bad path: slot_arena_bad_free, which does
                            not return in the C (vm/slot_arena_prims.h:
                            a panic that names the arena and the
                            slot, the lock held) and is a no-op here.
    slot_arena_va(a, i)     slot `i`'s address.

The test program. Every CPU, forever, one of two things. It gives the
arena a slot no one has had yet and frees it, which is
slot_arena_init's fill (each slot freed once before the arena is
shared): `given[u]` is a ghost, 1 once slot `u` has been given, set by
a compare-and-swap outside the lock as the thread cache's `born` is.
Or it is a user's turn: slot_arena_alloc, then, if it was given a
slot, its address, then slot_arena_free of exactly that slot. A CPU
has at most one slot in hand, so the CPUs are as many holders as
there are. The theorems are of states reached from `init n`, zeroed
memory: the list empty and every slot still the fill's.

A `call`'s text names the function whose body is the inlined
statement (model/Lang.lean).

Assumptions beyond the model. Slots, counts and addresses are natural
numbers; the C's are 64-bit. `slot - 1` is of a slot, at least 1, and
the address is below 2^64 when the stretch is: `base + count * size`
at most the area's end, which slot_arena_init's caller gives
(vm/slot_arena.h). The semantics is sequentially consistent; the
three words are plain stores under the lock, so the x86-TSO form is
model/DRF.lean's, vm/slot_arena_tso.lean. One thread per CPU, as for
the core lock.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.SlotArena
open Model

/-! ## Constants and the program -/

/-- An instance: its base, a slot's size, the count of slots. -/
structure Arena where
  base : Nat
  size : Nat
  count : Nat

/-- No slot (vm/slot_arena.h). -/
def cNONE : Expr := .sym "SLOT_NONE" 0
def cBASE (A : Arena) : Expr := .sym "a->base" A.base
def cSIZE (A : Arena) : Expr := .sym "a->size" A.size
def cCOUNT (A : Arena) : Expr := .sym "a->count" A.count

def lkNext : Ref := Ref.scalar "lk_next"
def lkOwner : Ref := Ref.scalar "lk_owner"
def headR : Ref := Ref.scalar "sa_head"
def nextOf (i : Expr) : Ref := Ref.at "sa_next" i
def inOf (i : Expr) : Ref := Ref.at "sa_in" i
def givenOf (u : Expr) : Ref := Ref.at "given" u

def acquire : Stmt := Concurrency.CoreLock.acquire lkNext lkOwner "tk" "sv"
def release : Stmt := Concurrency.CoreLock.release lkOwner

/-- A sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

/-- `slot_arena_alloc(a)`: the list's first slot leaves it, marked
out, or SLOT_NONE. -/
def pop : Stmt := seqs
  [ .call "corelock_acquire(&a->lock)" acquire,
    .load "i" headR,
    .ite (.ne (.var "i") cNONE) (seqs
      [ .load "h" (nextOf (.var "i")),
        .store headR (.var "h"),
        .store (inOf (.var "i")) (.lit 0) ]) .skip,
    .call "corelock_release(&a->lock)" release ]

/-- `slot_arena_free(a, i)`: slot `i`, a slot of the arena that is
out, joins the list's front, marked in; any other `i` is the bad
path. -/
def push (A : Arena) : Stmt := seqs
  [ .call "corelock_acquire(&a->lock)" acquire,
    .ite (.and (.ne (.var "i") cNONE) (.lt (.var "i") (.add (cCOUNT A) (.lit 1))))
      (seqs
        [ .load "b" (inOf (.var "i")),
          .ite (.eq (.var "b") (.lit 0))
            (seqs
              [ .load "h" headR,
                .store (nextOf (.var "i")) (.var "h"),
                .store headR (.var "i"),
                .store (inOf (.var "i")) (.lit 1) ])
            (.prim "slot_arena_bad_free") ])
      (.prim "slot_arena_bad_free"),
    .call "corelock_release(&a->lock)" release ]

/-- `slot_arena_va(a, i)`: slot `i`'s address. -/
def va (A : Arena) : Stmt := seqs
  [ .assign "i0" (.sub (.var "i") (.lit 1)),
    .assign "va" (.add (cBASE A) (.mul (.var "i0") (cSIZE A))) ]

/-- What every CPU in the proof runs, forever. -/
def test (A : Arena) : Stmt :=
  .«while» .tt (seqs
    [ .choose "op" (.lit 2),
      .ite (.eq (.var "op") (.lit 0))
        -- the fill: a slot never given is given and freed
        (seqs
          [ .assign "i" cNONE,
            .choose "u" (cCOUNT A),
            .ite (.lt (.var "u") (cCOUNT A)) (seqs
              [ .assign "u" (.add (.var "u") (.lit 1)),
                .cas "ub" (givenOf (.var "u")) (.lit 0) (.lit 1),
                .ite (.eq (.var "ub") (.lit 0)) (.assign "i" (.var "u")) .skip ]) .skip,
            .ite (.ne (.var "i") cNONE) (.call "slot_arena_free(a, i)" (push A)) .skip ])
        -- a user's turn: a slot taken, its address, the slot freed
        (seqs
          [ .call "i = slot_arena_alloc(a)" pop,
            .ite (.ne (.var "i") cNONE) (seqs
              [ .call "va = slot_arena_va(a, i)" (va A),
                .label "held",
                .call "slot_arena_free(a, i)" (push A) ]) .skip ]) ])

def prog (A : Arena) : List Instr := compile (test A) 0

/-- The flat form, so pcs can be named. The fill's free is 13 to 33
(its section 20 to 31, the bad path 28 and 30); `slot_arena_alloc`
35 to 49 (its section 42 to 48); the address 51 and 52; the user's
free 54 to 74 (its section 61 to 72, the bad path 69 and 71). -/
theorem prog_eq (A : Arena) : prog A =
    [
      .br .tt 76,   -- 0
      .choose "op" (.lit 2),   -- 1
      .br (.eq (.var "op") (.lit 0)) 35,   -- 2
      .assign "i" (.sym "SLOT_NONE" 0),   -- 3
      .choose "u" (.sym "a->count" A.count),   -- 4
      .br (.lt (.var "u") (.sym "a->count" A.count)) 12,   -- 5
      .assign "u" (.add (.var "u") (.lit 1)),   -- 6
      .cas "ub" (Ref.at "given" (.var "u")) (.lit 0) (.lit 1),   -- 7
      .br (.eq (.var "ub") (.lit 0)) 11,   -- 8
      .assign "i" (.var "u"),   -- 9
      .jmp 11,   -- 10
      .jmp 12,   -- 11
      .br (.ne (.var "i") (.sym "SLOT_NONE" 0)) 34,   -- 12
      .prim "preempt_disable",   -- 13
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 14
      .load "sv" (Ref.scalar "lk_owner"),   -- 15
      .br (.ne (.var "sv") (.var "tk")) 20,   -- 16
      .prim "pause",   -- 17
      .load "sv" (Ref.scalar "lk_owner"),   -- 18
      .jmp 16,   -- 19
      .br (.and (.ne (.var "i") (.sym "SLOT_NONE" 0)) (.lt (.var "i") (.add (.sym "a->count" A.count) (.lit 1)))) 30,   -- 20
      .load "b" (Ref.at "sa_in" (.var "i")),   -- 21
      .br (.eq (.var "b") (.lit 0)) 28,   -- 22
      .load "h" (Ref.scalar "sa_head"),   -- 23
      .store (Ref.at "sa_next" (.var "i")) (.var "h"),   -- 24
      .store (Ref.scalar "sa_head") (.var "i"),   -- 25
      .store (Ref.at "sa_in" (.var "i")) (.lit 1),   -- 26
      .jmp 29,   -- 27
      .prim "slot_arena_bad_free",   -- 28
      .jmp 31,   -- 29
      .prim "slot_arena_bad_free",   -- 30
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 31
      .prim "preempt_enable",   -- 32
      .jmp 34,   -- 33
      .jmp 75,   -- 34
      .prim "preempt_disable",   -- 35
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 36
      .load "sv" (Ref.scalar "lk_owner"),   -- 37
      .br (.ne (.var "sv") (.var "tk")) 42,   -- 38
      .prim "pause",   -- 39
      .load "sv" (Ref.scalar "lk_owner"),   -- 40
      .jmp 38,   -- 41
      .load "i" (Ref.scalar "sa_head"),   -- 42
      .br (.ne (.var "i") (.sym "SLOT_NONE" 0)) 48,   -- 43
      .load "h" (Ref.at "sa_next" (.var "i")),   -- 44
      .store (Ref.scalar "sa_head") (.var "h"),   -- 45
      .store (Ref.at "sa_in" (.var "i")) (.lit 0),   -- 46
      .jmp 48,   -- 47
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 48
      .prim "preempt_enable",   -- 49
      .br (.ne (.var "i") (.sym "SLOT_NONE" 0)) 75,   -- 50
      .assign "i0" (.sub (.var "i") (.lit 1)),   -- 51
      .assign "va" (.add (.sym "a->base" A.base) (.mul (.var "i0") (.sym "a->size" A.size))),   -- 52
      .label "held",   -- 53
      .prim "preempt_disable",   -- 54
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 55
      .load "sv" (Ref.scalar "lk_owner"),   -- 56
      .br (.ne (.var "sv") (.var "tk")) 61,   -- 57
      .prim "pause",   -- 58
      .load "sv" (Ref.scalar "lk_owner"),   -- 59
      .jmp 57,   -- 60
      .br (.and (.ne (.var "i") (.sym "SLOT_NONE" 0)) (.lt (.var "i") (.add (.sym "a->count" A.count) (.lit 1)))) 71,   -- 61
      .load "b" (Ref.at "sa_in" (.var "i")),   -- 62
      .br (.eq (.var "b") (.lit 0)) 69,   -- 63
      .load "h" (Ref.scalar "sa_head"),   -- 64
      .store (Ref.at "sa_next" (.var "i")) (.var "h"),   -- 65
      .store (Ref.scalar "sa_head") (.var "i"),   -- 66
      .store (Ref.at "sa_in" (.var "i")) (.lit 1),   -- 67
      .jmp 70,   -- 68
      .prim "slot_arena_bad_free",   -- 69
      .jmp 72,   -- 70
      .prim "slot_arena_bad_free",   -- 71
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 72
      .prim "preempt_enable",   -- 73
      .jmp 75,   -- 74
      .jmp 0   -- 75
    ] := by
  simp only [prog, test, compile, compileAt, seqs, pop, push, va, acquire, release,
    Concurrency.CoreLock.acquire, Concurrency.CoreLock.release, Concurrency.CoreLock.serve,
    cNONE, cCOUNT, cBASE, cSIZE, headR, nextOf, inOf, givenOf, lkNext, lkOwner,
    List.length_cons, List.length_nil, List.length_append, List.cons_append, List.nil_append,
    List.append_nil, Nat.reduceAdd]

end VM.SlotArena
