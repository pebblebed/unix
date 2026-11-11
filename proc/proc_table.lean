-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import concurrency.adaptive_spec

/-!
# proc/proc_table.lean

The table of thread groups (proc/INVARIANTS.md, "The table"; PLAN.md,
item 11's owed proofs): every live and zombie group on one list, each
with a pid from one counter, which thread ids come from too. Written
in `model/Lang.lean`. This module is the program;
proc/proc_table_sim.py runs it on random interleavings and checks the
invariant stated there. proc/proc_tree.lean, the parentage tree, has
these bodies in its calls.

The structure. A group record `p` (1 to NPROC in the test; 0 is NULL)
has here two words: `pid[p]` and `nall[p]`, the table's link
(`p->next_all`). The table is the chain from `all` (all_procs);
`npid` (next_pid) is the last id handed out. All of it is written
under proc_lock and nowhere else.

    proc_table_next_id()     the next id: a thread's.
    proc_table_enter(p)      p joins the table with the next id as
                             its pid, which is returned.
    proc_table_remove(z)     z leaves the table.
    proc_table_find(want)    the group with the pid, or NULL.

Each is called with proc_lock held, which is the caller's to do
(proc/proc.c, trusted): the test takes the lock around each, by the
adaptive lock's specification (concurrency/adaptive_spec.lean), and
that is all the proofs know of the callers' locking. The bad path, a
removal of a record that is not on the table, is a primitive that
does not return in the C (proc/proc_table_prims.h) and a no-op in the
model, and writes nothing.

The test program. Every CPU, forever, one of: with no record of its
own (`mine`), take one from the allocator and enter it; with one,
remove it and free it; look a pid up, any up to one past the counter
as the CPU last read it (the choice is made before the lock is taken:
a section's body holds none); take an id. A CPU removes only the record it entered, which is the
discipline proc_tree.lean's callers keep by other means (a group
leaves by its own exit, or by the one wait4 that reaps it). The
allocator is the word `used[p]`, compare-and-swapped from 0 to take a
record and exchanged to 0 to free it; it hands out a record nobody
names, with its words whatever they were.

A `call`'s text names the function whose body is the inlined
statement (model/Lang.lean).

Assumptions beyond the model. Pids are natural numbers; the C's are
64-bit and the counter is assumed not to wrap, so a pid is never
reused. One thread per CPU. The semantics is sequentially consistent.
-/

set_option warningAsError true

namespace Proc.Table
open Model
open Concurrency.Adaptive (initCpu)
open Concurrency.Adaptive.Spec (absAcquire absRelease)

/-! ## Constants and words -/

/-- Group records are 1..NPROC in the test. -/
def NPROC : Nat := 4

def cNULL : Expr := .sym "NULL" 0
/-- proc_lock, as the adaptive lock's specification names a lock. -/
def lockSym : Expr := .sym "&proc_lock" 1

def allR : Ref := Ref.scalar "all"
def npidR : Ref := Ref.scalar "npid"
def pidOf (p : Expr) : Ref := Ref.at "pid" p
def nallOf (p : Expr) : Ref := Ref.at "nall" p
/-- The allocator's view of a record: 1 while it is allocated. -/
def usedOf (p : Expr) : Ref := Ref.at "used" p

/-- A sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

/-! ## The sections -/

/-- `proc_table_next_id()`; the id is `id`. -/
def nextIdS : Stmt := seqs
  [ .load "id" npidR,
    .assign "id" (.add (.var "id") (.lit 1)),
    .store npidR (.var "id") ]

/-- `proc_table_enter(p)`; the pid is `id`. -/
def enterS : Stmt := seqs
  [ .load "id" npidR,
    .assign "id" (.add (.var "id") (.lit 1)),
    .store npidR (.var "id"),
    .store (pidOf (.var "p")) (.var "id"),
    .load "h" allR,
    .store (nallOf (.var "p")) (.var "h"),
    .store allR (.var "p") ]

/-- `proc_table_remove(z)`: walk to `z` (`prev` the record before it)
and store its successor over the link that named it. -/
def removeS : Stmt := seqs
  [ .load "zn" (nallOf (.var "z")),
    .assign "prev" cNULL,
    .load "q" allR,
    .«while» (.and (.ne (.var "q") cNULL) (.ne (.var "q") (.var "z"))) (seqs
      [ .assign "prev" (.var "q"),
        .load "q" (nallOf (.var "q")) ]),
    .ite (.eq (.var "q") cNULL) (.prim "proc_table_bad_remove")
      (.ite (.eq (.var "prev") cNULL)
        (.store allR (.var "zn"))
        (.store (nallOf (.var "prev")) (.var "zn"))) ]

/-- `proc_table_find(want)`; the group is `q`, NULL when none has the
pid. -/
def findS : Stmt := .block (seqs
  [ .load "q" allR,
    .«while» (.ne (.var "q") cNULL) (seqs
      [ .load "qp" (pidOf (.var "q")),
        .ite (.eq (.var "qp") (.var "want")) .ret .skip,
        .load "q" (nallOf (.var "q")) ]) ])

/-! ## The test program -/

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  let lock : Stmt := .seq (.assign "l" lockSym) (.call "adaptive_acquire(&proc_lock)" acq)
  let unlock : Stmt := .call "adaptive_release(&proc_lock)" rel
  .seq initCpu
  (.«while» .tt (seqs
    [ .choose "op" (.lit 3),
      .ite (.eq (.var "op") (.lit 0))
        (.ite (.eq (.var "mine") cNULL)
          -- a record from the allocator, entered
          (seqs
            [ .choose "p" (.lit NPROC),
              .assign "p" (.add (.var "p") (.lit 1)),
              .cas "old" (usedOf (.var "p")) (.lit 0) (.lit 1),
              .ite (.eq (.var "old") (.lit 0))
                (seqs
                  [ lock,
                    .call "proc_table_enter(p)" enterS,
                    unlock,
                    .assign "mine" (.var "p") ])
                .skip ])
          -- its own record removed and freed
          (seqs
            [ .assign "z" (.var "mine"),
              lock,
              .call "proc_table_remove(z)" removeS,
              unlock,
              .xchg "_" (usedOf (.var "z")) (.lit 0),
              .assign "mine" cNULL ]))
      (.ite (.eq (.var "op") (.lit 1))
        -- look a pid up
        (seqs
          [ .choose "want" (.add (.var "wb") (.lit 2)),
            lock,
            .load "wb" npidR,
            .call "proc_table_find(want)" findS,
            .label "found",
            unlock ])
        -- take an id
        (seqs
          [ lock,
            .call "proc_table_next_id()" nextIdS,
            unlock,
            .assign "tid" (.var "id") ])) ]))

/-- The program the proofs are of: the lock by its specification. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named. -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 96,   -- 2
      .choose "op" (.lit 3),   -- 3
      .br (.eq (.var "op") (.lit 0)) 58,   -- 4
      .br (.eq (.var "mine") (.sym "NULL" 0)) 30,   -- 5
      .choose "p" (.lit 4),   -- 6
      .assign "p" (.add (.var "p") (.lit 1)),   -- 7
      .cas "old" (Ref.at "used" (.var "p")) (.lit 0) (.lit 1),   -- 8
      .br (.eq (.var "old") (.lit 0)) 29,   -- 9
      .assign "l" (.sym "&proc_lock" 1),   -- 10
      .assign "me" .cpu,   -- 11
      .load "self" (Ref.at "current" (.var "me")),   -- 12
      .br .tt 19,   -- 13
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 14
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 18,   -- 15
      .jmp 19,   -- 16
      .jmp 18,   -- 17
      .jmp 13,   -- 18
      .load "id" (Ref.scalar "npid"),   -- 19
      .assign "id" (.add (.var "id") (.lit 1)),   -- 20
      .store (Ref.scalar "npid") (.var "id"),   -- 21
      .store (Ref.at "pid" (.var "p")) (.var "id"),   -- 22
      .load "h" (Ref.scalar "all"),   -- 23
      .store (Ref.at "nall" (.var "p")) (.var "h"),   -- 24
      .store (Ref.scalar "all") (.var "p"),   -- 25
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 26
      .assign "mine" (.var "p"),   -- 27
      .jmp 29,   -- 28
      .jmp 57,   -- 29
      .assign "z" (.var "mine"),   -- 30
      .assign "l" (.sym "&proc_lock" 1),   -- 31
      .assign "me" .cpu,   -- 32
      .load "self" (Ref.at "current" (.var "me")),   -- 33
      .br .tt 40,   -- 34
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 35
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 39,   -- 36
      .jmp 40,   -- 37
      .jmp 39,   -- 38
      .jmp 34,   -- 39
      .load "zn" (Ref.at "nall" (.var "z")),   -- 40
      .assign "prev" (.sym "NULL" 0),   -- 41
      .load "q" (Ref.scalar "all"),   -- 42
      .br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 47,   -- 43
      .assign "prev" (.var "q"),   -- 44
      .load "q" (Ref.at "nall" (.var "q")),   -- 45
      .jmp 43,   -- 46
      .br (.eq (.var "q") (.sym "NULL" 0)) 50,   -- 47
      .prim "proc_table_bad_remove",   -- 48
      .jmp 54,   -- 49
      .br (.eq (.var "prev") (.sym "NULL" 0)) 53,   -- 50
      .store (Ref.scalar "all") (.var "zn"),   -- 51
      .jmp 54,   -- 52
      .store (Ref.at "nall" (.var "prev")) (.var "zn"),   -- 53
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 54
      .xchg "_" (Ref.at "used" (.var "z")) (.lit 0),   -- 55
      .assign "mine" (.sym "NULL" 0),   -- 56
      .jmp 95,   -- 57
      .br (.eq (.var "op") (.lit 1)) 81,   -- 58
      .choose "want" (.add (.var "wb") (.lit 2)),   -- 59
      .assign "l" (.sym "&proc_lock" 1),   -- 60
      .assign "me" .cpu,   -- 61
      .load "self" (Ref.at "current" (.var "me")),   -- 62
      .br .tt 69,   -- 63
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 64
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 68,   -- 65
      .jmp 69,   -- 66
      .jmp 68,   -- 67
      .jmp 63,   -- 68
      .load "wb" (Ref.scalar "npid"),   -- 69
      .load "q" (Ref.scalar "all"),   -- 70
      .br (.ne (.var "q") (.sym "NULL" 0)) 78,   -- 71
      .load "qp" (Ref.at "pid" (.var "q")),   -- 72
      .br (.eq (.var "qp") (.var "want")) 76,   -- 73
      .jmp 78,   -- 74
      .jmp 76,   -- 75
      .load "q" (Ref.at "nall" (.var "q")),   -- 76
      .jmp 71,   -- 77
      .label "found",   -- 78
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 79
      .jmp 95,   -- 80
      .assign "l" (.sym "&proc_lock" 1),   -- 81
      .assign "me" .cpu,   -- 82
      .load "self" (Ref.at "current" (.var "me")),   -- 83
      .br .tt 90,   -- 84
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 85
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 89,   -- 86
      .jmp 90,   -- 87
      .jmp 89,   -- 88
      .jmp 84,   -- 89
      .load "id" (Ref.scalar "npid"),   -- 90
      .assign "id" (.add (.var "id") (.lit 1)),   -- 91
      .store (Ref.scalar "npid") (.var "id"),   -- 92
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 93
      .assign "tid" (.var "id"),   -- 94
      .jmp 2   -- 95
    ] := by
  decide +kernel

end Proc.Table
