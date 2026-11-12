-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import concurrency.adaptive_spec
import proc.proc_table

/-!
# proc/proc_tree.lean

The thread groups' bookkeeping (proc/INVARIANTS.md, "Parentage is a
tree", "A thread group has a leader until it is empty"; PLAN.md, item
11's owed proofs): the parentage tree and a group's count of live
threads over the table of groups, as the sections of proc_lock that
proc/proc.c runs. Written in `model/Lang.lean`. This module is the
program; proc/proc_tree_sim.py runs it on random interleavings and
checks the invariant stated there, which is the one the proofs are to
be of. The table itself (the list of every group, the pids, the
lookup) is proc/proc_table.lean's, whose bodies are in this module's
calls.

The structure. A group record `p` (1 to NPROC in the test; 0 is NULL)
has, beside the table's `pid[p]` and `nall[p]`, the words `st[p]`
(PROC_LIVE or PROC_ZOMBIE), `nthr[p]` (its live threads), `thr[p]`
(the list of them, `p->threads`, through a thread record's
`gnext[t]`, `t->group_next`), `par[p]`, and `kids[p]` (its children,
through `sib`); `initp` is init while it lives. All of it is written
under proc_lock and nowhere else.

    proc_tree_enter(p, parent)   a new group joins the table and its
                                 parent's children, with the next pid
                                 and one thread to come; pid 1 is init.
    proc_tree_thread_in(p)       a thread to come is counted; its id.
    proc_tree_thread_join(p, tj) thread tj goes on p's list.
    proc_tree_thread_out(p)      a thread leaves; whether it was the
                                 last.
    proc_tree_thread_leave(p, tj) thread tj comes off p's list.
    proc_tree_exit(p)            the last thread is out: p is a
                                 zombie; its children go to init
                                 (each told if the exit orphans its
                                 process group), or,
                                 init gone, lose their parent, the
                                 zombies among them leaving the table
                                 and freed; init's word is cleared if
                                 p is init; a p with no parent leaves
                                 the table. The parent.
    proc_tree_reap(p, z)         z, a zombie child of p, leaves p's
                                 children and the table.

Each is called with proc_lock held, which is the caller's to do
(proc/proc.c, trusted): the test takes the lock around each, by the
adaptive lock's specification (concurrency/adaptive_spec.lean), and
that is all the proofs know of the callers' locking. The bad paths,
an unlink of a group that is not among its parent's children or of a
thread that is not on its group's list, are primitives that do not
return in the C (proc/proc_tree_prims.h) and no-ops in the model, and
write nothing, as the table's is. So is the exit's orphaned-group
check of a child given to init (`proc_tree_orphaned`, proc.c's
kill_orphaned_locked: it signals the child's process group and
writes none of the tree's words), and the exit's free of an orphaned
zombie is the allocator's exchange (`proc_tree_free`, proc.c's
proc_free).

The test program. A CPU is a thread (`th`) of a group (`grp`), or no
thread. CPU 0, once, as the kernel does: a record from the allocator
entered with no parent, which is init, pid 1, and its first thread.
A thread is a record from the thread cache (`tused`), made and listed
in one section of proc_lock as proc.c's callers do since the mend of
2026-11-11 (`createJoin`: the making is the test's two exchanges,
the group in `tgrp` and runnable in `trun`, the listing is
proc_tree_thread_join), and it is some CPU's once a CPU that is no
thread takes it up (the scheduler running a new thread: a
compare-and-swap of `trun`). The exchanges are writes inside a
section to words other CPUs write outside it; no section reads them.
A thread of a group, forever, one of: fork (a group record and a
thread record, the group entered under its own group and its first
thread made), a new thread of its group (counted, then made and
listed), leave (thread_out and thread_leave; if it was the last,
exit; the thread's record freed after the release, and the group's
if it left with no parent),
wait (a scan of its children that stops at the first zombie, or at
one child it chose if that is a zombie, as wait4's stops at the first
that matches a pid or any; reap; the record freed after the
release), or look a pid up (any up to one past the
counter as the CPU last read it). The allocator is the
word `used[p]`, compare-and-swapped from 0 to take a record and
exchanged to 0 to free it; it hands out a record nobody names and its
words are whatever they were, so nothing here reads a word of a
record before proc_tree_enter has written it.

A `call`'s text names the function whose body is the inlined
statement (model/Lang.lean).

Assumptions beyond the model. Counts and pids are natural numbers;
the C's are 64-bit, and the counter is assumed not to wrap (a pid is
never reused). One thread per CPU; a thread leaves its group once.
The model's thread exists on a CPU from the moment it is taken up;
that the kernel's new thread cannot reach its exit without taking
proc_lock is what makes the two the same. The semantics is
sequentially consistent.
-/

set_option warningAsError true

namespace Proc.Tree
open Model
open Concurrency.Adaptive (initCpu)
open Concurrency.Adaptive.Spec (absAcquire absRelease)
open Proc.Table (NPROC cNULL lockSym allR npidR pidOf nallOf usedOf seqs)

/-! ## Constants and words -/

def cLIVE : Expr := .sym "PROC_LIVE" 1
def cZOMBIE : Expr := .sym "PROC_ZOMBIE" 2
def cINIT : Expr := .sym "INIT_PID" 1

def initR : Ref := Ref.scalar "initp"
def stOf (p : Expr) : Ref := Ref.at "st" p
def nthrOf (p : Expr) : Ref := Ref.at "nthr" p
def parOf (p : Expr) : Ref := Ref.at "par" p
def kidsOf (p : Expr) : Ref := Ref.at "kids" p
def sibOf (p : Expr) : Ref := Ref.at "sib" p
/-- A group's list of threads (`p->threads`), through a thread's
`group_next`. -/
def thrOf (p : Expr) : Ref := Ref.at "thr" p
def gnextOf (t : Expr) : Ref := Ref.at "gnext" t
/-- Thread records are 1..NTHR in the test; 0 is THREAD_NONE. -/
def NTHR : Nat := 4
def cTNONE : Expr := .sym "THREAD_NONE" 0
/-- The test's words for a thread record: the thread cache's view (1
while allocated), the scheduler's (1 runnable and not yet on a CPU, 2
taken up by one), and the group it was created in (`t->proc`). -/
def tusedOf (t : Expr) : Ref := Ref.at "tused" t
def trunOf (t : Expr) : Ref := Ref.at "trun" t
def tgrpOf (t : Expr) : Ref := Ref.at "tgrp" t

/-! ## The sections -/

/-- `proc_table_remove` of the record in local `x`. -/
def tableRemove (x : String) : Stmt :=
  if x = "z" then .call "proc_table_remove(z)" Table.removeS
  else .seq (.assign "z" (.var x)) (.call "proc_table_remove(z)" Table.removeS)

/-- Take `z` off the children of `p`: the table's walk through `sib`. -/
def unlinkChild : Stmt := seqs
  [ .load "zn" (sibOf (.var "z")),
    .assign "prev" cNULL,
    .load "q" (kidsOf (.var "p")),
    .«while» (.and (.ne (.var "q") cNULL) (.ne (.var "q") (.var "z"))) (seqs
      [ .assign "prev" (.var "q"),
        .load "q" (sibOf (.var "q")) ]),
    .ite (.eq (.var "q") cNULL) (.prim "proc_tree_bad_child")
      (.ite (.eq (.var "prev") cNULL)
        (.store (kidsOf (.var "p")) (.var "zn"))
        (.store (sibOf (.var "prev")) (.var "zn"))) ]

/-- `proc_tree_enter(p, parent)`; the pid is `id`. -/
def enterS : Stmt := seqs
  [ .call "id = proc_table_enter(p)" Table.enterS,
    .store (stOf (.var "p")) cLIVE,
    .store (nthrOf (.var "p")) (.lit 1),
    .store (thrOf (.var "p")) cTNONE,
    .store (kidsOf (.var "p")) cNULL,
    .store (parOf (.var "p")) (.var "parent"),
    .ite (.ne (.var "parent") cNULL)
      (seqs
        [ .load "h" (kidsOf (.var "parent")),
          .store (sibOf (.var "p")) (.var "h"),
          .store (kidsOf (.var "parent")) (.var "p") ])
      (.store (sibOf (.var "p")) cNULL),
    .ite (.eq (.var "id") cINIT) (.store initR (.var "p")) .skip ]

/-- `proc_tree_thread_in(p)`; the new thread's id is `id`. -/
def threadInS : Stmt := seqs
  [ .load "nt" (nthrOf (.var "p")),
    .store (nthrOf (.var "p")) (.add (.var "nt") (.lit 1)),
    .call "id = proc_table_next_id()" Table.nextIdS ]

/-- `proc_tree_thread_join(p, tj)`: thread `tj` goes on `p`'s list. -/
def joinS : Stmt := seqs
  [ .load "tf" (thrOf (.var "p")),
    .store (gnextOf (.var "tj")) (.var "tf"),
    .store (thrOf (.var "p")) (.var "tj") ]

/-- `proc_tree_thread_leave(p, tj)`: thread `tj` comes off `p`'s list,
the table's walk through `gnext`. -/
def leaveS : Stmt :=
  .seq (seqs
    [ .load "tn" (gnextOf (.var "tj")),
      .assign "tprev" cTNONE,
      .load "tq" (thrOf (.var "p")),
      .«while» (.and (.ne (.var "tq") cTNONE) (.ne (.var "tq") (.var "tj"))) (seqs
        [ .assign "tprev" (.var "tq"),
          .load "tq" (gnextOf (.var "tq")) ]),
      .ite (.eq (.var "tq") cTNONE) (.prim "proc_tree_bad_thread")
        (.ite (.eq (.var "tprev") cTNONE)
          (.store (thrOf (.var "p")) (.var "tn"))
          (.store (gnextOf (.var "tprev")) (.var "tn"))) ])
    (.store (gnextOf (.var "tj")) cTNONE)

/-- `proc_tree_thread_out(p)`; `nt` is the threads left. The count is
at least one: the caller is a thread of `p`. -/
def threadOutS : Stmt := seqs
  [ .load "nt" (nthrOf (.var "p")),
    .assign "nt" (.sub (.var "nt") (.lit 1)),
    .store (nthrOf (.var "p")) (.var "nt") ]

/-- `proc_tree_exit(p)`; the parent is `parent`. -/
def exitS : Stmt := seqs
  [ .store (stOf (.var "p")) cZOMBIE,
    .load "ip" initR,
    .load "c" (kidsOf (.var "p")),
    .store (kidsOf (.var "p")) cNULL,
    .«while» (.ne (.var "c") cNULL) (seqs
      [ .load "nx" (sibOf (.var "c")),
        .ite (.and (.ne (.var "ip") cNULL) (.ne (.var "ip") (.var "p")))
          (seqs
            [ .store (parOf (.var "c")) (.var "ip"),
              .load "h" (kidsOf (.var "ip")),
              .store (sibOf (.var "c")) (.var "h"),
              .store (kidsOf (.var "ip")) (.var "c"),
              .prim "proc_tree_orphaned" ])
          (seqs
            [ .store (parOf (.var "c")) cNULL,
              .load "cs" (stOf (.var "c")),
              .ite (.eq (.var "cs") cZOMBIE)
                (seqs
                  [ tableRemove "c",
                    .call "proc_tree_free(c)" (.xchg "_" (usedOf (.var "c")) (.lit 0)) ])
                .skip ]),
        .assign "c" (.var "nx") ]),
    .load "parent" (parOf (.var "p")),
    .ite (.eq (.var "ip") (.var "p")) (.store initR cNULL) .skip,
    .ite (.eq (.var "parent") cNULL) (tableRemove "p") .skip ]

/-- `proc_tree_reap(p, z)`. -/
def reapS : Stmt := seqs
  [ unlinkChild,
    tableRemove "z" ]

/-! ## The test program -/

/-- Take a record from the allocator: `np`, 0 when the one tried is in
use. -/
def allocS : Stmt := seqs
  [ .choose "np" (.lit NPROC),
    .assign "np" (.add (.var "np") (.lit 1)),
    .cas "old" (usedOf (.var "np")) (.lit 0) (.lit 1),
    .ite (.ne (.var "old") (.lit 0)) (.assign "np" cNULL) .skip ]

/-- The scan wait4 makes of the caller's children, to the first zombie
that matches: any child (`w` is NULL), or the one child `w`, which
the caller chose before it took the lock (a section's body holds no
choice). `z` is the zombie, NULL when none. -/
def scanS : Stmt := seqs
  [ .assign "z" cNULL,
    .load "c" (kidsOf (.var "p")),
    .«while» (.ne (.var "c") cNULL) (seqs
      [ .load "cs" (stOf (.var "c")),
        .ite (.and (.eq (.var "cs") cZOMBIE) (.or (.eq (.var "w") cNULL) (.eq (.var "c") (.var "w"))))
          (seqs [ .assign "z" (.var "c"), .assign "c" cNULL ])
          (.load "c" (sibOf (.var "c"))) ]) ]

/-- Take a thread record from the thread cache: `nth`, 0 when the one
tried is in use. -/
def allocT : Stmt := seqs
  [ .choose "nth" (.lit NTHR),
    .assign "nth" (.add (.var "nth") (.lit 1)),
    .cas "old" (tusedOf (.var "nth")) (.lit 0) (.lit 1),
    .ite (.ne (.var "old") (.lit 0)) (.assign "nth" cTNONE) .skip ]

/-- What thread creation does to the test's words, in the order
proc.c's callers have it since the mend of 2026-11-11: under
proc_lock the thread is made, which makes it runnable on any CPU
(`trun`), and then listed. -/
def createJoin (lock unlock : Stmt) : Stmt := seqs
  [ .assign "tj" (.var "nth"),
    lock,
    .xchg "_" (tgrpOf (.var "tj")) (.var "p"),
    .xchg "_" (trunOf (.var "tj")) (.lit 1),
    .call "proc_tree_thread_join(p, tj)" joinS,
    unlock,
    .assign "nth" cTNONE ]

/-- A new group under `parent` with its first thread. -/
def newGroup (lock unlock : Stmt) : Stmt := seqs
  [ allocT,
    .ite (.ne (.var "nth") cTNONE)
      (seqs
        [ allocS,
          .ite (.ne (.var "np") cNULL)
            (seqs
              [ .assign "p" (.var "np"),
                lock,
                .call "proc_tree_enter(p, parent)" enterS,
                unlock,
                .assign "np" cNULL,
                createJoin lock unlock ])
            (seqs
              [ .xchg "_" (tusedOf (.var "nth")) (.lit 0),
                .assign "nth" cTNONE ]) ])
      .skip ]

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  let lock : Stmt := .seq (.assign "l" lockSym) (.call "adaptive_acquire(&proc_lock)" acq)
  let unlock : Stmt := .call "adaptive_release(&proc_lock)" rel
  .seq initCpu
  (.«while» .tt (seqs
    [ .choose "op" (.lit 5),
      .ite (.eq (.var "th") cTNONE)
        -- a CPU that is no thread
        (.ite (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0)))
          -- the kernel starts init
          (seqs
            [ .assign "bt" (.lit 1),
              .assign "parent" cNULL,
              newGroup lock unlock ])
          -- take up a thread that is runnable and not yet running
          (seqs
            [ .choose "a" (.lit NTHR),
              .assign "a" (.add (.var "a") (.lit 1)),
              .cas "old" (trunOf (.var "a")) (.lit 1) (.lit 2),
              .ite (.eq (.var "old") (.lit 1))
                (seqs
                  [ .load "grp" (tgrpOf (.var "a")),
                    .assign "th" (.var "a") ])
                .skip ]))
        -- thread `th` of group `grp`
        (.ite (.eq (.var "op") (.lit 0))
          -- fork
          (seqs
            [ .assign "parent" (.var "grp"),
              newGroup lock unlock ])
        (.ite (.eq (.var "op") (.lit 1))
          -- a new thread of the group
          (seqs
            [ allocT,
              .ite (.ne (.var "nth") cTNONE)
                (seqs
                  [ .assign "p" (.var "grp"),
                    lock,
                    .call "proc_tree_thread_in(p)" threadInS,
                    unlock,
                    createJoin lock unlock ])
                .skip ])
        (.ite (.eq (.var "op") (.lit 2))
          -- leave the group
          (seqs
            [ .assign "p" (.var "grp"),
              .assign "parent" (.var "grp"),
              .assign "tj" (.var "th"),
              lock,
              .call "proc_tree_thread_out(p)" threadOutS,
              .call "proc_tree_thread_leave(p, tj)" leaveS,
              .ite (.eq (.var "nt") (.lit 0))
                (.call "proc_tree_exit(p)" exitS)
                .skip,
              unlock,
              .xchg "_" (trunOf (.var "th")) (.lit 0),
              .xchg "_" (tusedOf (.var "th")) (.lit 0),
              .ite (.eq (.var "parent") cNULL)
                (.call "proc_tree_free(p)" (.xchg "_" (usedOf (.var "p")) (.lit 0)))
                .skip,
              .assign "grp" cNULL,
              .assign "th" cTNONE ])
        (.ite (.eq (.var "op") (.lit 3))
          -- wait for a child
          (seqs
            [ .assign "p" (.var "grp"),
              .choose "w" (.lit (NPROC + 1)),
              lock,
              scanS,
              .ite (.ne (.var "z") cNULL)
                (.call "proc_tree_reap(p, z)" reapS)
                .skip,
              unlock,
              .ite (.ne (.var "z") cNULL)
                (seqs
                  [ .call "proc_tree_free(z)" (.xchg "_" (usedOf (.var "z")) (.lit 0)),
                    .assign "z" cNULL ])
                .skip ])
          -- look a pid up
          (seqs
            [ .choose "want" (.add (.var "wb") (.lit 2)),
              lock,
              .load "wb" npidR,
              .call "proc_table_find(want)" Table.findS,
              .label "found",
              unlock ]))))) ]))

/-- The program the proofs are of: the lock by its specification. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named. -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 377,   -- 2
      .choose "op" (.lit 5),   -- 3
      .br (.eq (.var "th") (.sym "THREAD_NONE" 0)) 85,   -- 4
      .br (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) 77,   -- 5
      .assign "bt" (.lit 1),   -- 6
      .assign "parent" (.sym "NULL" 0),   -- 7
      .choose "nth" (.lit 4),   -- 8
      .assign "nth" (.add (.var "nth") (.lit 1)),   -- 9
      .cas "old" (Ref.at "tused" (.var "nth")) (.lit 0) (.lit 1),   -- 10
      .br (.ne (.var "old") (.lit 0)) 14,   -- 11
      .assign "nth" (.sym "THREAD_NONE" 0),   -- 12
      .jmp 14,   -- 13
      .br (.ne (.var "nth") (.sym "THREAD_NONE" 0)) 76,   -- 14
      .choose "np" (.lit 4),   -- 15
      .assign "np" (.add (.var "np") (.lit 1)),   -- 16
      .cas "old" (Ref.at "used" (.var "np")) (.lit 0) (.lit 1),   -- 17
      .br (.ne (.var "old") (.lit 0)) 21,   -- 18
      .assign "np" (.sym "NULL" 0),   -- 19
      .jmp 21,   -- 20
      .br (.ne (.var "np") (.sym "NULL" 0)) 73,   -- 21
      .assign "p" (.var "np"),   -- 22
      .assign "l" (.sym "&proc_lock" 1),   -- 23
      .assign "me" .cpu,   -- 24
      .load "self" (Ref.at "current" (.var "me")),   -- 25
      .br .tt 32,   -- 26
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 27
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 31,   -- 28
      .jmp 32,   -- 29
      .jmp 31,   -- 30
      .jmp 26,   -- 31
      .load "id" (Ref.scalar "npid"),   -- 32
      .assign "id" (.add (.var "id") (.lit 1)),   -- 33
      .store (Ref.scalar "npid") (.var "id"),   -- 34
      .store (Ref.at "pid" (.var "p")) (.var "id"),   -- 35
      .load "h" (Ref.scalar "all"),   -- 36
      .store (Ref.at "nall" (.var "p")) (.var "h"),   -- 37
      .store (Ref.scalar "all") (.var "p"),   -- 38
      .store (Ref.at "st" (.var "p")) (.sym "PROC_LIVE" 1),   -- 39
      .store (Ref.at "nthr" (.var "p")) (.lit 1),   -- 40
      .store (Ref.at "thr" (.var "p")) (.sym "THREAD_NONE" 0),   -- 41
      .store (Ref.at "kids" (.var "p")) (.sym "NULL" 0),   -- 42
      .store (Ref.at "par" (.var "p")) (.var "parent"),   -- 43
      .br (.ne (.var "parent") (.sym "NULL" 0)) 49,   -- 44
      .load "h" (Ref.at "kids" (.var "parent")),   -- 45
      .store (Ref.at "sib" (.var "p")) (.var "h"),   -- 46
      .store (Ref.at "kids" (.var "parent")) (.var "p"),   -- 47
      .jmp 50,   -- 48
      .store (Ref.at "sib" (.var "p")) (.sym "NULL" 0),   -- 49
      .br (.eq (.var "id") (.sym "INIT_PID" 1)) 53,   -- 50
      .store (Ref.scalar "initp") (.var "p"),   -- 51
      .jmp 53,   -- 52
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 53
      .assign "np" (.sym "NULL" 0),   -- 54
      .assign "tj" (.var "nth"),   -- 55
      .assign "l" (.sym "&proc_lock" 1),   -- 56
      .assign "me" .cpu,   -- 57
      .load "self" (Ref.at "current" (.var "me")),   -- 58
      .br .tt 65,   -- 59
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 60
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 64,   -- 61
      .jmp 65,   -- 62
      .jmp 64,   -- 63
      .jmp 59,   -- 64
      .xchg "_" (Ref.at "tgrp" (.var "tj")) (.var "p"),   -- 65
      .xchg "_" (Ref.at "trun" (.var "tj")) (.lit 1),   -- 66
      .load "tf" (Ref.at "thr" (.var "p")),   -- 67
      .store (Ref.at "gnext" (.var "tj")) (.var "tf"),   -- 68
      .store (Ref.at "thr" (.var "p")) (.var "tj"),   -- 69
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 70
      .assign "nth" (.sym "THREAD_NONE" 0),   -- 71
      .jmp 75,   -- 72
      .xchg "_" (Ref.at "tused" (.var "nth")) (.lit 0),   -- 73
      .assign "nth" (.sym "THREAD_NONE" 0),   -- 74
      .jmp 76,   -- 75
      .jmp 84,   -- 76
      .choose "a" (.lit 4),   -- 77
      .assign "a" (.add (.var "a") (.lit 1)),   -- 78
      .cas "old" (Ref.at "trun" (.var "a")) (.lit 1) (.lit 2),   -- 79
      .br (.eq (.var "old") (.lit 1)) 84,   -- 80
      .load "grp" (Ref.at "tgrp" (.var "a")),   -- 81
      .assign "th" (.var "a"),   -- 82
      .jmp 84,   -- 83
      .jmp 376,   -- 84
      .br (.eq (.var "op") (.lit 0)) 156,   -- 85
      .assign "parent" (.var "grp"),   -- 86
      .choose "nth" (.lit 4),   -- 87
      .assign "nth" (.add (.var "nth") (.lit 1)),   -- 88
      .cas "old" (Ref.at "tused" (.var "nth")) (.lit 0) (.lit 1),   -- 89
      .br (.ne (.var "old") (.lit 0)) 93,   -- 90
      .assign "nth" (.sym "THREAD_NONE" 0),   -- 91
      .jmp 93,   -- 92
      .br (.ne (.var "nth") (.sym "THREAD_NONE" 0)) 155,   -- 93
      .choose "np" (.lit 4),   -- 94
      .assign "np" (.add (.var "np") (.lit 1)),   -- 95
      .cas "old" (Ref.at "used" (.var "np")) (.lit 0) (.lit 1),   -- 96
      .br (.ne (.var "old") (.lit 0)) 100,   -- 97
      .assign "np" (.sym "NULL" 0),   -- 98
      .jmp 100,   -- 99
      .br (.ne (.var "np") (.sym "NULL" 0)) 152,   -- 100
      .assign "p" (.var "np"),   -- 101
      .assign "l" (.sym "&proc_lock" 1),   -- 102
      .assign "me" .cpu,   -- 103
      .load "self" (Ref.at "current" (.var "me")),   -- 104
      .br .tt 111,   -- 105
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 106
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 110,   -- 107
      .jmp 111,   -- 108
      .jmp 110,   -- 109
      .jmp 105,   -- 110
      .load "id" (Ref.scalar "npid"),   -- 111
      .assign "id" (.add (.var "id") (.lit 1)),   -- 112
      .store (Ref.scalar "npid") (.var "id"),   -- 113
      .store (Ref.at "pid" (.var "p")) (.var "id"),   -- 114
      .load "h" (Ref.scalar "all"),   -- 115
      .store (Ref.at "nall" (.var "p")) (.var "h"),   -- 116
      .store (Ref.scalar "all") (.var "p"),   -- 117
      .store (Ref.at "st" (.var "p")) (.sym "PROC_LIVE" 1),   -- 118
      .store (Ref.at "nthr" (.var "p")) (.lit 1),   -- 119
      .store (Ref.at "thr" (.var "p")) (.sym "THREAD_NONE" 0),   -- 120
      .store (Ref.at "kids" (.var "p")) (.sym "NULL" 0),   -- 121
      .store (Ref.at "par" (.var "p")) (.var "parent"),   -- 122
      .br (.ne (.var "parent") (.sym "NULL" 0)) 128,   -- 123
      .load "h" (Ref.at "kids" (.var "parent")),   -- 124
      .store (Ref.at "sib" (.var "p")) (.var "h"),   -- 125
      .store (Ref.at "kids" (.var "parent")) (.var "p"),   -- 126
      .jmp 129,   -- 127
      .store (Ref.at "sib" (.var "p")) (.sym "NULL" 0),   -- 128
      .br (.eq (.var "id") (.sym "INIT_PID" 1)) 132,   -- 129
      .store (Ref.scalar "initp") (.var "p"),   -- 130
      .jmp 132,   -- 131
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 132
      .assign "np" (.sym "NULL" 0),   -- 133
      .assign "tj" (.var "nth"),   -- 134
      .assign "l" (.sym "&proc_lock" 1),   -- 135
      .assign "me" .cpu,   -- 136
      .load "self" (Ref.at "current" (.var "me")),   -- 137
      .br .tt 144,   -- 138
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 139
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 143,   -- 140
      .jmp 144,   -- 141
      .jmp 143,   -- 142
      .jmp 138,   -- 143
      .xchg "_" (Ref.at "tgrp" (.var "tj")) (.var "p"),   -- 144
      .xchg "_" (Ref.at "trun" (.var "tj")) (.lit 1),   -- 145
      .load "tf" (Ref.at "thr" (.var "p")),   -- 146
      .store (Ref.at "gnext" (.var "tj")) (.var "tf"),   -- 147
      .store (Ref.at "thr" (.var "p")) (.var "tj"),   -- 148
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 149
      .assign "nth" (.sym "THREAD_NONE" 0),   -- 150
      .jmp 154,   -- 151
      .xchg "_" (Ref.at "tused" (.var "nth")) (.lit 0),   -- 152
      .assign "nth" (.sym "THREAD_NONE" 0),   -- 153
      .jmp 155,   -- 154
      .jmp 376,   -- 155
      .br (.eq (.var "op") (.lit 1)) 199,   -- 156
      .choose "nth" (.lit 4),   -- 157
      .assign "nth" (.add (.var "nth") (.lit 1)),   -- 158
      .cas "old" (Ref.at "tused" (.var "nth")) (.lit 0) (.lit 1),   -- 159
      .br (.ne (.var "old") (.lit 0)) 163,   -- 160
      .assign "nth" (.sym "THREAD_NONE" 0),   -- 161
      .jmp 163,   -- 162
      .br (.ne (.var "nth") (.sym "THREAD_NONE" 0)) 198,   -- 163
      .assign "p" (.var "grp"),   -- 164
      .assign "l" (.sym "&proc_lock" 1),   -- 165
      .assign "me" .cpu,   -- 166
      .load "self" (Ref.at "current" (.var "me")),   -- 167
      .br .tt 174,   -- 168
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 169
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 173,   -- 170
      .jmp 174,   -- 171
      .jmp 173,   -- 172
      .jmp 168,   -- 173
      .load "nt" (Ref.at "nthr" (.var "p")),   -- 174
      .store (Ref.at "nthr" (.var "p")) (.add (.var "nt") (.lit 1)),   -- 175
      .load "id" (Ref.scalar "npid"),   -- 176
      .assign "id" (.add (.var "id") (.lit 1)),   -- 177
      .store (Ref.scalar "npid") (.var "id"),   -- 178
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 179
      .assign "tj" (.var "nth"),   -- 180
      .assign "l" (.sym "&proc_lock" 1),   -- 181
      .assign "me" .cpu,   -- 182
      .load "self" (Ref.at "current" (.var "me")),   -- 183
      .br .tt 190,   -- 184
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 185
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 189,   -- 186
      .jmp 190,   -- 187
      .jmp 189,   -- 188
      .jmp 184,   -- 189
      .xchg "_" (Ref.at "tgrp" (.var "tj")) (.var "p"),   -- 190
      .xchg "_" (Ref.at "trun" (.var "tj")) (.lit 1),   -- 191
      .load "tf" (Ref.at "thr" (.var "p")),   -- 192
      .store (Ref.at "gnext" (.var "tj")) (.var "tf"),   -- 193
      .store (Ref.at "thr" (.var "p")) (.var "tj"),   -- 194
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 195
      .assign "nth" (.sym "THREAD_NONE" 0),   -- 196
      .jmp 198,   -- 197
      .jmp 376,   -- 198
      .br (.eq (.var "op") (.lit 2)) 297,   -- 199
      .assign "p" (.var "grp"),   -- 200
      .assign "parent" (.var "grp"),   -- 201
      .assign "tj" (.var "th"),   -- 202
      .assign "l" (.sym "&proc_lock" 1),   -- 203
      .assign "me" .cpu,   -- 204
      .load "self" (Ref.at "current" (.var "me")),   -- 205
      .br .tt 212,   -- 206
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 207
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 211,   -- 208
      .jmp 212,   -- 209
      .jmp 211,   -- 210
      .jmp 206,   -- 211
      .load "nt" (Ref.at "nthr" (.var "p")),   -- 212
      .assign "nt" (.sub (.var "nt") (.lit 1)),   -- 213
      .store (Ref.at "nthr" (.var "p")) (.var "nt"),   -- 214
      .load "tn" (Ref.at "gnext" (.var "tj")),   -- 215
      .assign "tprev" (.sym "THREAD_NONE" 0),   -- 216
      .load "tq" (Ref.at "thr" (.var "p")),   -- 217
      .br (.and (.ne (.var "tq") (.sym "THREAD_NONE" 0)) (.ne (.var "tq") (.var "tj"))) 222,   -- 218
      .assign "tprev" (.var "tq"),   -- 219
      .load "tq" (Ref.at "gnext" (.var "tq")),   -- 220
      .jmp 218,   -- 221
      .br (.eq (.var "tq") (.sym "THREAD_NONE" 0)) 225,   -- 222
      .prim "proc_tree_bad_thread",   -- 223
      .jmp 229,   -- 224
      .br (.eq (.var "tprev") (.sym "THREAD_NONE" 0)) 228,   -- 225
      .store (Ref.at "thr" (.var "p")) (.var "tn"),   -- 226
      .jmp 229,   -- 227
      .store (Ref.at "gnext" (.var "tprev")) (.var "tn"),   -- 228
      .store (Ref.at "gnext" (.var "tj")) (.sym "THREAD_NONE" 0),   -- 229
      .br (.eq (.var "nt") (.lit 0)) 288,   -- 230
      .store (Ref.at "st" (.var "p")) (.sym "PROC_ZOMBIE" 2),   -- 231
      .load "ip" (Ref.scalar "initp"),   -- 232
      .load "c" (Ref.at "kids" (.var "p")),   -- 233
      .store (Ref.at "kids" (.var "p")) (.sym "NULL" 0),   -- 234
      .br (.ne (.var "c") (.sym "NULL" 0)) 266,   -- 235
      .load "nx" (Ref.at "sib" (.var "c")),   -- 236
      .br (.and (.ne (.var "ip") (.sym "NULL" 0)) (.ne (.var "ip") (.var "p"))) 244,   -- 237
      .store (Ref.at "par" (.var "c")) (.var "ip"),   -- 238
      .load "h" (Ref.at "kids" (.var "ip")),   -- 239
      .store (Ref.at "sib" (.var "c")) (.var "h"),   -- 240
      .store (Ref.at "kids" (.var "ip")) (.var "c"),   -- 241
      .prim "proc_tree_orphaned",   -- 242
      .jmp 264,   -- 243
      .store (Ref.at "par" (.var "c")) (.sym "NULL" 0),   -- 244
      .load "cs" (Ref.at "st" (.var "c")),   -- 245
      .br (.eq (.var "cs") (.sym "PROC_ZOMBIE" 2)) 264,   -- 246
      .assign "z" (.var "c"),   -- 247
      .load "zn" (Ref.at "nall" (.var "z")),   -- 248
      .assign "prev" (.sym "NULL" 0),   -- 249
      .load "q" (Ref.scalar "all"),   -- 250
      .br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 255,   -- 251
      .assign "prev" (.var "q"),   -- 252
      .load "q" (Ref.at "nall" (.var "q")),   -- 253
      .jmp 251,   -- 254
      .br (.eq (.var "q") (.sym "NULL" 0)) 258,   -- 255
      .prim "proc_table_bad_remove",   -- 256
      .jmp 262,   -- 257
      .br (.eq (.var "prev") (.sym "NULL" 0)) 261,   -- 258
      .store (Ref.scalar "all") (.var "zn"),   -- 259
      .jmp 262,   -- 260
      .store (Ref.at "nall" (.var "prev")) (.var "zn"),   -- 261
      .xchg "_" (Ref.at "used" (.var "c")) (.lit 0),   -- 262
      .jmp 264,   -- 263
      .assign "c" (.var "nx"),   -- 264
      .jmp 235,   -- 265
      .load "parent" (Ref.at "par" (.var "p")),   -- 266
      .br (.eq (.var "ip") (.var "p")) 270,   -- 267
      .store (Ref.scalar "initp") (.sym "NULL" 0),   -- 268
      .jmp 270,   -- 269
      .br (.eq (.var "parent") (.sym "NULL" 0)) 287,   -- 270
      .assign "z" (.var "p"),   -- 271
      .load "zn" (Ref.at "nall" (.var "z")),   -- 272
      .assign "prev" (.sym "NULL" 0),   -- 273
      .load "q" (Ref.scalar "all"),   -- 274
      .br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 279,   -- 275
      .assign "prev" (.var "q"),   -- 276
      .load "q" (Ref.at "nall" (.var "q")),   -- 277
      .jmp 275,   -- 278
      .br (.eq (.var "q") (.sym "NULL" 0)) 282,   -- 279
      .prim "proc_table_bad_remove",   -- 280
      .jmp 286,   -- 281
      .br (.eq (.var "prev") (.sym "NULL" 0)) 285,   -- 282
      .store (Ref.scalar "all") (.var "zn"),   -- 283
      .jmp 286,   -- 284
      .store (Ref.at "nall" (.var "prev")) (.var "zn"),   -- 285
      .jmp 287,   -- 286
      .jmp 288,   -- 287
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 288
      .xchg "_" (Ref.at "trun" (.var "th")) (.lit 0),   -- 289
      .xchg "_" (Ref.at "tused" (.var "th")) (.lit 0),   -- 290
      .br (.eq (.var "parent") (.sym "NULL" 0)) 294,   -- 291
      .xchg "_" (Ref.at "used" (.var "p")) (.lit 0),   -- 292
      .jmp 294,   -- 293
      .assign "grp" (.sym "NULL" 0),   -- 294
      .assign "th" (.sym "THREAD_NONE" 0),   -- 295
      .jmp 376,   -- 296
      .br (.eq (.var "op") (.lit 3)) 355,   -- 297
      .assign "p" (.var "grp"),   -- 298
      .choose "w" (.lit 5),   -- 299
      .assign "l" (.sym "&proc_lock" 1),   -- 300
      .assign "me" .cpu,   -- 301
      .load "self" (Ref.at "current" (.var "me")),   -- 302
      .br .tt 309,   -- 303
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 304
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 308,   -- 305
      .jmp 309,   -- 306
      .jmp 308,   -- 307
      .jmp 303,   -- 308
      .assign "z" (.sym "NULL" 0),   -- 309
      .load "c" (Ref.at "kids" (.var "p")),   -- 310
      .br (.ne (.var "c") (.sym "NULL" 0)) 319,   -- 311
      .load "cs" (Ref.at "st" (.var "c")),   -- 312
      .br (.and (.eq (.var "cs") (.sym "PROC_ZOMBIE" 2)) (.or (.eq (.var "w") (.sym "NULL" 0)) (.eq (.var "c") (.var "w")))) 317,   -- 313
      .assign "z" (.var "c"),   -- 314
      .assign "c" (.sym "NULL" 0),   -- 315
      .jmp 318,   -- 316
      .load "c" (Ref.at "sib" (.var "c")),   -- 317
      .jmp 311,   -- 318
      .br (.ne (.var "z") (.sym "NULL" 0)) 349,   -- 319
      .load "zn" (Ref.at "sib" (.var "z")),   -- 320
      .assign "prev" (.sym "NULL" 0),   -- 321
      .load "q" (Ref.at "kids" (.var "p")),   -- 322
      .br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 327,   -- 323
      .assign "prev" (.var "q"),   -- 324
      .load "q" (Ref.at "sib" (.var "q")),   -- 325
      .jmp 323,   -- 326
      .br (.eq (.var "q") (.sym "NULL" 0)) 330,   -- 327
      .prim "proc_tree_bad_child",   -- 328
      .jmp 334,   -- 329
      .br (.eq (.var "prev") (.sym "NULL" 0)) 333,   -- 330
      .store (Ref.at "kids" (.var "p")) (.var "zn"),   -- 331
      .jmp 334,   -- 332
      .store (Ref.at "sib" (.var "prev")) (.var "zn"),   -- 333
      .load "zn" (Ref.at "nall" (.var "z")),   -- 334
      .assign "prev" (.sym "NULL" 0),   -- 335
      .load "q" (Ref.scalar "all"),   -- 336
      .br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 341,   -- 337
      .assign "prev" (.var "q"),   -- 338
      .load "q" (Ref.at "nall" (.var "q")),   -- 339
      .jmp 337,   -- 340
      .br (.eq (.var "q") (.sym "NULL" 0)) 344,   -- 341
      .prim "proc_table_bad_remove",   -- 342
      .jmp 348,   -- 343
      .br (.eq (.var "prev") (.sym "NULL" 0)) 347,   -- 344
      .store (Ref.scalar "all") (.var "zn"),   -- 345
      .jmp 348,   -- 346
      .store (Ref.at "nall" (.var "prev")) (.var "zn"),   -- 347
      .jmp 349,   -- 348
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 349
      .br (.ne (.var "z") (.sym "NULL" 0)) 354,   -- 350
      .xchg "_" (Ref.at "used" (.var "z")) (.lit 0),   -- 351
      .assign "z" (.sym "NULL" 0),   -- 352
      .jmp 354,   -- 353
      .jmp 376,   -- 354
      .choose "want" (.add (.var "wb") (.lit 2)),   -- 355
      .assign "l" (.sym "&proc_lock" 1),   -- 356
      .assign "me" .cpu,   -- 357
      .load "self" (Ref.at "current" (.var "me")),   -- 358
      .br .tt 365,   -- 359
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 360
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 364,   -- 361
      .jmp 365,   -- 362
      .jmp 364,   -- 363
      .jmp 359,   -- 364
      .load "wb" (Ref.scalar "npid"),   -- 365
      .load "q" (Ref.scalar "all"),   -- 366
      .br (.ne (.var "q") (.sym "NULL" 0)) 374,   -- 367
      .load "qp" (Ref.at "pid" (.var "q")),   -- 368
      .br (.eq (.var "qp") (.var "want")) 372,   -- 369
      .jmp 374,   -- 370
      .jmp 372,   -- 371
      .load "q" (Ref.at "nall" (.var "q")),   -- 372
      .jmp 367,   -- 373
      .label "found",   -- 374
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 375
      .jmp 2   -- 376
    ] := by
  decide +kernel

end Proc.Tree
