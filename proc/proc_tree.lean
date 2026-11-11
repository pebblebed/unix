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
(PROC_LIVE or PROC_ZOMBIE), `nthr[p]` (its live threads), `par[p]`,
and `kids[p]` (its children, through `sib`); `initp` is init while it
lives. All of it is written under proc_lock and nowhere else.

    proc_tree_enter(p, parent)   a new group joins the table and its
                                 parent's children, with the next pid
                                 and one thread to come; pid 1 is init.
    proc_tree_thread_in(p)       a thread to come is counted; its id.
    proc_tree_thread_out(p)      a thread leaves; whether it was the
                                 last.
    proc_tree_exit(p)            the last thread is out: p is a
                                 zombie; its children go to init, or,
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
that is all the proofs know of the callers' locking. The bad path,
an unlink of a record that is not among its parent's children, is a
primitive that does not return in the C (proc/proc_tree_prims.h) and
a no-op in the model, and writes nothing, as the table's is.

The test program. A CPU is a thread of a group (`grp`) or of none.
CPU 0, once, as the kernel does: a record from the allocator entered
with no parent, which is init, pid 1. A thread that proc_tree_enter
or proc_tree_thread_in counted is `unborn` until some CPU of no group
takes it up (the scheduler running a new thread; `unborn[p]` is the
test's word, not the kernel's). A thread of a group, forever, one of:
fork (a record from the allocator, entered under its own group), a
new thread of its group, leave (thread_out; if it was the last,
exit; a record that left with no parent is freed after the release),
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
The semantics is sequentially consistent.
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
/-- The test's word: threads of a group counted and not yet running. -/
def unbornOf (p : Expr) : Ref := Ref.at "unborn" p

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
              .store (kidsOf (.var "ip")) (.var "c") ])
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

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  let lock : Stmt := .seq (.assign "l" lockSym) (.call "adaptive_acquire(&proc_lock)" acq)
  let unlock : Stmt := .call "adaptive_release(&proc_lock)" rel
  .seq initCpu
  (.«while» .tt (seqs
    [ .choose "op" (.lit 5),
      .ite (.eq (.var "grp") cNULL)
        -- a CPU that is no group's thread
        (.ite (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0)))
          -- the kernel starts init
          (seqs
            [ .assign "bt" (.lit 1),
              allocS,
              .ite (.ne (.var "np") cNULL)
                (seqs
                  [ .assign "p" (.var "np"),
                    .assign "parent" cNULL,
                    lock,
                    .call "proc_tree_enter(p, parent)" enterS,
                    unlock,
                    .fetchAdd "_" (unbornOf (.var "np")) (.lit 1),
                    .assign "np" cNULL ])
                .skip ])
          -- take up a thread that was counted and is not yet running
          (seqs
            [ .choose "a" (.lit NPROC),
              .assign "a" (.add (.var "a") (.lit 1)),
              .load "u" (unbornOf (.var "a")),
              .ite (.ne (.var "u") (.lit 0))
                (seqs
                  [ .cas "old" (unbornOf (.var "a")) (.var "u") (.sub (.var "u") (.lit 1)),
                    .ite (.eq (.var "old") (.var "u")) (.assign "grp" (.var "a")) .skip ])
                .skip ]))
        -- a thread of group `me`
        (.ite (.eq (.var "op") (.lit 0))
          -- fork
          (seqs
            [ allocS,
              .ite (.ne (.var "np") cNULL)
                (seqs
                  [ .assign "p" (.var "np"),
                    .assign "parent" (.var "grp"),
                    lock,
                    .call "proc_tree_enter(p, parent)" enterS,
                    unlock,
                    .fetchAdd "_" (unbornOf (.var "np")) (.lit 1),
                    .assign "np" cNULL ])
                .skip ])
        (.ite (.eq (.var "op") (.lit 1))
          -- a new thread of the group
          (seqs
            [ .assign "p" (.var "grp"),
              lock,
              .call "proc_tree_thread_in(p)" threadInS,
              unlock,
              .fetchAdd "_" (unbornOf (.var "grp")) (.lit 1) ])
        (.ite (.eq (.var "op") (.lit 2))
          -- leave the group
          (seqs
            [ .assign "p" (.var "grp"),
              .assign "parent" (.var "grp"),
              lock,
              .call "proc_tree_thread_out(p)" threadOutS,
              .ite (.eq (.var "nt") (.lit 0))
                (.call "proc_tree_exit(p)" exitS)
                .skip,
              unlock,
              .ite (.eq (.var "parent") cNULL)
                (.call "proc_tree_free(p)" (.xchg "_" (usedOf (.var "p")) (.lit 0)))
                .skip,
              .assign "grp" cNULL ])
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
      .br .tt 281,   -- 2
      .choose "op" (.lit 5),   -- 3
      .br (.eq (.var "grp") (.sym "NULL" 0)) 60,   -- 4
      .br (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) 50,   -- 5
      .assign "bt" (.lit 1),   -- 6
      .choose "np" (.lit 4),   -- 7
      .assign "np" (.add (.var "np") (.lit 1)),   -- 8
      .cas "old" (Ref.at "used" (.var "np")) (.lit 0) (.lit 1),   -- 9
      .br (.ne (.var "old") (.lit 0)) 13,   -- 10
      .assign "np" (.sym "NULL" 0),   -- 11
      .jmp 13,   -- 12
      .br (.ne (.var "np") (.sym "NULL" 0)) 49,   -- 13
      .assign "p" (.var "np"),   -- 14
      .assign "parent" (.sym "NULL" 0),   -- 15
      .assign "l" (.sym "&proc_lock" 1),   -- 16
      .assign "me" .cpu,   -- 17
      .load "self" (Ref.at "current" (.var "me")),   -- 18
      .br .tt 25,   -- 19
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 20
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 24,   -- 21
      .jmp 25,   -- 22
      .jmp 24,   -- 23
      .jmp 19,   -- 24
      .load "id" (Ref.scalar "npid"),   -- 25
      .assign "id" (.add (.var "id") (.lit 1)),   -- 26
      .store (Ref.scalar "npid") (.var "id"),   -- 27
      .store (Ref.at "pid" (.var "p")) (.var "id"),   -- 28
      .load "h" (Ref.scalar "all"),   -- 29
      .store (Ref.at "nall" (.var "p")) (.var "h"),   -- 30
      .store (Ref.scalar "all") (.var "p"),   -- 31
      .store (Ref.at "st" (.var "p")) (.sym "PROC_LIVE" 1),   -- 32
      .store (Ref.at "nthr" (.var "p")) (.lit 1),   -- 33
      .store (Ref.at "kids" (.var "p")) (.sym "NULL" 0),   -- 34
      .store (Ref.at "par" (.var "p")) (.var "parent"),   -- 35
      .br (.ne (.var "parent") (.sym "NULL" 0)) 41,   -- 36
      .load "h" (Ref.at "kids" (.var "parent")),   -- 37
      .store (Ref.at "sib" (.var "p")) (.var "h"),   -- 38
      .store (Ref.at "kids" (.var "parent")) (.var "p"),   -- 39
      .jmp 42,   -- 40
      .store (Ref.at "sib" (.var "p")) (.sym "NULL" 0),   -- 41
      .br (.eq (.var "id") (.sym "INIT_PID" 1)) 45,   -- 42
      .store (Ref.scalar "initp") (.var "p"),   -- 43
      .jmp 45,   -- 44
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 45
      .fetchAdd "_" (Ref.at "unborn" (.var "np")) (.lit 1),   -- 46
      .assign "np" (.sym "NULL" 0),   -- 47
      .jmp 49,   -- 48
      .jmp 59,   -- 49
      .choose "a" (.lit 4),   -- 50
      .assign "a" (.add (.var "a") (.lit 1)),   -- 51
      .load "u" (Ref.at "unborn" (.var "a")),   -- 52
      .br (.ne (.var "u") (.lit 0)) 59,   -- 53
      .cas "old" (Ref.at "unborn" (.var "a")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 54
      .br (.eq (.var "old") (.var "u")) 58,   -- 55
      .assign "grp" (.var "a"),   -- 56
      .jmp 58,   -- 57
      .jmp 59,   -- 58
      .jmp 280,   -- 59
      .br (.eq (.var "op") (.lit 0)) 104,   -- 60
      .choose "np" (.lit 4),   -- 61
      .assign "np" (.add (.var "np") (.lit 1)),   -- 62
      .cas "old" (Ref.at "used" (.var "np")) (.lit 0) (.lit 1),   -- 63
      .br (.ne (.var "old") (.lit 0)) 67,   -- 64
      .assign "np" (.sym "NULL" 0),   -- 65
      .jmp 67,   -- 66
      .br (.ne (.var "np") (.sym "NULL" 0)) 103,   -- 67
      .assign "p" (.var "np"),   -- 68
      .assign "parent" (.var "grp"),   -- 69
      .assign "l" (.sym "&proc_lock" 1),   -- 70
      .assign "me" .cpu,   -- 71
      .load "self" (Ref.at "current" (.var "me")),   -- 72
      .br .tt 79,   -- 73
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 74
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 78,   -- 75
      .jmp 79,   -- 76
      .jmp 78,   -- 77
      .jmp 73,   -- 78
      .load "id" (Ref.scalar "npid"),   -- 79
      .assign "id" (.add (.var "id") (.lit 1)),   -- 80
      .store (Ref.scalar "npid") (.var "id"),   -- 81
      .store (Ref.at "pid" (.var "p")) (.var "id"),   -- 82
      .load "h" (Ref.scalar "all"),   -- 83
      .store (Ref.at "nall" (.var "p")) (.var "h"),   -- 84
      .store (Ref.scalar "all") (.var "p"),   -- 85
      .store (Ref.at "st" (.var "p")) (.sym "PROC_LIVE" 1),   -- 86
      .store (Ref.at "nthr" (.var "p")) (.lit 1),   -- 87
      .store (Ref.at "kids" (.var "p")) (.sym "NULL" 0),   -- 88
      .store (Ref.at "par" (.var "p")) (.var "parent"),   -- 89
      .br (.ne (.var "parent") (.sym "NULL" 0)) 95,   -- 90
      .load "h" (Ref.at "kids" (.var "parent")),   -- 91
      .store (Ref.at "sib" (.var "p")) (.var "h"),   -- 92
      .store (Ref.at "kids" (.var "parent")) (.var "p"),   -- 93
      .jmp 96,   -- 94
      .store (Ref.at "sib" (.var "p")) (.sym "NULL" 0),   -- 95
      .br (.eq (.var "id") (.sym "INIT_PID" 1)) 99,   -- 96
      .store (Ref.scalar "initp") (.var "p"),   -- 97
      .jmp 99,   -- 98
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 99
      .fetchAdd "_" (Ref.at "unborn" (.var "np")) (.lit 1),   -- 100
      .assign "np" (.sym "NULL" 0),   -- 101
      .jmp 103,   -- 102
      .jmp 280,   -- 103
      .br (.eq (.var "op") (.lit 1)) 123,   -- 104
      .assign "p" (.var "grp"),   -- 105
      .assign "l" (.sym "&proc_lock" 1),   -- 106
      .assign "me" .cpu,   -- 107
      .load "self" (Ref.at "current" (.var "me")),   -- 108
      .br .tt 115,   -- 109
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 110
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 114,   -- 111
      .jmp 115,   -- 112
      .jmp 114,   -- 113
      .jmp 109,   -- 114
      .load "nt" (Ref.at "nthr" (.var "p")),   -- 115
      .store (Ref.at "nthr" (.var "p")) (.add (.var "nt") (.lit 1)),   -- 116
      .load "id" (Ref.scalar "npid"),   -- 117
      .assign "id" (.add (.var "id") (.lit 1)),   -- 118
      .store (Ref.scalar "npid") (.var "id"),   -- 119
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 120
      .fetchAdd "_" (Ref.at "unborn" (.var "grp")) (.lit 1),   -- 121
      .jmp 280,   -- 122
      .br (.eq (.var "op") (.lit 2)) 201,   -- 123
      .assign "p" (.var "grp"),   -- 124
      .assign "parent" (.var "grp"),   -- 125
      .assign "l" (.sym "&proc_lock" 1),   -- 126
      .assign "me" .cpu,   -- 127
      .load "self" (Ref.at "current" (.var "me")),   -- 128
      .br .tt 135,   -- 129
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 130
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 134,   -- 131
      .jmp 135,   -- 132
      .jmp 134,   -- 133
      .jmp 129,   -- 134
      .load "nt" (Ref.at "nthr" (.var "p")),   -- 135
      .assign "nt" (.sub (.var "nt") (.lit 1)),   -- 136
      .store (Ref.at "nthr" (.var "p")) (.var "nt"),   -- 137
      .br (.eq (.var "nt") (.lit 0)) 195,   -- 138
      .store (Ref.at "st" (.var "p")) (.sym "PROC_ZOMBIE" 2),   -- 139
      .load "ip" (Ref.scalar "initp"),   -- 140
      .load "c" (Ref.at "kids" (.var "p")),   -- 141
      .store (Ref.at "kids" (.var "p")) (.sym "NULL" 0),   -- 142
      .br (.ne (.var "c") (.sym "NULL" 0)) 173,   -- 143
      .load "nx" (Ref.at "sib" (.var "c")),   -- 144
      .br (.and (.ne (.var "ip") (.sym "NULL" 0)) (.ne (.var "ip") (.var "p"))) 151,   -- 145
      .store (Ref.at "par" (.var "c")) (.var "ip"),   -- 146
      .load "h" (Ref.at "kids" (.var "ip")),   -- 147
      .store (Ref.at "sib" (.var "c")) (.var "h"),   -- 148
      .store (Ref.at "kids" (.var "ip")) (.var "c"),   -- 149
      .jmp 171,   -- 150
      .store (Ref.at "par" (.var "c")) (.sym "NULL" 0),   -- 151
      .load "cs" (Ref.at "st" (.var "c")),   -- 152
      .br (.eq (.var "cs") (.sym "PROC_ZOMBIE" 2)) 171,   -- 153
      .assign "z" (.var "c"),   -- 154
      .load "zn" (Ref.at "nall" (.var "z")),   -- 155
      .assign "prev" (.sym "NULL" 0),   -- 156
      .load "q" (Ref.scalar "all"),   -- 157
      .br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 162,   -- 158
      .assign "prev" (.var "q"),   -- 159
      .load "q" (Ref.at "nall" (.var "q")),   -- 160
      .jmp 158,   -- 161
      .br (.eq (.var "q") (.sym "NULL" 0)) 165,   -- 162
      .prim "proc_table_bad_remove",   -- 163
      .jmp 169,   -- 164
      .br (.eq (.var "prev") (.sym "NULL" 0)) 168,   -- 165
      .store (Ref.scalar "all") (.var "zn"),   -- 166
      .jmp 169,   -- 167
      .store (Ref.at "nall" (.var "prev")) (.var "zn"),   -- 168
      .xchg "_" (Ref.at "used" (.var "c")) (.lit 0),   -- 169
      .jmp 171,   -- 170
      .assign "c" (.var "nx"),   -- 171
      .jmp 143,   -- 172
      .load "parent" (Ref.at "par" (.var "p")),   -- 173
      .br (.eq (.var "ip") (.var "p")) 177,   -- 174
      .store (Ref.scalar "initp") (.sym "NULL" 0),   -- 175
      .jmp 177,   -- 176
      .br (.eq (.var "parent") (.sym "NULL" 0)) 194,   -- 177
      .assign "z" (.var "p"),   -- 178
      .load "zn" (Ref.at "nall" (.var "z")),   -- 179
      .assign "prev" (.sym "NULL" 0),   -- 180
      .load "q" (Ref.scalar "all"),   -- 181
      .br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 186,   -- 182
      .assign "prev" (.var "q"),   -- 183
      .load "q" (Ref.at "nall" (.var "q")),   -- 184
      .jmp 182,   -- 185
      .br (.eq (.var "q") (.sym "NULL" 0)) 189,   -- 186
      .prim "proc_table_bad_remove",   -- 187
      .jmp 193,   -- 188
      .br (.eq (.var "prev") (.sym "NULL" 0)) 192,   -- 189
      .store (Ref.scalar "all") (.var "zn"),   -- 190
      .jmp 193,   -- 191
      .store (Ref.at "nall" (.var "prev")) (.var "zn"),   -- 192
      .jmp 194,   -- 193
      .jmp 195,   -- 194
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 195
      .br (.eq (.var "parent") (.sym "NULL" 0)) 199,   -- 196
      .xchg "_" (Ref.at "used" (.var "p")) (.lit 0),   -- 197
      .jmp 199,   -- 198
      .assign "grp" (.sym "NULL" 0),   -- 199
      .jmp 280,   -- 200
      .br (.eq (.var "op") (.lit 3)) 259,   -- 201
      .assign "p" (.var "grp"),   -- 202
      .choose "w" (.lit 5),   -- 203
      .assign "l" (.sym "&proc_lock" 1),   -- 204
      .assign "me" .cpu,   -- 205
      .load "self" (Ref.at "current" (.var "me")),   -- 206
      .br .tt 213,   -- 207
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 208
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 212,   -- 209
      .jmp 213,   -- 210
      .jmp 212,   -- 211
      .jmp 207,   -- 212
      .assign "z" (.sym "NULL" 0),   -- 213
      .load "c" (Ref.at "kids" (.var "p")),   -- 214
      .br (.ne (.var "c") (.sym "NULL" 0)) 223,   -- 215
      .load "cs" (Ref.at "st" (.var "c")),   -- 216
      .br (.and (.eq (.var "cs") (.sym "PROC_ZOMBIE" 2)) (.or (.eq (.var "w") (.sym "NULL" 0)) (.eq (.var "c") (.var "w")))) 221,   -- 217
      .assign "z" (.var "c"),   -- 218
      .assign "c" (.sym "NULL" 0),   -- 219
      .jmp 222,   -- 220
      .load "c" (Ref.at "sib" (.var "c")),   -- 221
      .jmp 215,   -- 222
      .br (.ne (.var "z") (.sym "NULL" 0)) 253,   -- 223
      .load "zn" (Ref.at "sib" (.var "z")),   -- 224
      .assign "prev" (.sym "NULL" 0),   -- 225
      .load "q" (Ref.at "kids" (.var "p")),   -- 226
      .br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 231,   -- 227
      .assign "prev" (.var "q"),   -- 228
      .load "q" (Ref.at "sib" (.var "q")),   -- 229
      .jmp 227,   -- 230
      .br (.eq (.var "q") (.sym "NULL" 0)) 234,   -- 231
      .prim "proc_tree_bad_child",   -- 232
      .jmp 238,   -- 233
      .br (.eq (.var "prev") (.sym "NULL" 0)) 237,   -- 234
      .store (Ref.at "kids" (.var "p")) (.var "zn"),   -- 235
      .jmp 238,   -- 236
      .store (Ref.at "sib" (.var "prev")) (.var "zn"),   -- 237
      .load "zn" (Ref.at "nall" (.var "z")),   -- 238
      .assign "prev" (.sym "NULL" 0),   -- 239
      .load "q" (Ref.scalar "all"),   -- 240
      .br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 245,   -- 241
      .assign "prev" (.var "q"),   -- 242
      .load "q" (Ref.at "nall" (.var "q")),   -- 243
      .jmp 241,   -- 244
      .br (.eq (.var "q") (.sym "NULL" 0)) 248,   -- 245
      .prim "proc_table_bad_remove",   -- 246
      .jmp 252,   -- 247
      .br (.eq (.var "prev") (.sym "NULL" 0)) 251,   -- 248
      .store (Ref.scalar "all") (.var "zn"),   -- 249
      .jmp 252,   -- 250
      .store (Ref.at "nall" (.var "prev")) (.var "zn"),   -- 251
      .jmp 253,   -- 252
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 253
      .br (.ne (.var "z") (.sym "NULL" 0)) 258,   -- 254
      .xchg "_" (Ref.at "used" (.var "z")) (.lit 0),   -- 255
      .assign "z" (.sym "NULL" 0),   -- 256
      .jmp 258,   -- 257
      .jmp 280,   -- 258
      .choose "want" (.add (.var "wb") (.lit 2)),   -- 259
      .assign "l" (.sym "&proc_lock" 1),   -- 260
      .assign "me" .cpu,   -- 261
      .load "self" (Ref.at "current" (.var "me")),   -- 262
      .br .tt 269,   -- 263
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 264
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 268,   -- 265
      .jmp 269,   -- 266
      .jmp 268,   -- 267
      .jmp 263,   -- 268
      .load "wb" (Ref.scalar "npid"),   -- 269
      .load "q" (Ref.scalar "all"),   -- 270
      .br (.ne (.var "q") (.sym "NULL" 0)) 278,   -- 271
      .load "qp" (Ref.at "pid" (.var "q")),   -- 272
      .br (.eq (.var "qp") (.var "want")) 276,   -- 273
      .jmp 278,   -- 274
      .jmp 276,   -- 275
      .load "q" (Ref.at "nall" (.var "q")),   -- 276
      .jmp 271,   -- 277
      .label "found",   -- 278
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 279
      .jmp 2   -- 280
    ] := by
  decide +kernel

end Proc.Tree
