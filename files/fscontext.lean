-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Count
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/fscontext.lean

Filesystem contexts (files/INVARIANTS.md, "References"; PLAN.md,
decision 16): the program, emitted as files/fscontext.c by
fscontext_gen.lean, and the invariant; the step theorem is
fscontext_step.lean's closers over fscontext_w1..2.lean's windows, and
fscontext_inv.lean carries it to the program with the adaptive lock's
real bodies and states the theorems; fscontext_tso.lean carries those
to x86-TSO. The module has files/fdg.lean's shape throughout, less its
storages, and that file's header says how the pieces fit.

A context is a group's root and current directory, each a vnode
reference under one adaptive lock, an independently exchanged umask,
and a count of the groups sharing it. The model's words: `slot` at `c * 2` (the
root) and `c * 2 + 1` (the current directory), `umask` and `refs` per
context, `vcnt` per vnode (vfs.c's `v->refs`), `clive` per context
(the allocator's view: 1 while allocated), and the test's `box`.
Contexts are 1..NC and vnodes 1..NV in the test.

The lock is the adaptive lock through its specification
(concurrency/adaptive_spec.lean): `l` is the context, by a ghost
assignment. The calls the module makes but does not emit are vfs.c's
`vnode_get` and `vnode_put` (an atomic increment of the count, a
compare-and-swap decrement whose exchange from one is the last; the
release that follows acts on nothing the module reads) and
fscontext_alloc.c's `fscontext_alloc` and `fscontext_free` (a context
no one names, its vnode words zero, lock free, one share; the free of
one whose words are empty and whose last share is gone, an exchange:
`kfree` takes the slab's lock before the memory can be handed out
again, which fscontext_tso.lean needs). Those are their contracts,
and the files that implement them are trusted.

The test runs every operation on any number of CPUs: a CPU is a
thread of a group whose context is `tab`, with a vnode reference in
its hand (`hv`) as a path walk leaves one; it makes a context from
the vnode in hand, copies its context and offers the copy in the box,
offers a share, takes one, leaves, makes a vnode, reads the current
directory or the root into its hand, sets the current directory from
its hand, or drops its hand. After the drops it may exchange its
context's umask. So contexts are shared by any number of CPUs,
copied while shared, and closed by whichever put is last.

The invariant (`Inv`): each CPU's facts about its locals (`LocOK`)
and about the shared words it has a stake in (`GlobOK`: what the lock
holder read, the new context's words empty until stored, the closing
context's emptied), at most one stake per context (`excl`: its lock,
its filling, its allocation, its teardown), two counts (a vnode's
count is the context words naming it plus what the CPUs hold,
`heldV`; a context's is the shares held, `heldC`, and the one in the
box), and that an allocated context's two words are never NULL but
while a CPU is filling or closing it (`nz`), so what a lock holder
reads there is a vnode (`Inv.locked_full`).

What is assumed beyond the model: nothing of memory ordering (the
proof here is under SC; fscontext_tso.lean carries it to x86-TSO); no
wrap of a count (proved: a count is never decremented from 0); that a
vnode handed to `fscontext_new` or `fscontext_set_cwd` is one, not
NULL, with a reference the caller holds, which is the callers' (the
test hands in what is in its hand only when that is a vnode; from
there the words are never NULL, proved); `choose` and the box model
the callers (clone, chdir and the path walk in proc.c, calls.c and
vfs.c, trusted).

One difference from the C this replaces: the last put stores NULL to
the root and the current directory before it drops each, so that a
freed context's words name nothing, as the descriptor table's
teardown empties its slots.
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Files.Fsc
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Constants and words -/

/-- Contexts are 1..NC in the test, vnodes 1..NV. -/
def NC : Nat := 3
def NV : Nat := 3

def NONE : Expr := .sym "NULL" 0
/-- The umask a new context starts with. -/
def umask0 : Expr := .sym "022" 18

/-- A context's two vnode words, one name: `c * 2` is its root and
`c * 2 + 1` its current directory. -/
def slotOf (t : Expr) (j : Nat) : Ref := Ref.at "slot" (.add (.mul t (.lit 2)) (.lit j))
def umaskOf (t : Expr) : Ref := Ref.at "umask" t
/-- A context's count of sharing groups. -/
def refsOf (t : Expr) : Ref := Ref.at "refs" t
/-- A vnode's count of references (vfs.c's `v->refs`). -/
def vcntOf (x : Expr) : Ref := Ref.at "vcnt" x
/-- The allocator's view of a context: 1 while it is allocated. -/
def cliveOf (t : Expr) : Ref := Ref.at "clive" t
/-- The test's mailbox, through which a share passes between CPUs. -/
def boxRef : Ref := Ref.scalar "box"

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def v (x : String) : Expr := .var x

/-! ## The program -/

/-- Take context `t`'s lock: the model's lock index `l` is the context
(a ghost assignment: the C names the lock by its address). -/
def lockOn (t : String) (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (v t))) (.call s!"adaptive_acquire(&{t}->lock)" acq)
def unlockOn (t : String) (rel : Stmt) : Stmt := .call s!"adaptive_release(&{t}->lock)" rel

/-- An atomic decrement, as a compare-and-swap loop: `ov` is the value
the successful exchange replaced. -/
def decr (r : Ref) : Stmt := seqs [
  .load "ov" r,
  .cas "sn" r (v "ov") (.sub (v "ov") (.lit 1)),
  .«while» (.ne (v "sn") (v "ov"))
    (.seq (.assign "ov" (v "sn")) (.cas "sn" r (v "ov") (.sub (v "ov") (.lit 1))))]

/-- vfs.c's `vnode_get` and `vnode_put` on the count (the release at
zero is on state the module does not model). -/
def vnodeGet (x : String) : Stmt := .call s!"vnode_get({x})" (.fetchAdd "_" (vcntOf (v x)) (.lit 1))
def vnodePut (x : String) : Stmt := .call s!"vnode_put({x})" (decr (vcntOf (v x)))

/-- `nt = fscontext_alloc()`, the trusted allocator
(files/fscontext_alloc.c): a context not allocated, its vnode words
zero and its lock free, made live with one share; or none. -/
def allocBody : Stmt := seqs [
  .choose "nt" (.lit (NC + 1)),
  .ite (.ne (v "nt") (.lit 0))
    (seqs [.cas "ok" (cliveOf (v "nt")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0))
             (.store (refsOf (v "nt")) (.lit 1))
             (.assign "nt" (.lit 0))])
    .skip]

/-- `fscontext_new(root)`: a context whose root and current directory
are `root`, each with a reference of its own. -/
def new : Stmt := .block (seqs [
  .call "nt = fscontext_alloc()" allocBody,
  .ite (.eq (v "nt") NONE) .ret .skip,
  vnodeGet "root",
  .store (slotOf (v "nt") 0) (v "root"),
  vnodeGet "root",
  .store (slotOf (v "nt") 1) (v "root"),
  .store (umaskOf (v "nt")) umask0])

/-- `fscontext_copy(src)`: a new context naming the same two vnodes,
each with one more reference, and the same umask. -/
def copy (acq rel : Stmt) : Stmt := .block (seqs [
  .call "nt = fscontext_alloc()" allocBody,
  .ite (.eq (v "nt") NONE) .ret .skip,
  lockOn "src" acq,
  .load "f" (slotOf (v "src") 0),
  vnodeGet "f",
  .store (slotOf (v "nt") 0) (v "f"),
  .load "f" (slotOf (v "src") 1),
  vnodeGet "f",
  .store (slotOf (v "nt") 1) (v "f"),
  .load "e" (umaskOf (v "src")),
  .store (umaskOf (v "nt")) (v "e"),
  unlockOn "src" rel])

/-- `fscontext_get(fc)`: one more sharing group. -/
def get : Stmt := .fetchAdd "_" (refsOf (v "fc")) (.lit 1)

/-- `fscontext_put(fc)`: one fewer; the last drops the two vnodes
(with no lock: nobody else can reach the context) and frees it (the
allocator's free, an exchange: see the header). -/
def put : Stmt := .block (seqs [
  decr (refsOf (v "fc")),
  .ite (.ne (v "ov") (.lit 1)) .ret .skip,
  .load "f" (slotOf (v "fc") 0),
  .store (slotOf (v "fc") 0) NONE,
  vnodePut "f",
  .load "f" (slotOf (v "fc") 1),
  .store (slotOf (v "fc") 1) NONE,
  vnodePut "f",
  .call "fscontext_free(fc)" (.xchg "_" (cliveOf (v "fc")) (.lit 0))])

/-- `f = fscontext_cwd(fc)`: the current directory, with a reference
for the caller. -/
def cwd (acq rel : Stmt) : Stmt := seqs [
  lockOn "fc" acq,
  .load "f" (slotOf (v "fc") 1),
  vnodeGet "f",
  unlockOn "fc" rel]

/-- `f = fscontext_root(fc)`: the root, with a reference for the caller. -/
def root (acq rel : Stmt) : Stmt := seqs [
  lockOn "fc" acq,
  .load "f" (slotOf (v "fc") 0),
  vnodeGet "f",
  unlockOn "fc" rel]

/-- `fscontext_set_cwd(fc, nv)`: the current directory becomes `nv`,
taking over the caller's reference; the old one's is dropped with no
lock held. -/
def setDir (slot : Ref) (acq rel : Stmt) : Stmt := seqs [
  lockOn "fc" acq,
  .load "f" slot,
  .store slot (v "nv"),
  unlockOn "fc" rel,
  vnodePut "f"]

def setRoot := setDir (slotOf (v "fc") 0)
def setCwd := setDir (slotOf (v "fc") 1)

/-- Operations 8 and 9 select the two specializations of the same setter. -/
def selected : Ref := Ref.at "slot" (.add (.mul (v "fc") (.lit 2)) (.sub (v "op") (.lit 8)))

/-- `e = fscontext_umask(fc, mask)`. -/
def umaskS : Stmt := .xchg "e" (umaskOf (v "fc")) (v "mask")

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | 8, [s, drop] => .ite (.lt (v "op") (.lit 10)) s drop
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

/-- What every CPU in the proof runs, forever. A CPU is a thread of a
group whose context is `tab` (0: none), with a vnode reference in hand
(`hv`, 0: none), as a path walk leaves one. It makes a context from the
vnode in hand, copies its context and offers the copy in the box,
offers a share of its context, takes one from the box when it has
none, leaves its context, makes a vnode, reads its context's current
directory or root into its hand, sets the current directory from its
hand, or drops what is in its hand. A share or a vnode the CPU is done
with is dropped once, at the end of the round (`pt`, `pv`). -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (seqs [
    .choose "op" (.lit 11),
    opChain 0 [
      -- 0: make a context
      .ite (.and (.eq (v "tab") (.lit 0)) (.ne (v "hv") (.lit 0)))
        (seqs [.assign "root" (v "hv"), .call "nt = fscontext_new(root)" new, .assign "tab" (v "nt")])
        .skip,
      -- 1: copy it, offering the copy
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "src" (v "tab"),
               .call "nt = fscontext_copy(src)" (copy acq rel),
               .ite (.ne (v "nt") (.lit 0))
                 (seqs [.cas "bx" boxRef (.lit 0) (v "nt"),
                        .ite (.ne (v "bx") (.lit 0)) (.assign "pt" (v "nt")) .skip])
                 .skip])
        .skip,
      -- 2: offer a share
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fc" (v "tab"),
               .call "fscontext_get(fc)" get,
               .cas "bx" boxRef (.lit 0) (v "tab"),
               .ite (.ne (v "bx") (.lit 0)) (.assign "pt" (v "tab")) .skip])
        .skip,
      -- 3: take one
      .ite (.eq (v "tab") (.lit 0)) (.xchg "tab" boxRef (.lit 0)) .skip,
      -- 4: leave
      .ite (.ne (v "tab") (.lit 0)) (.seq (.assign "pt" (v "tab")) (.assign "tab" (.lit 0))) .skip,
      -- 5: make a vnode, into the hand
      .ite (.eq (v "hv") (.lit 0))
        (seqs [.choose "mv" (.lit NV),
               .assign "mv" (.add (v "mv") (.lit 1)),
               .cas "ok" (vcntOf (v "mv")) (.lit 0) (.lit 1),
               .ite (.eq (v "ok") (.lit 0)) (.assign "hv" (v "mv")) .skip])
        .skip,
      -- 6: the current directory, into the hand
      .ite (.and (.ne (v "tab") (.lit 0)) (.eq (v "hv") (.lit 0)))
        (seqs [.assign "fc" (v "tab"), .call "f = fscontext_cwd(fc)" (cwd acq rel), .assign "hv" (v "f")])
        .skip,
      -- 7: the root, into the hand
      .ite (.and (.ne (v "tab") (.lit 0)) (.eq (v "hv") (.lit 0)))
        (seqs [.assign "fc" (v "tab"), .call "f = fscontext_root(fc)" (root acq rel), .assign "hv" (v "f")])
        .skip,
      -- 8, 9: set the root or current directory from the hand
      .ite (.and (.ne (v "tab") (.lit 0)) (.ne (v "hv") (.lit 0)))
        (seqs [.assign "fc" (v "tab"), .assign "nv" (v "hv"),
               .call "setDir(fc, nv)" (setDir selected acq rel), .assign "hv" (.lit 0)])
        .skip,
      -- 10: drop the hand
      .ite (.ne (v "hv") (.lit 0)) (.seq (.assign "pv" (v "hv")) (.assign "hv" (.lit 0))) .skip],
    -- the round's drops
    .ite (.ne (v "pt") (.lit 0))
      (seqs [.assign "fc" (v "pt"), .call "fscontext_put(fc)" put, .assign "pt" (.lit 0)])
      .skip,
    .ite (.ne (v "pv") (.lit 0))
      (seqs [.assign "f" (v "pv"), vnodePut "f", .assign "pv" (.lit 0)])
      .skip,
    -- sys_umask masks to 0777 (files/calls.c). Choice 512 skips the call.
    .choose "mask" (.lit 513),
    .ite (.and (.ne (v "tab") (.lit 0)) (.lt (v "mask") (.lit 512)))
      (.seq (.assign "fc" (v "tab")) (.call "e = fscontext_umask(fc, mask)" umaskS))
      .skip]))

/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0

variable {n : Nat}

set_option maxRecDepth 16000 in
/-- The abstract program as a literal. -/
def progAL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 208,   -- 2
      .choose "op" (.lit 11),   -- 3
      .br (.eq (.var "op") (.lit 0)) 26,   -- 4
      .br (.and (.eq (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 25,   -- 5
      .assign "root" (.var "hv"),   -- 6
      .choose "nt" (.lit 4),   -- 7
      .br (.ne (.var "nt") (.lit 0)) 15,   -- 8
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 9
      .br (.eq (.var "ok") (.lit 0)) 13,   -- 10
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 11
      .jmp 14,   -- 12
      .assign "nt" (.lit 0),   -- 13
      .jmp 15,   -- 14
      .br (.eq (.var "nt") (.sym "NULL" 0)) 18,   -- 15
      .jmp 23,   -- 16
      .jmp 18,   -- 17
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 18
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "root"),   -- 19
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 20
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "root"),   -- 21
      .store (Ref.at "umask" (.var "nt")) (.sym "022" 18),   -- 22
      .assign "tab" (.var "nt"),   -- 23
      .jmp 25,   -- 24
      .jmp 162,   -- 25
      .br (.eq (.var "op") (.lit 1)) 66,   -- 26
      .br (.ne (.var "tab") (.lit 0)) 65,   -- 27
      .assign "src" (.var "tab"),   -- 28
      .choose "nt" (.lit 4),   -- 29
      .br (.ne (.var "nt") (.lit 0)) 37,   -- 30
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 31
      .br (.eq (.var "ok") (.lit 0)) 35,   -- 32
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 33
      .jmp 36,   -- 34
      .assign "nt" (.lit 0),   -- 35
      .jmp 37,   -- 36
      .br (.eq (.var "nt") (.sym "NULL" 0)) 40,   -- 37
      .jmp 58,   -- 38
      .jmp 40,   -- 39
      .assign "l" (.var "src"),   -- 40
      .assign "me" .cpu,   -- 41
      .load "self" (Ref.at "current" (.var "me")),   -- 42
      .br .tt 49,   -- 43
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 44
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 48,   -- 45
      .jmp 49,   -- 46
      .jmp 48,   -- 47
      .jmp 43,   -- 48
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 49
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 50
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 51
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 52
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 53
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 54
      .load "e" (Ref.at "umask" (.var "src")),   -- 55
      .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 56
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 57
      .br (.ne (.var "nt") (.lit 0)) 64,   -- 58
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 59
      .br (.ne (.var "bx") (.lit 0)) 63,   -- 60
      .assign "pt" (.var "nt"),   -- 61
      .jmp 63,   -- 62
      .jmp 64,   -- 63
      .jmp 65,   -- 64
      .jmp 162,   -- 65
      .br (.eq (.var "op") (.lit 2)) 76,   -- 66
      .br (.ne (.var "tab") (.lit 0)) 75,   -- 67
      .assign "fc" (.var "tab"),   -- 68
      .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 69
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 70
      .br (.ne (.var "bx") (.lit 0)) 74,   -- 71
      .assign "pt" (.var "tab"),   -- 72
      .jmp 74,   -- 73
      .jmp 75,   -- 74
      .jmp 162,   -- 75
      .br (.eq (.var "op") (.lit 3)) 81,   -- 76
      .br (.eq (.var "tab") (.lit 0)) 80,   -- 77
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 78
      .jmp 80,   -- 79
      .jmp 162,   -- 80
      .br (.eq (.var "op") (.lit 4)) 87,   -- 81
      .br (.ne (.var "tab") (.lit 0)) 86,   -- 82
      .assign "pt" (.var "tab"),   -- 83
      .assign "tab" (.lit 0),   -- 84
      .jmp 86,   -- 85
      .jmp 162,   -- 86
      .br (.eq (.var "op") (.lit 5)) 97,   -- 87
      .br (.eq (.var "hv") (.lit 0)) 96,   -- 88
      .choose "mv" (.lit 3),   -- 89
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 90
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 91
      .br (.eq (.var "ok") (.lit 0)) 95,   -- 92
      .assign "hv" (.var "mv"),   -- 93
      .jmp 95,   -- 94
      .jmp 96,   -- 95
      .jmp 162,   -- 96
      .br (.eq (.var "op") (.lit 6)) 115,   -- 97
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 114,   -- 98
      .assign "fc" (.var "tab"),   -- 99
      .assign "l" (.var "fc"),   -- 100
      .assign "me" .cpu,   -- 101
      .load "self" (Ref.at "current" (.var "me")),   -- 102
      .br .tt 109,   -- 103
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 104
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 108,   -- 105
      .jmp 109,   -- 106
      .jmp 108,   -- 107
      .jmp 103,   -- 108
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 109
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 110
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 111
      .assign "hv" (.var "f"),   -- 112
      .jmp 114,   -- 113
      .jmp 162,   -- 114
      .br (.eq (.var "op") (.lit 7)) 133,   -- 115
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 132,   -- 116
      .assign "fc" (.var "tab"),   -- 117
      .assign "l" (.var "fc"),   -- 118
      .assign "me" .cpu,   -- 119
      .load "self" (Ref.at "current" (.var "me")),   -- 120
      .br .tt 127,   -- 121
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 122
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 126,   -- 123
      .jmp 127,   -- 124
      .jmp 126,   -- 125
      .jmp 121,   -- 126
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 127
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 128
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 129
      .assign "hv" (.var "f"),   -- 130
      .jmp 132,   -- 131
      .jmp 162,   -- 132
      .br (.lt (.var "op") (.lit 10)) 158,   -- 133
      .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 157,   -- 134
      .assign "fc" (.var "tab"),   -- 135
      .assign "nv" (.var "hv"),   -- 136
      .assign "l" (.var "fc"),   -- 137
      .assign "me" .cpu,   -- 138
      .load "self" (Ref.at "current" (.var "me")),   -- 139
      .br .tt 146,   -- 140
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 141
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 145,   -- 142
      .jmp 146,   -- 143
      .jmp 145,   -- 144
      .jmp 140,   -- 145
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.sub (.var "op") (.lit 8)))),   -- 146
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.sub (.var "op") (.lit 8)))) (.var "nv"),   -- 147
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 148
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 149
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 150
      .br (.ne (.var "sn") (.var "ov")) 155,   -- 151
      .assign "ov" (.var "sn"),   -- 152
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 153
      .jmp 151,   -- 154
      .assign "hv" (.lit 0),   -- 155
      .jmp 157,   -- 156
      .jmp 162,   -- 157
      .br (.ne (.var "hv") (.lit 0)) 162,   -- 158
      .assign "pv" (.var "hv"),   -- 159
      .assign "hv" (.lit 0),   -- 160
      .jmp 162,   -- 161
      .br (.ne (.var "pt") (.lit 0)) 192,   -- 162
      .assign "fc" (.var "pt"),   -- 163
      .load "ov" (Ref.at "refs" (.var "fc")),   -- 164
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 165
      .br (.ne (.var "sn") (.var "ov")) 170,   -- 166
      .assign "ov" (.var "sn"),   -- 167
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 168
      .jmp 166,   -- 169
      .br (.ne (.var "ov") (.lit 1)) 173,   -- 170
      .jmp 190,   -- 171
      .jmp 173,   -- 172
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 173
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 174
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 175
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 176
      .br (.ne (.var "sn") (.var "ov")) 181,   -- 177
      .assign "ov" (.var "sn"),   -- 178
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 179
      .jmp 177,   -- 180
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 181
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 182
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 183
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 184
      .br (.ne (.var "sn") (.var "ov")) 189,   -- 185
      .assign "ov" (.var "sn"),   -- 186
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 187
      .jmp 185,   -- 188
      .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 189
      .assign "pt" (.lit 0),   -- 190
      .jmp 192,   -- 191
      .br (.ne (.var "pv") (.lit 0)) 202,   -- 192
      .assign "f" (.var "pv"),   -- 193
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 194
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 195
      .br (.ne (.var "sn") (.var "ov")) 200,   -- 196
      .assign "ov" (.var "sn"),   -- 197
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 198
      .jmp 196,   -- 199
      .assign "pv" (.lit 0),   -- 200
      .jmp 202,   -- 201
      .choose "mask" (.lit 513),   -- 202
      .br (.and (.ne (.var "tab") (.lit 0)) (.lt (.var "mask") (.lit 512))) 207,   -- 203
      .assign "fc" (.var "tab"),   -- 204
      .xchg "e" (Ref.at "umask" (.var "fc")) (.var "mask"),   -- 205
      .jmp 207,   -- 206
      .jmp 2   -- 207
    ]

set_option maxRecDepth 16000 in
theorem progA_eq : progA = progAL := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread holds its context's lock (`l`): from a successful
exchange to the release, at each of the four sites (copy, the current
directory's read, the root's, the current directory's set). -/
def hCp (c : Cpu) : Prop := (c.pc = 45 ∧ c.l "old" = 0) ∨ c.pc = 46 ∨ (49 ≤ c.pc ∧ c.pc ≤ 57)
def hCw (c : Cpu) : Prop := (c.pc = 105 ∧ c.l "old" = 0) ∨ c.pc = 106 ∨ (109 ≤ c.pc ∧ c.pc ≤ 111)
def hRt (c : Cpu) : Prop := (c.pc = 123 ∧ c.l "old" = 0) ∨ c.pc = 124 ∨ (127 ≤ c.pc ∧ c.pc ≤ 129)
def hSc (c : Cpu) : Prop := (c.pc = 142 ∧ c.l "old" = 0) ∨ c.pc = 143 ∨ (146 ≤ c.pc ∧ c.pc ≤ 148)
def holdsL (c : Cpu) : Prop := hCp c ∨ hCw c ∨ hRt c ∨ hSc c

/-- The new context `nt` is this CPU's alone: from the allocator's
count store to the last store that fills it (new's umask, the copy's
release of its source). -/
def fillLive (c : Cpu) : Prop :=
  (c.pc = 12 ∨ c.pc = 14 ∨ c.pc = 15 ∨ (18 ≤ c.pc ∧ c.pc ≤ 22) ∨ c.pc = 34 ∨ (36 ≤ c.pc ∧ c.pc ≤ 57)) ∧
  c.l "nt" ≠ 0
/-- The allocator has claimed `nt`, its count not yet stored. -/
def allocWin (c : Cpu) : Prop := ((c.pc = 10 ∨ c.pc = 32) ∧ c.l "ok" = 0) ∨ c.pc = 11 ∨ c.pc = 33
/-- The last share of `fc` is gone and this CPU is closing it: from
the successful exchange that took the count to zero to the free. -/
def tearing (c : Cpu) : Prop :=
  ((c.pc = 166 ∨ c.pc = 169) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 170 ∧ c.l "ov" = 1) ∨
  (173 ≤ c.pc ∧ c.pc ≤ 189)

/-- The contexts whose vnode words this CPU may write, or whose words
its clauses read: the one whose lock it holds, the one it is filling,
the one it is allocating, the one it is closing. At most one CPU has a
stake in a context (`Inv.excl`). -/
def stake (c : Cpu) (t : Nat) : Prop :=
  (holdsL c ∧ c.l "l" = t) ∨ (fillLive c ∧ c.l "nt" = t) ∨ (allocWin c ∧ c.l "nt" = t) ∨
  (tearing c ∧ c.l "fc" = t)

/-- A vnode put at the compare-and-swap loop at `b` still holds its
reference: until the exchange succeeds. -/
def putHeld (c : Cpu) (b : Nat) : Prop :=
  c.pc = b ∨ c.pc = b + 1 ∨ c.pc = b + 3 ∨ c.pc = b + 4 ∨
  ((c.pc = b + 2 ∨ c.pc = b + 5) ∧ c.l "sn" ≠ c.l "ov")

/-- The round's drop of `pv` has happened. -/
def pvDropped (c : Cpu) : Prop := ((c.pc = 196 ∨ c.pc = 199) ∧ c.l "sn" = c.l "ov") ∨ c.pc = 200
/-- The round's drop of `pt` has happened. -/
def ptDropped (c : Cpu) : Prop := ((c.pc = 166 ∨ c.pc = 169) ∧ c.l "sn" = c.l "ov") ∨ (170 ≤ c.pc ∧ c.pc ≤ 190)

instance (c : Cpu) (b : Nat) : Decidable (putHeld c b) := by unfold putHeld; infer_instance
instance (c : Cpu) : Decidable (pvDropped c) := by unfold pvDropped; infer_instance
instance (c : Cpu) : Decidable (ptDropped c) := by unfold ptDropped; infer_instance

/-! ## What a CPU holds

The vnode references a CPU holds, as the list of what it names: the
one in its hand (but while it is passing to the context's word or to
the round's drop), a vnode made, one read from a context, one taken
for a new context's word and not yet stored, one a word no longer
names and not yet put, the round's vnode to drop. A value 0 names
nothing and counts toward no vnode. -/

def heldV (c : Cpu) : List Nat :=
  (if (148 ≤ c.pc ∧ c.pc ≤ 155) ∨ c.pc = 160 then [] else [c.l "hv"]) ++
  (if (c.pc = 92 ∧ c.l "ok" = 0) ∨ c.pc = 93 then [c.l "mv"] else []) ++
  (if (111 ≤ c.pc ∧ c.pc ≤ 112) ∨ (129 ≤ c.pc ∧ c.pc ≤ 130) then [c.l "f"] else []) ++
  (if c.pc = 19 ∨ c.pc = 21 then [c.l "root"] else []) ++
  (if c.pc = 51 ∨ c.pc = 54 then [c.l "f"] else []) ++
  (if c.pc = 148 ∨ putHeld c 149 then [c.l "f"] else []) ++
  (if putHeld c 175 ∨ putHeld c 183 then [c.l "f"] else []) ++
  (if pvDropped c then [] else [c.l "pv"])

/-- The shares of contexts a CPU holds: its own, the round's to drop, a
context it has just made or copied, a share it has just taken to offer. -/
def heldC (c : Cpu) : List Nat :=
  (if c.pc = 84 then [] else [c.l "tab"]) ++
  (if ptDropped c then [] else [c.l "pt"]) ++
  (if c.pc = 12 ∨ (14 ≤ c.pc ∧ c.pc ≤ 16) ∨ (18 ≤ c.pc ∧ c.pc ≤ 23) then [c.l "nt"] else []) ++
  (if c.pc = 34 ∨ (36 ≤ c.pc ∧ c.pc ≤ 59) ∨ ((c.pc = 60 ∨ c.pc = 61) ∧ c.l "bx" ≠ 0) then [c.l "nt"] else []) ++
  (if c.pc = 70 ∨ ((c.pc = 71 ∨ c.pc = 72) ∧ c.l "bx" ≠ 0) then [c.l "tab"] else [])

/-! ## The invariant -/

/-- Vnode words are counted below this bound: every context is below
NC + 1. -/
def SB : Nat := (NC + 1) * 2

/-- The per-CPU facts about its own locals, by pc. -/
structure LocOK (c : Cpu) : Prop where
  pcMax : c.pc ≤ 207
  dead : c.pc ≠ 17 ∧ c.pc ≠ 39 ∧ c.pc ≠ 47 ∧ c.pc ≠ 107 ∧ c.pc ≠ 125 ∧ c.pc ≠ 144 ∧ c.pc ≠ 172
  bTab : c.l "tab" ≤ NC
  bPt : c.l "pt" ≤ NC
  bNt : c.l "nt" ≤ NC
  bFc : c.l "fc" ≤ NC
  bSrc : c.l "src" ≤ NC
  /-- The lock sites: `me` before the load of `self`, `self` through the loop. -/
  me : (c.pc = 42 ∨ c.pc = 102 ∨ c.pc = 120 ∨ c.pc = 139) → c.l "me" = c.id
  self : ((43 ≤ c.pc ∧ c.pc ≤ 48) ∨ (103 ≤ c.pc ∧ c.pc ≤ 108) ∨ (121 ≤ c.pc ∧ c.pc ≤ 126) ∨
    (140 ≤ c.pc ∧ c.pc ≤ 145)) → c.l "self" = c.id + 1
  /-- The lock is the context's. -/
  lSrc : (41 ≤ c.pc ∧ c.pc ≤ 57) → c.l "l" = c.l "src"
  lCw : (101 ≤ c.pc ∧ c.pc ≤ 111) → c.l "l" = c.l "fc"
  lRt : (119 ≤ c.pc ∧ c.pc ≤ 129) → c.l "l" = c.l "fc"
  lSc : (138 ≤ c.pc ∧ c.pc ≤ 148) → c.l "l" = c.l "fc"
  /-- The context an operation is on is the CPU's own, and is one. -/
  srcTab : (29 ≤ c.pc ∧ c.pc ≤ 57) → c.l "src" = c.l "tab"
  fcSh : (c.pc = 69 ∨ c.pc = 205) → c.l "fc" = c.l "tab"
  fcCw : (100 ≤ c.pc ∧ c.pc ≤ 111) → c.l "fc" = c.l "tab"
  fcRt : (118 ≤ c.pc ∧ c.pc ≤ 129) → c.l "fc" = c.l "tab"
  fcSc : (136 ≤ c.pc ∧ c.pc ≤ 148) → c.l "fc" = c.l "tab"
  tabCp : (28 ≤ c.pc ∧ c.pc ≤ 64) → c.l "tab" ≠ 0
  tabSh : ((68 ≤ c.pc ∧ c.pc ≤ 74) ∨ (204 ≤ c.pc ∧ c.pc ≤ 205)) → c.l "tab" ≠ 0
  tabCw : (99 ≤ c.pc ∧ c.pc ≤ 111) → c.l "tab" ≠ 0
  tabRt : (117 ≤ c.pc ∧ c.pc ≤ 129) → c.l "tab" ≠ 0
  tabSc : (135 ≤ c.pc ∧ c.pc ≤ 148) → c.l "tab" ≠ 0
  tabZ : ((6 ≤ c.pc ∧ c.pc ≤ 23) ∨ c.pc = 78) → c.l "tab" = 0
  fcPt : (164 ≤ c.pc ∧ c.pc ≤ 189) → c.l "fc" = c.l "pt"
  ptNZ : (163 ≤ c.pc ∧ c.pc ≤ 190) → c.l "pt" ≠ 0
  /-- The round's drops are empty outside their windows. -/
  ptZ : (c.pc ≤ 61 ∨ (66 ≤ c.pc ∧ c.pc ≤ 72) ∨ (76 ≤ c.pc ∧ c.pc ≤ 83) ∨ (87 ≤ c.pc ∧ c.pc ≤ 161) ∨
    191 ≤ c.pc) → c.l "pt" = 0
  pvZ : (c.pc ≤ 159 ∨ 201 ≤ c.pc) → c.l "pv" = 0
  /-- A context being made or copied is one. -/
  ntNZ : ((9 ≤ c.pc ∧ c.pc ≤ 12) ∨ (18 ≤ c.pc ∧ c.pc ≤ 22) ∨ (31 ≤ c.pc ∧ c.pc ≤ 34) ∨
    (40 ≤ c.pc ∧ c.pc ≤ 57)) → c.l "nt" ≠ 0
  /-- The copy's early return is with no context. -/
  ntZ : c.pc = 38 → c.l "nt" = 0
  /-- The hand: empty where a vnode is about to be put in it, the
  vnode a new context is made from, the one a set takes over. -/
  hvZ : ((89 ≤ c.pc ∧ c.pc ≤ 93) ∨ (99 ≤ c.pc ∧ c.pc ≤ 112) ∨ (117 ≤ c.pc ∧ c.pc ≤ 130)) → c.l "hv" = 0
  rootHv : (7 ≤ c.pc ∧ c.pc ≤ 22) → c.l "root" = c.l "hv"
  hvNZ : ((6 ≤ c.pc ∧ c.pc ≤ 22) ∨ (135 ≤ c.pc ∧ c.pc ≤ 147)) → c.l "hv" ≠ 0
  /-- A vnode read from a context's word under its lock is one. -/
  fNZ : (c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 53 ∨ c.pc = 54 ∨ c.pc = 110 ∨ c.pc = 128) → c.l "f" ≠ 0
  selectBound : (134 ≤ c.pc ∧ c.pc ≤ 147) → c.l "op" < 10
  nvHv : (137 ≤ c.pc ∧ c.pc ≤ 147) → c.l "nv" = c.l "hv"
  /-- The round's vnode drop puts `pv`. -/
  fPv : (194 ≤ c.pc ∧ c.pc ≤ 199) → c.l "f" = c.l "pv"
  /-- A vnode made is one of the test's. -/
  mvB : (91 ≤ c.pc ∧ c.pc ≤ 93) → 1 ≤ c.l "mv" ∧ c.l "mv" ≤ NV
  mvC : c.pc = 90 → c.l "mv" < NV
  /-- An offer the box refused. -/
  bxNZ : (c.pc = 61 ∨ c.pc = 72) → c.l "bx" ≠ 0

/-- The per-CPU facts about shared words: the CPU's `current`, the
lock it holds, and what a CPU with a stake in a context knows of it. -/
structure GlobOK (g : Store) (c : Cpu) : Prop where
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  holds : holdsL c → g "owner" (c.l "l") = c.id + 1
  /-- The new context: one share, and its words empty until stored. -/
  flRefs : fillLive c → g "refs" (c.l "nt") = 1
  fr0 : (c.pc = 12 ∨ c.pc = 14 ∨ c.pc = 15 ∨ c.pc = 18 ∨ c.pc = 19 ∨ c.pc = 34 ∨ (36 ≤ c.pc ∧ c.pc ≤ 51)) →
    c.l "nt" ≠ 0 → g "slot" (c.l "nt" * 2) = 0
  fr1 : (c.pc = 12 ∨ c.pc = 14 ∨ c.pc = 15 ∨ (18 ≤ c.pc ∧ c.pc ≤ 21) ∨ c.pc = 34 ∨ (36 ≤ c.pc ∧ c.pc ≤ 54)) →
    c.l "nt" ≠ 0 → g "slot" (c.l "nt" * 2 + 1) = 0
  /-- The new context's words, once stored, name a vnode. -/
  fl0 : ((20 ≤ c.pc ∧ c.pc ≤ 22) ∨ (52 ≤ c.pc ∧ c.pc ≤ 57)) → g "slot" (c.l "nt" * 2) ≠ 0
  fl1 : (c.pc = 22 ∨ (55 ≤ c.pc ∧ c.pc ≤ 57)) → g "slot" (c.l "nt" * 2 + 1) ≠ 0
  /-- A context being made: allocated, no share, empty. -/
  alT : allocWin c → g "clive" (c.l "nt") = 1 ∧ g "refs" (c.l "nt") = 0 ∧
    ∀ j, j < 2 → g "slot" (c.l "nt" * 2 + j) = 0
  /-- What the lock holder read. -/
  cpS0 : c.pc = 50 → g "slot" (c.l "src" * 2) = c.l "f"
  cpS1 : c.pc = 53 → g "slot" (c.l "src" * 2 + 1) = c.l "f"
  cwF : c.pc = 110 → g "slot" (c.l "fc" * 2 + 1) = c.l "f"
  rtF : c.pc = 128 → g "slot" (c.l "fc" * 2) = c.l "f"
  scF : c.pc = 147 → g "slot" (c.l "fc" * 2 + (c.l "op" - 8)) = c.l "f"
  /-- The context being closed: no share, allocated, its words read
  and then emptied. -/
  tdTop : tearing c → g "refs" (c.l "fc") = 0 ∧ g "clive" (c.l "fc") = 1
  tdF0 : c.pc = 174 → g "slot" (c.l "fc" * 2) = c.l "f"
  tdZ0 : (175 ≤ c.pc ∧ c.pc ≤ 189) → g "slot" (c.l "fc" * 2) = 0
  tdF1 : c.pc = 182 → g "slot" (c.l "fc" * 2 + 1) = c.l "f"
  tdZ1 : (183 ≤ c.pc ∧ c.pc ≤ 189) → g "slot" (c.l "fc" * 2 + 1) = 0

/-- The shared words a CPU's `GlobOK` reads. -/
def readsAt (c : Cpu) (w : String) (i : Nat) : Prop :=
  (w = "current" ∧ 1 ≤ c.pc ∧ i = c.id) ∨
  (w = "owner" ∧ holdsL c ∧ i = c.l "l") ∨
  (w = "slot" ∧ ∃ t, stake c t ∧ t * 2 ≤ i ∧ i < t * 2 + 2) ∨
  (w = "refs" ∧ ((fillLive c ∧ i = c.l "nt") ∨ (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fc"))) ∨
  (w = "clive" ∧ ((allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fc")))

/-- A stake that lets a context's vnode words be NULL: its filling,
its allocation, its teardown (not its lock). -/
def fillStake (c : Cpu) (t : Nat) : Prop :=
  (fillLive c ∧ c.l "nt" = t) ∨ (allocWin c ∧ c.l "nt" = t) ∨ (tearing c ∧ c.l "fc" = t)

/-- Both of a context's vnode words name a vnode. -/
def full (g : Store) (t : Nat) : Prop := g "slot" (t * 2) ≠ 0 ∧ g "slot" (t * 2 + 1) ≠ 0

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  loc : ∀ c, LocOK (s.cpu c)
  glob : ∀ c, GlobOK s.g (s.cpu c)
  /-- At most one CPU has a stake in a context. -/
  excl : ∀ c c' t, c ≠ c' → stake (s.cpu c) t → stake (s.cpu c') t → False
  /-- The vnode count: a vnode's count is the context words naming it
  and the references the CPUs hold. -/
  vcount : ∀ x, 1 ≤ x → s.g "vcnt" x = countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldV c).count x)
  /-- A context's count is the shares: in the box and held. -/
  ccount : ∀ t, 1 ≤ t → s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) + cpuSum s.cpu (fun c => (heldC c).count t)
  boxB : s.g "box" 0 ≤ NC
  clive1 : ∀ t, s.g "clive" t ≤ 1
  /-- A context not allocated has no share and empty words. -/
  dead : ∀ t, 1 ≤ t → t ≤ NC → s.g "clive" t = 0 →
    s.g "refs" t = 0 ∧ ∀ j, j < 2 → s.g "slot" (t * 2 + j) = 0
  /-- An allocated context's root and current directory are never
  NULL, but while a CPU is filling or closing it. -/
  nz : ∀ t, 1 ≤ t → t ≤ NC → s.g "clive" t = 1 → (∃ c, fillStake (s.cpu c) t) ∨ full s.g t


/-! ## The initial state -/

theorem countBelow_zero (m x : Nat) (hx : 1 ≤ x) : countBelow (fun _ _ => 0) "slot" x m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [countBelow, ih]; have : (0 = x) = False := by simp; omega
                 simp [this]

theorem cpuSum_init_F (x : Nat) (hx : 1 ≤ x) : cpuSum (init n).cpu (fun c => (heldV c).count x) = 0 :=
  cpuSum_eq_zero fun c => by
    have h0 : (0 == x) = false := by simp; omega
    simp [heldV, init, pvDropped, putHeld, List.count_cons, h0]

theorem cpuSum_init_T (t : Nat) (ht : 1 ≤ t) : cpuSum (init n).cpu (fun c => (heldC c).count t) = 0 :=
  cpuSum_eq_zero fun c => by
    have h0 : (0 == t) = false := by simp; omega
    simp [heldC, init, ptDropped, List.count_cons, h0]

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  loc := fun c => by constructor <;> simp [init, NC, NV]
  glob := fun c => by
    constructor <;> simp [init, holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing]
  excl := fun c c' t _ h _ => by
    simp [stake, init, holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing] at h
  vcount := fun x hx => by
    simp only [init]; rw [countBelow_zero _ _ hx]
    have := cpuSum_init_F (n := n) x hx; simp only [init] at this; rw [this]
  ccount := fun t ht => by
    have h0 : (0 = t) = False := by simp; omega
    simp only [init, h0, ite_false, Nat.zero_add]
    have := cpuSum_init_T (n := n) t ht; simp only [init] at this; rw [this]
  boxB := by simp [init]
  clive1 := fun _ => by simp [init]
  dead := fun _ _ _ _ => by simp [init]
  nz := fun _ _ _ h => by simp [init] at h

/-! ## The frame: what another CPU's step leaves alone -/

theorem rd_slot {c : Cpu} {t j : Nat} (hs : stake c t) (hj : j < 2) : readsAt c "slot" (t * 2 + j) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, t, hs, by omega, by omega⟩))

theorem stake_hold {c : Cpu} (hh : holdsL c) : stake c (c.l "l") := Or.inl ⟨hh, rfl⟩
theorem stake_hold' {c : Cpu} {x : String} (hh : holdsL c) (e : c.l "l" = c.l x) : stake c (c.l x) :=
  e ▸ stake_hold hh
theorem stake_fill {c : Cpu} (hc : fillLive c) : stake c (c.l "nt") := Or.inr (Or.inl ⟨hc, rfl⟩)
theorem stake_alloc {c : Cpu} (hc : allocWin c) : stake c (c.l "nt") := Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩))
theorem stake_tear {c : Cpu} (hc : tearing c) : stake c (c.l "fc") := Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩))

/-- `GlobOK` reads only the words `readsAt` names. -/
theorem GlobOK.frame {g g' : Store} {c : Cpu} (hl : LocOK c) (h : GlobOK g c)
    (hg : ∀ w i, readsAt c w i → g' w i = g w i) : GlobOK g' c where
  cur := fun hp => by rw [hg "current" _ (Or.inl ⟨rfl, hp, rfl⟩)]; exact h.cur hp
  holds := fun hh => by rw [hg "owner" _ (Or.inr (Or.inl ⟨rfl, hh, rfl⟩))]; exact h.holds hh
  flRefs := fun hc => by
    rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨hc, rfl⟩⟩))))]; exact h.flRefs hc
  fr0 := fun hp hnz => by
    have hc : fillLive c := ⟨by omega, hnz⟩
    rw [hg "slot" (c.l "nt" * 2) (rd_slot (j := 0) (stake_fill hc) (by omega))]; exact h.fr0 hp hnz
  fr1 := fun hp hnz => by
    have hc : fillLive c := ⟨by omega, hnz⟩
    rw [hg "slot" _ (rd_slot (j := 1) (stake_fill hc) (by omega))]; exact h.fr1 hp hnz
  fl0 := fun hp => by
    have hc : fillLive c := ⟨by omega, hl.ntNZ (by omega)⟩
    rw [hg "slot" (c.l "nt" * 2) (rd_slot (j := 0) (stake_fill hc) (by omega))]; exact h.fl0 hp
  fl1 := fun hp => by
    have hc : fillLive c := ⟨by omega, hl.ntNZ (by omega)⟩
    rw [hg "slot" _ (rd_slot (j := 1) (stake_fill hc) (by omega))]; exact h.fl1 hp
  alT := fun ha => by
    obtain ⟨h1, h2, h3⟩ := h.alT ha
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [hg "clive" _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨ha, rfl⟩⟩))))]; exact h1
    · rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨ha, rfl⟩)⟩))))]; exact h2
    · rw [hg "slot" _ (rd_slot (stake_alloc ha) hj)]; exact h3 j hj
  cpS0 := fun hp => by
    have hh : holdsL c := Or.inl (Or.inr (Or.inr (by omega)))
    rw [hg "slot" (c.l "src" * 2) (rd_slot (j := 0) (stake_hold' hh (hl.lSrc (by omega))) (by omega))]
    exact h.cpS0 hp
  cpS1 := fun hp => by
    have hh : holdsL c := Or.inl (Or.inr (Or.inr (by omega)))
    rw [hg "slot" _ (rd_slot (j := 1) (stake_hold' hh (hl.lSrc (by omega))) (by omega))]
    exact h.cpS1 hp
  cwF := fun hp => by
    have hh : holdsL c := Or.inr (Or.inl (Or.inr (Or.inr (by omega))))
    rw [hg "slot" _ (rd_slot (j := 1) (stake_hold' hh (hl.lCw (by omega))) (by omega))]
    exact h.cwF hp
  rtF := fun hp => by
    have hh : holdsL c := Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by omega)))))
    rw [hg "slot" (c.l "fc" * 2) (rd_slot (j := 0) (stake_hold' hh (hl.lRt (by omega))) (by omega))]
    exact h.rtF hp
  scF := fun hp => by
    have hh : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
    rw [hg "slot" _ (rd_slot (j := c.l "op" - 8) (stake_hold' hh (hl.lSc (by omega))) (by have := hl.selectBound (by omega); omega))]
    exact h.scF hp
  tdTop := fun ht => by
    obtain ⟨h1, h2⟩ := h.tdTop ht
    refine ⟨?_, ?_⟩
    · rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨ht, rfl⟩)⟩))))]; exact h1
    · rw [hg "clive" _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨ht, rfl⟩⟩))))]; exact h2
  tdF0 := fun hp => by
    rw [hg "slot" (c.l "fc" * 2) (rd_slot (j := 0) (stake_tear (by unfold tearing; omega)) (by omega))]
    exact h.tdF0 hp
  tdZ0 := fun hp => by
    rw [hg "slot" (c.l "fc" * 2) (rd_slot (j := 0) (stake_tear (by unfold tearing; omega)) (by omega))]
    exact h.tdZ0 hp
  tdF1 := fun hp => by
    rw [hg "slot" _ (rd_slot (j := 1) (stake_tear (by unfold tearing; omega)) (by omega))]
    exact h.tdF1 hp
  tdZ1 := fun hp => by
    rw [hg "slot" _ (rd_slot (j := 1) (stake_tear (by unfold tearing; omega)) (by omega))]
    exact h.tdZ1 hp

/-! ## A step, assembled -/

theorem ids_upd' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem Inv.id_ne {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- A step of CPU `k` to the record `c'` and the store `g'` keeps the
invariant when `k`'s own clauses hold after it, no other CPU's reads
moved, `k` took no stake another CPU has, the counts balance and the
context facts hold of `g'`. -/
theorem Inv.step_gen {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK g' c')
    (hframe : ∀ c, c ≠ k → ∀ w i, readsAt (s.cpu c) w i → g' w i = s.g w i)
    (hexcl : ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False)
    (hfc : ∀ x, 1 ≤ x → g' "vcnt" x + (heldV (s.cpu k)).count x + countBelow s.g "slot" x SB =
                        s.g "vcnt" x + (heldV c').count x + countBelow g' "slot" x SB)
    (htc : ∀ t, 1 ≤ t → g' "refs" t + (heldC (s.cpu k)).count t + (if s.g "box" 0 = t then 1 else 0) =
                        s.g "refs" t + (heldC c').count t + (if g' "box" 0 = t then 1 else 0))
    (hbox : g' "box" 0 ≤ NC) (htl : ∀ t, g' "clive" t ≤ 1)
    (hdead : ∀ t, 1 ≤ t → t ≤ NC → g' "clive" t = 0 →
      g' "refs" t = 0 ∧ ∀ j, j < 2 → g' "slot" (t * 2 + j) = 0)
    (hnz : ∀ t, 1 ≤ t → t ≤ NC → g' "clive" t = 1 →
      (fillStake c' t ∨ ∃ c, c ≠ k ∧ fillStake (s.cpu c) t) ∨ full g' t) :
    Inv { s with g := g', cpu := upd s.cpu k c' } where
  ids := ids_upd' h k c' hid
  loc := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hloc
    · simpa [upd_ne _ _ _ _ hck] using h.loc c
  glob := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hglob
    · simp only [upd_ne _ _ _ _ hck]; exact (h.glob c).frame (h.loc c) (hframe c hck)
  excl := fun c c₂ t hcc h1 h2 => by
    by_cases hc : c = k
    · subst hc; simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hcc)] at h1 h2
      exact hexcl c₂ t (Ne.symm hcc) h1 h2
    · by_cases hc2 : c₂ = k
      · subst hc2; simp only [upd_same, upd_ne _ _ _ _ hcc] at h1 h2
        exact hexcl c t hcc h2 h1
      · simp only [upd_ne _ _ _ _ hc, upd_ne _ _ _ _ hc2] at h1 h2
        exact h.excl c c₂ t hcc h1 h2
  vcount := fun x hx => by
    have e1 := h.vcount x hx
    have e2 := hfc x hx
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldV c).count x)
    simp only at e3 ⊢
    omega
  ccount := fun t ht => by
    have e1 := h.ccount t ht
    have e2 := htc t ht
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldC c).count t)
    simp only at e3 ⊢
    omega
  boxB := hbox
  clive1 := htl
  dead := hdead
  nz := fun t h1 h2 h3 => by
    rcases hnz t h1 h2 h3 with (hk | ⟨c, hck, hc⟩) | hf
    · exact Or.inl ⟨k, by simpa [upd_same] using hk⟩
    · exact Or.inl ⟨c, by simpa [upd_ne _ _ _ _ hck] using hc⟩
    · exact Or.inr hf

/-- The words of an allocated context stay named across a step: no
context is newly allocated but into the stepping CPU's stake, no
full context loses a word but into it, and a context the CPU stops
filling is full. -/
theorem Inv.nz_step {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hcl : ∀ t, g' "clive" t = 1 → s.g "clive" t = 1 ∨ fillStake c' t)
    (hfull : ∀ t, full s.g t → full g' t ∨ fillStake c' t)
    (hkeep : ∀ t, g' "clive" t = 1 → fillStake (s.cpu k) t → fillStake c' t ∨ full g' t) :
    ∀ t, 1 ≤ t → t ≤ NC → g' "clive" t = 1 →
      (fillStake c' t ∨ ∃ c, c ≠ k ∧ fillStake (s.cpu c) t) ∨ full g' t := by
  intro t h1 h2 h3
  rcases hcl t h3 with hc | hf
  · rcases h.nz t h1 h2 hc with ⟨c, hcs⟩ | hfl
    · by_cases hck : c = k
      · subst hck
        rcases hkeep t h3 hcs with h4 | h4
        · exact Or.inl (Or.inl h4)
        · exact Or.inr h4
      · exact Or.inl (Or.inr ⟨c, hck, hcs⟩)
    · rcases hfull t hfl with h4 | h4
      · exact Or.inr h4
      · exact Or.inl (Or.inl h4)
  · exact Or.inl (Or.inl hf)

/-- The same for a step that writes neither a vnode word nor the
allocator's. -/
theorem Inv.nz_frame {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hsl : ∀ i, g' "slot" i = s.g "slot" i) (hcv : ∀ t, g' "clive" t = s.g "clive" t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full g' t) :
    ∀ t, 1 ≤ t → t ≤ NC → g' "clive" t = 1 →
      (fillStake c' t ∨ ∃ c, c ≠ k ∧ fillStake (s.cpu c) t) ∨ full g' t :=
  h.nz_step k c' g' (fun t e => Or.inl (hcv t ▸ e))
    (fun t f => Or.inl ⟨by rw [hsl]; exact f.1, by rw [hsl]; exact f.2⟩) (fun t _ hs => hkeep t hs)

/-- A store to a vnode word keeps a context full when it stores a
vnode or is to another context. -/
theorem full_set {g : Store} {t j v t' : Nat} (hj : j < 2) (hv : v ≠ 0 ∨ t' ≠ t) (f : full g t') :
    full (g.set "slot" (t * 2 + j) v) t' := by
  obtain ⟨f0, f1⟩ := f
  refine ⟨?_, ?_⟩
  · simp only [Store.set_def, true_and]
    split
    · rename_i e
      rcases hv with h | h
      · exact h
      · exact absurd (by omega) h
    · exact f0
  · simp only [Store.set_def, true_and]
    split
    · rename_i e
      rcases hv with h | h
      · exact h
      · exact absurd (by omega) h
    · exact f1

/-- A step that writes no shared word. -/
theorem Inv.step_local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK s.g c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full s.g t) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } :=
  h.step_gen k c' s.g hid hloc hglob (fun _ _ _ _ _ => rfl)
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2)
    (fun x hx => by rw [hF x hx]) (fun t ht => by rw [hT t ht])
    h.boxB h.clive1 h.dead (h.nz_frame k c' s.g (fun _ => rfl) (fun _ => rfl) hkeep)

/-! ## Shares and stakes -/

/-- A lock holder's lock is its own context's, which is one. -/
theorem share_hold {c : Cpu} (hl : LocOK c) (hh : holdsL c) :
    c.l "l" = c.l "tab" ∧ c.l "tab" ≠ 0 ∧ c.pc ≠ 84 := by
  unfold holdsL hCp hCw hRt hSc at hh
  rcases hh with h | h | h | h
  · exact ⟨(hl.lSrc (by omega)).trans (hl.srcTab (by omega)), hl.tabCp (by omega), by omega⟩
  · exact ⟨(hl.lCw (by omega)).trans (hl.fcCw (by omega)), hl.tabCw (by omega), by omega⟩
  · exact ⟨(hl.lRt (by omega)).trans (hl.fcRt (by omega)), hl.tabRt (by omega), by omega⟩
  · exact ⟨(hl.lSc (by omega)).trans (hl.fcSc (by omega)), hl.tabSc (by omega), by omega⟩

theorem count_pos_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : 1 ≤ L.count a :=
  List.count_pos_iff.2 h

/-- A CPU holds a share of its own context, except at the one pc where
the share is being moved to the round's drop. -/
theorem count_tab {c : Cpu} (h78 : c.pc ≠ 84) : 1 ≤ (heldC c).count (c.l "tab") :=
  count_pos_of_mem (by simp [heldC, h78])

/-- The new context is a share of its maker. -/
theorem count_fill {c : Cpu} (hc : fillLive c) : 1 ≤ (heldC c).count (c.l "nt") := by
  apply count_pos_of_mem
  by_cases h3 : c.pc = 12 ∨ (14 ≤ c.pc ∧ c.pc ≤ 16) ∨ (18 ≤ c.pc ∧ c.pc ≤ 23)
  · simp [heldC, h3]
  · have h4 : c.pc = 34 ∨ (36 ≤ c.pc ∧ c.pc ≤ 59) ∨ ((c.pc = 60 ∨ c.pc = 61) ∧ c.l "bx" ≠ 0) := by
      unfold fillLive at hc; omega
    simp [heldC, h4]

theorem Inv.refs_ge {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) (k : Fin n) :
    (heldC (s.cpu k)).count t ≤ s.g "refs" t := by
  have e := h.ccount t ht
  have := cpuSum_ge s.cpu (fun c => (heldC c).count t) k
  omega

theorem Inv.refs_ge2 {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) {j k : Fin n} (hjk : j ≠ k) :
    (heldC (s.cpu j)).count t + (heldC (s.cpu k)).count t ≤ s.g "refs" t := by
  have e := h.ccount t ht
  have := cpuSum_ge2 s.cpu (fun c => (heldC c).count t) hjk
  omega

theorem Inv.vnodes_ge {s : Sys n} (h : Inv s) {x : Nat} (hx : 1 ≤ x) (k : Fin n) :
    (heldV (s.cpu k)).count x ≤ s.g "vcnt" x := by
  have e := h.vcount x hx
  have := cpuSum_ge s.cpu (fun c => (heldV c).count x) k
  omega

/-- A lock holder has a share of the context it locks. -/
theorem Inv.hold_share {s : Sys n} (h : Inv s) (c : Fin n) (hh : holdsL (s.cpu c)) :
    1 ≤ (s.cpu c).l "l" ∧ 1 ≤ (heldC (s.cpu c)).count ((s.cpu c).l "l") := by
  obtain ⟨e, hnz, h78⟩ := share_hold (h.loc c) hh
  rw [e]; exact ⟨by omega, count_tab h78⟩

/-- A context that one CPU shares is in no other CPU's copy, allocation
or teardown. -/
theorem Inv.shared_excl {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {t : Nat} (ht : 1 ≤ t)
    (hk : 1 ≤ (heldC (s.cpu k)).count t) :
    ¬ (fillLive (s.cpu c) ∧ (s.cpu c).l "nt" = t) ∧ ¬ (allocWin (s.cpu c) ∧ (s.cpu c).l "nt" = t) ∧
      ¬ (tearing (s.cpu c) ∧ (s.cpu c).l "fc" = t) := by
  refine ⟨fun ⟨hc, e⟩ => ?_, fun ⟨hc, e⟩ => ?_, fun ⟨hc, e⟩ => ?_⟩
  · have h1 := (h.glob c).flRefs hc; rw [e] at h1
    have h2 := count_fill hc; rw [e] at h2
    have h3 := h.refs_ge2 ht hck; omega
  · have h1 := ((h.glob c).alT hc).2.1; rw [e] at h1
    have := h.refs_ge ht k; omega
  · have h1 := ((h.glob c).tdTop hc).1; rw [e] at h1
    have := h.refs_ge ht k; omega

/-- A context that one CPU shares has no stake of another CPU's but its lock. -/
theorem Inv.shared_stake {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {t : Nat} (ht : 1 ≤ t)
    (hk : 1 ≤ (heldC (s.cpu k)).count t) (hs : stake (s.cpu c) t) :
    holdsL (s.cpu c) ∧ (s.cpu c).l "l" = t := by
  obtain ⟨h1, h2, h3⟩ := h.shared_excl hck ht hk
  rcases hs with hs | hs | hs | hs
  · exact hs
  · exact absurd hs h1
  · exact absurd hs h2
  · exact absurd hs h3

/-- A context with a share is allocated. -/
theorem Inv.live_of_share {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) (htn : t ≤ NC) (k : Fin n)
    (hk : 1 ≤ (heldC (s.cpu k)).count t) : s.g "clive" t = 1 := by
  have := h.refs_ge ht k
  have h1 := h.clive1 t
  by_cases e : s.g "clive" t = 0
  · have := (h.dead t ht htn e).1; omega
  · omega

/-- A context whose lock is held has both its words set: its holder
shares it, so no other CPU is filling or closing it, and the holder's
own new context is another (a context has one count, the holder two
shares of this one). -/
theorem Inv.locked_full {s : Sys n} (h : Inv s) (k : Fin n) (hh : holdsL (s.cpu k)) :
    full s.g ((s.cpu k).l "l") := by
  obtain ⟨h1, hcnt⟩ := h.hold_share k hh
  have hl := h.loc k
  obtain ⟨e1, hnz, h84⟩ := share_hold hl hh
  have hb : (s.cpu k).l "l" ≤ NC := by rw [e1]; exact hl.bTab
  have hlive := h.live_of_share h1 hb k hcnt
  rcases h.nz _ h1 hb hlive with ⟨c, hfs⟩ | hf
  · exfalso
    by_cases hck : c = k
    · subst hck
      rcases hfs with ⟨hf, e⟩ | ⟨ha, e⟩ | ⟨ht, e⟩
      · have r1 := (h.glob c).flRefs hf
        have hge := h.refs_ge (t := (s.cpu c).l "nt") (by have := hf.2; omega) c
        have hp : 45 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 57 := by
          unfold holdsL hCp hCw hRt hSc at hh; unfold fillLive at hf; omega
        have e2 : (s.cpu c).l "tab" = (s.cpu c).l "nt" := by rw [← e1, e]
        have h84' : ¬ (s.cpu c).pc = 84 := by omega
        have h4 : (s.cpu c).pc = 34 ∨ (36 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 59) ∨
            (((s.cpu c).pc = 60 ∨ (s.cpu c).pc = 61) ∧ (s.cpu c).l "bx" ≠ 0) := by omega
        have h2 : 2 ≤ (heldC (s.cpu c)).count ((s.cpu c).l "nt") := by
          simp only [heldC, h84', h4, ite_true, ite_false, e2, List.count_append, List.count_cons_self,
            List.count_nil]
          omega
        omega
      · unfold holdsL hCp hCw hRt hSc at hh; unfold allocWin at ha; omega
      · unfold holdsL hCp hCw hRt hSc at hh; unfold tearing at ht; omega
    · obtain ⟨n1, n2, n3⟩ := h.shared_excl hck h1 hcnt
      rcases hfs with hfs | hfs | hfs
      · exact n1 hfs
      · exact n2 hfs
      · exact n3 hfs
  · exact hf

/-! ## Steps by the word they write -/

/-- A store no other CPU's clauses read leaves their clauses. -/
theorem frame_set {s : Sys n} {k : Fin n} {w : String} {i v : Nat} (hfr : ∀ c, c ≠ k → ¬ readsAt (s.cpu c) w i) :
    ∀ c, c ≠ k → ∀ w' i', readsAt (s.cpu c) w' i' → (s.g.set w i v) w' i' = s.g w' i' := by
  intro c hck w' i' hr
  simp only [Store.set_def]
  split
  · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact absurd hr (hfr c hck)
  · rfl

/-- A store to a word the counts and the context facts do not read
(the `current`, `state`, `owner` and flag words). -/
theorem Inv.step_irr {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (i v : Nat)
    (hw : w ≠ "vcnt" ∧ w ≠ "slot" ∧ w ≠ "refs" ∧ w ≠ "box" ∧ w ≠ "clive")
    (hfr : ∀ c, c ≠ k → ¬ readsAt (s.cpu c) w i)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set w i v) c')
    (hexcl : ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False)
    (hF : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set w i v) t) :
    Inv { s with g := s.g.set w i v, cpu := upd s.cpu k c' } := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have hset : ∀ w' i', w' ≠ w → (s.g.set w i v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set hfr) hexcl (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_frame k c' _ (fun i => hset "slot" i (Ne.symm w2)) (fun t => hset "clive" t (Ne.symm w5)) hkeep)
  · rw [hset _ _ (Ne.symm w1), countBelow_set_other _ _ _ w2, hF x hx]
  · rw [hset _ _ (Ne.symm w3), hset _ _ (Ne.symm w4), hT t ht]
  · rw [hset _ _ (Ne.symm w4)]; exact h.boxB
  · intro t; rw [hset _ _ (Ne.symm w5)]; exact h.clive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (Ne.symm w5)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (Ne.symm w3)]; exact e1, fun j hj => by rw [hset _ _ (Ne.symm w2)]; exact e2 j hj⟩

/-- A store to a vnode's count: the counts move as the CPU's references do. -/
theorem Inv.step_vcnt {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y v : Nat)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "vcnt" y v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (if x = y then v else s.g "vcnt" x) + (heldV (s.cpu k)).count x =
                        s.g "vcnt" x + (heldV c').count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "vcnt" y v) t) :
    Inv { s with g := s.g.set "vcnt" y v, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "vcnt" → (s.g.set "vcnt" y v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_frame k c' _ (fun i => hset "slot" i (by decide)) (fun t => hset "clive" t (by decide)) hkeep)
  · have e := hF x hx
    rw [countBelow_set_other s.g "slot" "vcnt" (by decide)]
    simp only [Store.set_def, true_and]
    omega
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.clive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

theorem rd_owner {c : Cpu} {i : Nat} (hr : readsAt c "owner" i) : holdsL c ∧ i = c.l "l" := by
  simp [readsAt] at hr; exact hr

theorem rd_refs {c : Cpu} {i : Nat} (hr : readsAt c "refs" i) :
    (fillLive c ∧ i = c.l "nt") ∨ (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fc") := by
  simp [readsAt] at hr; exact hr

theorem rd_clive {c : Cpu} {i : Nat} (hr : readsAt c "clive" i) :
    (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fc") := by
  simp [readsAt] at hr; exact hr

/-- A context a CPU has a stake in is one, and allocated. -/
theorem Inv.stake_live {s : Sys n} (h : Inv s) (k : Fin n) {t : Nat} (hs : stake (s.cpu k) t) :
    1 ≤ t ∧ t ≤ NC ∧ s.g "clive" t = 1 := by
  have hl := h.loc k
  rcases hs with ⟨hh, e⟩ | ⟨hc, e⟩ | ⟨ha, e⟩ | ⟨ht, e⟩
  · obtain ⟨e1, hnz, h78⟩ := share_hold hl hh
    have h1 : 1 ≤ t := by rw [← e, e1]; omega
    have h2 : t ≤ NC := by rw [← e, e1]; exact hl.bTab
    refine ⟨h1, h2, h.live_of_share h1 h2 k ?_⟩
    rw [← e, e1]; exact count_tab h78
  · have h1 : 1 ≤ t := by rw [← e]; have := hc.2; omega
    have h2 : t ≤ NC := by rw [← e]; exact hl.bNt
    refine ⟨h1, h2, h.live_of_share h1 h2 k ?_⟩
    rw [← e]; exact count_fill hc
  · have hnz := hl.ntNZ (by unfold allocWin at ha; omega)
    refine ⟨by rw [← e]; omega, by rw [← e]; exact hl.bNt, ?_⟩
    rw [← e]; exact ((h.glob k).alT ha).1
  · have hp : 164 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 189 := by unfold tearing at ht; omega
    have e1 := hl.fcPt hp
    have hnz := hl.ptNZ (by omega)
    refine ⟨by rw [← e, e1]; omega, by rw [← e]; exact hl.bFc, ?_⟩
    rw [← e]; exact ((h.glob k).tdTop ht).2
/-- A store to a slot of a context the CPU has the stake in, below the
bound: the count moves by the old and the new file, against the CPU's
references. -/
theorem Inv.step_slot {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t j i v : Nat)
    (hi : i = t * 2 + j) (hj : j < 2) (hst : stake (s.cpu k) t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "slot" i v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldV c').count x + (if v = x then 1 else 0) =
                        (heldV (s.cpu k)).count x + (if s.g "slot" i = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t)
    (hv : v ≠ 0 ∨ fillStake c' t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "slot" i v) t) :
    Inv { s with g := s.g.set "slot" i v, cpu := upd s.cpu k c' } := by
  subst hi
  obtain ⟨-, htn, hlive⟩ := h.stake_live k hst
  have hset : ∀ w' i', w' ≠ "slot" → (s.g.set "slot" (t * 2 + j) v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_step k c' _ (fun t' e => Or.inl (hset "clive" t' (by decide) ▸ e))
      (fun t' f => by
        by_cases e : t' = t
        · subst e
          rcases hv with hv | hv
          · exact Or.inl (full_set hj (Or.inl hv) f)
          · exact Or.inr hv
        · exact Or.inl (full_set hj (Or.inr e) f))
      (fun t' _ hs => hkeep t' hs))
  · rcases hr with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, t', ht', h1, h2⟩ | ⟨he, -⟩ | ⟨he, -⟩
    · simp at he
    · simp at he
    · have e : t' = t := by omega
      subst e
      exact h.excl k c t' (Ne.symm hck) hst ht'
    · simp at he
    · simp at he
  · have e := hF x hx
    have e2 := countBelow_set s.g "slot" x (t * 2 + j) v SB (by simp only [SB, NC] at htn ⊢; omega)
    rw [hset _ _ (by decide)]
    omega
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.clive1 t
  · intro t' h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t' h1 h2 h3
    refine ⟨by rw [hset _ _ (by decide)]; exact e1, fun j' hj' => ?_⟩
    have hne : t' ≠ t := fun e => by rw [e, hlive] at h3; omega
    simp only [Store.set_def, true_and]
    split
    · omega
    · exact e2 j' hj'

/-- No other CPU's clauses read a word: a store to it, or to an
irrelevant one, leaves theirs. -/
theorem Inv.excl_mono {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t) :
    ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False :=
  fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2

/-- A box exchange that succeeds: the share moves from the CPU to the box. -/
theorem Inv.step_box {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (X : Nat) (hX : X ≤ NC)
    (hb : s.g "box" 0 = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "box" 0 X) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t + (if X = t then 1 else 0) = (heldC (s.cpu k)).count t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "box" 0 X) t) :
    Inv { s with g := s.g.set "box" 0 X, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "box" → (s.g.set "box" 0 X) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_frame k c' _ (fun i => hset "slot" i (by decide)) (fun t => hset "clive" t (by decide)) hkeep)
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e := hT t ht
    rw [hset _ _ (by decide)]
    simp only [Store.set_def, and_self, ite_true, hb]
    have : (0 = t) = False := by simp; omega
    simp only [this, ite_false]; omega
  · simp only [Store.set_def, and_self, ite_true]; exact hX
  · intro t; rw [hset _ _ (by decide)]; exact h.clive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- The take: the box's share becomes the CPU's context. -/
theorem Inv.step_take {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "box" 0 0) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t + (if s.g "box" 0 = t then 1 else 0))
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "box" 0 0) t) :
    Inv { s with g := s.g.set "box" 0 0, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "box" → (s.g.set "box" 0 0) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_frame k c' _ (fun i => hset "slot" i (by decide)) (fun t => hset "clive" t (by decide)) hkeep)
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e := hT t ht
    rw [hset _ _ (by decide)]
    simp only [Store.set_def, and_self, ite_true]
    have : (0 = t) = False := by simp; omega
    simp only [this, ite_false]; omega
  · simp only [Store.set_def, and_self, ite_true]; omega
  · intro t; rw [hset _ _ (by decide)]; exact h.clive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- fscontext_get: one more share of a context the CPU shares. -/
theorem Inv.step_get {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (h1 : 1 ≤ t0) (hb : t0 ≤ NC) (hsh : 1 ≤ (heldC (s.cpu k)).count t0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "refs" t0 (s.g "refs" t0 + 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t + (if t = t0 then 1 else 0))
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "refs" t0 (s.g "refs" t0 + 1)) t) :
    Inv { s with g := s.g.set "refs" t0 (s.g "refs" t0 + 1), cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 (s.g "refs" t0 + 1)) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_frame k c' _ (fun i => hset "slot" i (by decide)) (fun t => hset "clive" t (by decide)) hkeep)
  · obtain ⟨n1, n2, n3⟩ := h.shared_excl hck h1 hsh
    rcases rd_refs hr with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩
    · exact n1 ⟨a, e.symm⟩
    · exact n2 ⟨a, e.symm⟩
    · exact n3 ⟨a, e.symm⟩
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e := hT t ht
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false]
    split
    · rename_i ht0; subst ht0; simp only [ite_true] at e; omega
    · rename_i ht0; simp only [ht0, ite_false] at e; omega
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.clive1 t
  · intro t h2 h3 h4
    rw [hset _ _ (by decide)] at h4
    have hne : t ≠ t0 := fun e => by rw [e, h.live_of_share h1 hb k hsh] at h4; omega
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    refine ⟨?_, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

/-- fscontext_put's exchange that succeeds: one share fewer; the last
makes the CPU the context's closer. -/
theorem Inv.step_cput {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 ov : Nat)
    (e : s.g "refs" t0 = ov) (h1 : 1 ≤ t0) (hb : t0 ≤ NC) (hsh : 1 ≤ (heldC (s.cpu k)).count t0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "refs" t0 (ov - 1)) c')
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t ∨ (ov = 1 ∧ t = t0))
    (hF : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t + (if t = t0 then 1 else 0) = (heldC (s.cpu k)).count t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "refs" t0 (ov - 1)) t) :
    Inv { s with g := s.g.set "refs" t0 (ov - 1), cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 (ov - 1)) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hge := h.refs_ge h1 k
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_frame k c' _ (fun i => hset "slot" i (by decide)) (fun t => hset "clive" t (by decide)) hkeep)
  · obtain ⟨n1, n2, n3⟩ := h.shared_excl hck h1 hsh
    rcases rd_refs hr with ⟨a, e'⟩ | ⟨a, e'⟩ | ⟨a, e'⟩
    · exact n1 ⟨a, e'.symm⟩
    · exact n2 ⟨a, e'.symm⟩
    · exact n3 ⟨a, e'.symm⟩
  · rcases hnew t h2 with h4 | ⟨h4, rfl⟩
    · exact h.excl k c t (Ne.symm hck) h4 h3
    · obtain ⟨hh, e2⟩ := h.shared_stake hck h1 hsh h3
      obtain ⟨-, hc⟩ := h.hold_share c hh
      rw [e2] at hc
      have := h.refs_ge2 h1 hck; omega
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e2 := hT t ht
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false]
    split
    · rename_i ht0; subst ht0; simp only [ite_true] at e2; omega
    · rename_i ht0; simp only [ht0, ite_false] at e2; omega
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.clive1 t
  · intro t h2 h3 h4
    rw [hset _ _ (by decide)] at h4
    have hne : t ≠ t0 := fun e' => by rw [e', h.live_of_share h1 hb k hsh] at h4; omega
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    refine ⟨?_, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

/-- The allocator's claim of a context not allocated. -/
theorem Inv.step_clive {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (e : s.g "clive" t0 = 0) (h1 : 1 ≤ t0) (hb : t0 ≤ NC)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "clive" t0 1) c')
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t ∨ t = t0)
    (hF : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t)
    (hal : fillStake c' t0)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "clive" t0 1) t) :
    Inv { s with g := s.g.set "clive" t0 1, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "clive" → (s.g.set "clive" t0 1) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  obtain ⟨d1, d2⟩ := h.dead t0 h1 hb e
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_step k c' _
      (fun t e' => by
        by_cases hne : t = t0
        · subst hne; exact Or.inr hal
        · left; simpa [Store.set_def, hne] using e')
      (fun t f => Or.inl ⟨by rw [hset "slot" _ (by decide)]; exact f.1,
        by rw [hset "slot" _ (by decide)]; exact f.2⟩)
      (fun t _ hs => hkeep t hs))
  · rcases rd_clive hr with ⟨a, e'⟩ | ⟨a, e'⟩
    · have := ((h.glob c).alT a).1; rw [← e', e] at this; omega
    · have := ((h.glob c).tdTop a).2; rw [← e', e] at this; omega
  · rcases hnew t h2 with h4 | rfl
    · exact h.excl k c t (Ne.symm hck) h4 h3
    · rcases h3 with ⟨hh, e2⟩ | ⟨a, e2⟩ | ⟨a, e2⟩ | ⟨a, e2⟩
      · obtain ⟨-, hc⟩ := h.hold_share c hh
        rw [e2] at hc
        have := h.refs_ge h1 c; omega
      · have := (h.glob c).flRefs a; rw [e2, d1] at this; omega
      · have := ((h.glob c).alT a).1; rw [e2, e] at this; omega
      · have := ((h.glob c).tdTop a).2; rw [e2, e] at this; omega
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; simp only [Store.set_def, true_and]; split <;> (try exact h.clive1 t); omega
  · intro t h2 h3 h4
    have hne : t ≠ t0 := fun e' => by subst e'; simp [Store.set_def] at h4
    simp only [Store.set_def, true_and, hne, ite_false] at h4
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- The allocator's count store: the claimed context gets its share. -/
theorem Inv.step_refs1 {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (ha : allocWin (s.cpu k)) (et : (s.cpu k).l "nt" = t0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "refs" t0 1) c')
    (hnew : ∀ t, stake c' t → t = t0)
    (hF : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t + (if t = t0 then 1 else 0))
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "refs" t0 1) t) :
    Inv { s with g := s.g.set "refs" t0 1, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 1) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hst : stake (s.cpu k) t0 := et ▸ stake_alloc ha
  obtain ⟨a1, a2, -⟩ := (h.glob k).alT ha
  rw [et] at a1 a2
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_frame k c' _ (fun i => hset "slot" i (by decide)) (fun t => hset "clive" t (by decide)) hkeep)
  · rcases rd_refs hr with ⟨a, e'⟩ | ⟨a, e'⟩ | ⟨a, e'⟩
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_fill a)
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_alloc a)
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_tear a)
  · rw [hnew t h2] at h3; exact h.excl k c t0 (Ne.symm hck) hst h3
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e2 := hT t ht
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false]
    split
    · rename_i ht0; subst ht0; simp only [ite_true] at e2; omega
    · rename_i ht0; simp only [ht0, ite_false] at e2; omega
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.clive1 t
  · intro t h2 h3 h4
    rw [hset _ _ (by decide)] at h4
    have hne : t ≠ t0 := fun e' => by rw [e', a1] at h4; omega
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    refine ⟨?_, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

/-- The free of a context its closer has emptied. -/
theorem Inv.step_free {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (ht : tearing (s.cpu k)) (et : (s.cpu k).l "fc" = t0)
    (hz : ∀ j, j < 2 → s.g "slot" (t0 * 2 + j) = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "clive" t0 0) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t)
    (hgone : ∀ t, fillStake (s.cpu k) t → t = t0) :
    Inv { s with g := s.g.set "clive" t0 0, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "clive" → (s.g.set "clive" t0 0) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hst : stake (s.cpu k) t0 := et ▸ stake_tear ht
  have r0 := ((h.glob k).tdTop ht).1
  rw [et] at r0
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (h.nz_step k c' _
      (fun t e' => by
        have hne : t ≠ t0 := fun e2 => by subst e2; simp [Store.set_def] at e'
        left; simpa [Store.set_def, hne] using e')
      (fun t f => Or.inl ⟨by rw [hset "slot" _ (by decide)]; exact f.1,
        by rw [hset "slot" _ (by decide)]; exact f.2⟩)
      (fun t e' hs => by
        have e2 := hgone t hs
        subst e2; simp [Store.set_def] at e'))
  · rcases rd_clive hr with ⟨a, e'⟩ | ⟨a, e'⟩
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_alloc a)
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_tear a)
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; simp only [Store.set_def, true_and]; split <;> (try exact h.clive1 t); omega
  · intro t h2 h3 h4
    by_cases hne : t = t0
    · subst hne
      exact ⟨by rw [hset _ _ (by decide)]; exact r0, fun j hj => by rw [hset _ _ (by decide)]; exact hz j hj⟩
    · simp only [Store.set_def, true_and, hne, ite_false] at h4
      obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
      exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- A vnode made: the allocator's claim of a vnode with no references. -/
theorem Inv.fresh_vnode {s : Sys n} (h : Inv s) {x : Nat} (hx : 1 ≤ x) (e : s.g "vcnt" x = 0) (k : Fin n) :
    (heldV (s.cpu k)).count x = 0 := by
  have := h.vnodes_ge hx k; omega

/-- The acquire's exchange that succeeds: the new stake is the lock of
a context the CPU shares, which no other CPU has a stake in but by its
lock, which is free. -/
theorem Inv.acq_excl {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (e : s.g "owner" ((s.cpu k).l "l") = 0)
    (hsh : 1 ≤ (s.cpu k).l "l" ∧ 1 ≤ (heldC (s.cpu k)).count ((s.cpu k).l "l"))
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t ∨ t = (s.cpu k).l "l") :
    ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False := by
  intro c t hck h1 h2
  rcases hnew t h1 with h3 | e3
  · exact h.excl k c t (Ne.symm hck) h3 h2
  · subst e3
    obtain ⟨hh, e4⟩ := h.shared_stake hck hsh.1 hsh.2 h2
    have := (h.glob c).holds hh; rw [e4, e] at this; omega

/-- vnode_get: one more reference, which the CPU now holds. -/
theorem Inv.step_vget {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "vcnt" y (s.g "vcnt" y + 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hD : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x + (if y = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "vcnt" y (s.g "vcnt" y + 1)) t) :
    Inv { s with g := s.g.set "vcnt" y (s.g "vcnt" y + 1), cpu := upd s.cpu k c' } :=
  h.step_vcnt k c' y _ hid hloc hglob hstake (fun x hx => by
    rw [hD x hx]
    by_cases e : x = y
    · subst e; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [e, e', ite_false]; omega) hT hkeep

/-- vnode_put's exchange that succeeds: one fewer, a reference the CPU held. -/
theorem Inv.step_vput {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y ov : Nat)
    (e : s.g "vcnt" y = ov)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "vcnt" y (ov - 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hD : ∀ x, 1 ≤ x → (heldV c').count x + (if y = x then 1 else 0) = (heldV (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "vcnt" y (ov - 1)) t) :
    Inv { s with g := s.g.set "vcnt" y (ov - 1), cpu := upd s.cpu k c' } :=
  h.step_vcnt k c' y _ hid hloc hglob hstake (fun x hx => by
    have d := hD x hx
    by_cases ex : x = y
    · subst ex
      have := h.vnodes_ge hx k
      simp only [ite_true] at d ⊢; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false] at d ⊢; omega) hT hkeep

/-- The test's file made: a vnode with no references gets one, the CPU's. -/
theorem Inv.step_valloc {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (e : s.g "vcnt" y = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "vcnt" y 1) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hD : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x + (if y = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldC c').count t = (heldC (s.cpu k)).count t)
    (hkeep : ∀ t, fillStake (s.cpu k) t → fillStake c' t ∨ full (s.g.set "vcnt" y 1) t) :
    Inv { s with g := s.g.set "vcnt" y 1, cpu := upd s.cpu k c' } :=
  h.step_vcnt k c' y _ hid hloc hglob hstake (fun x hx => by
    rw [hD x hx]
    by_cases ex : x = y
    · subst ex; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false]; omega) hT hkeep

end Files.Fsc
