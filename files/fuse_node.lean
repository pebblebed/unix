-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/fuse_node.lean

The node table of a FUSE mount (PLAN.md, u1e; doc/fuse-survey.md,
section 2, "Node IDs, generations, nlookup and FORGET"): the
program. Two functions, emitted as files/fuse_node.c, by which a
LOOKUP's answer becomes a vnode and a vnode nothing holds is given
back to the daemon.

## The design

* A table is FUSE_NODES_MAX slots, each three words: `nid` the
  daemon's node id (0 while the slot is free), `nvn` the vnode, `cnt`
  the number of LOOKUP answers that named the node since it came
  into the table: the nlookup a FORGET owes the daemon. Every word
  is read and written under the table's lock (class fuse,
  concurrency/LOCKORDER), one lock a mount.
* The table holds a reference to every vnode in it, counted in the
  vnode's count like any other (files/vnode.lean). So a vnode in the
  table is not freed, whoever else puts theirs.
* `fnode_get(t, nodeid, nv)` is a LOOKUP answer's: under the lock it
  looks for `nodeid`. Found: its count goes up by one and the caller
  gets the vnode with a reference taken under the lock. Not found
  and a slot free: `nv`, a vnode the caller made for the purpose and
  alone holds, goes in with count 1 and a second reference, the
  table's. Not found and no slot free: NULL, nothing changed.
* `fnode_evict(t, o)` makes room: under the lock it looks for a vnode
  whose count is one, which is the table's own, so nothing else holds
  it; and since a reference is taken only from one held or under
  this lock, nothing can come to hold it. The slot is cleared and the
  table's reference becomes the caller's, with the node id and the
  count for the FORGET in `*o`. The caller sends the FORGET and puts
  the vnode, which is then released: no vnode is forgotten while
  anything holds it.

## The words

`nid`, `nvn`, `cnt` by slot; `vcnt` a vnode's count and `ext` the
references to it kept elsewhere than a CPU's hand or the table (open
files, contexts, mounts, a child's to its parent), as files/
mtabd.lean has them; `owed` by node id, a ghost: the LOOKUP answers
`fnode_get` has taken for the node since it came into the table,
set to 1 with the slot, one more at every later answer, 0 when the
slot is cleared. `o_nodeid` and `o_count` at `o` are the caller's
result.

## The test

Every CPU, forever, with a vnode in its hand (`hv`) or none and a
vnode it has made and nobody else knows (`nv`) or none: makes one;
hands a reference to the rest of the kernel or takes one back;
drops one of the two; asks `fnode_get` for any node id with `nv`,
keeping what it answers in `hv`; asks `fnode_evict` and takes what
it answers into `hv`. `vnode_get` and `vnode_put` are files/
vnode.c's, with their bodies here; a count that reaches zero is the
vnode's release (the test may then make it again: an address
reused).

The lock is taken through its specification
(concurrency/adaptive_spec.lean). No plain store: every write is an
exchange, a compare-and-swap or an increment, so the theorems hold
of x86-TSO runs as stated (files/fuse_node_inv.lean,
`prog_storeFree`).
-/

set_option warningAsError true

namespace Files.FuseNode
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- Vnodes are 1..NV and node ids 1..NN in the test. -/
def NV : Nat := 3
def NN : Nat := 3
/-- FUSE_NODES_MAX: the slots of a table. -/
def NT : Nat := 1024

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0
def nt : Expr := .sym "FUSE_NODES_MAX" NT

def vcntOf (x : Expr) : Ref := Ref.at "vcnt" x
def extOf (x : Expr) : Ref := Ref.at "ext" x
def nidOf (i : Expr) : Ref := Ref.at "nid" i
def nvnOf (i : Expr) : Ref := Ref.at "nvn" i
def cntOf (i : Expr) : Ref := Ref.at "cnt" i
def owedOf (k : Expr) : Ref := Ref.at "owed" k

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def lockT (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (.lit 0))) (.call "adaptive_acquire(&t->lock)" acq)
def unlockT (rel : Stmt) : Stmt := .call "adaptive_release(&t->lock)" rel

/-- `vnode_get(x)`, `vnode_put(x)`: files/vnode.c's, their bodies as
files/vnode.lean has them. -/
def vnodeGet (x : String) : Stmt := .call s!"vnode_get({x})" (.fetchAdd "_" (vcntOf (v x)) (.lit 1))
def vnodePut (x : String) : Stmt := .call s!"vnode_put({x})" (seqs [
  .load "ov" (vcntOf (v x)),
  .cas "sn" (vcntOf (v x)) (v "ov") (.sub (v "ov") (.lit 1)),
  .«while» (.ne (v "sn") (v "ov"))
    (.seq (.assign "ov" (v "sn")) (.cas "sn" (vcntOf (v x)) (v "ov") (.sub (v "ov") (.lit 1)))),
  .ite (.eq (v "ov") (.lit 1)) (.prim s!"vnode_release({x})") .skip])

/-- `r = fnode_get(t, nodeid, nv)`: the vnode of the daemon's node
`nodeid`, which is not 0, with a reference for the caller: the
table's, its count one more; or `nv`, which the caller alone holds,
put in; or NULL, the table full. -/
def getS (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .assign "i" (.lit 0),
  .assign "hit" nt,
  .assign "fr" nt,
  .«while» (.lt (v "i") nt) (seqs [
    .load "k" (nidOf (v "i")),
    .ite (.eq (v "k") (v "nodeid")) (.assign "hit" (v "i")) .skip,
    .load "q" (nvnOf (v "i")),
    .ite (.eq (v "q") NONE) (.assign "fr" (v "i")) .skip,
    .assign "i" (.add (v "i") (.lit 1))]),
  .ite (.ne (v "hit") nt)
    (seqs [
      .load "r" (nvnOf (v "hit")),
      vnodeGet "r",
      .fetchAdd "_" (cntOf (v "hit")) (.lit 1),
      .ghost (.fetchAdd "_" (owedOf (v "nodeid")) (.lit 1))])
    (.ite (.ne (v "fr") nt)
      (seqs [
        vnodeGet "nv",
        .xchg "_" (nvnOf (v "fr")) (v "nv"),
        .xchg "_" (cntOf (v "fr")) (.lit 1),
        .ghost (.xchg "_" (owedOf (v "nodeid")) (.lit 1)),
        .xchg "_" (nidOf (v "fr")) (v "nodeid"),
        .assign "r" (v "nv")])
      (.assign "r" NONE)),
  unlockT rel]

/-- `r = fnode_evict(t, o)`: a vnode only the table holds, out of
the table, the table's reference the caller's and `o->nodeid`,
`o->count` what a FORGET owes; or NULL. -/
def evictS (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .assign "i" (.lit 0),
  .assign "r" NONE,
  .assign "en" (.lit 0),
  .assign "ec" (.lit 0),
  .«while» (.lt (v "i") nt) (seqs [
    .ite (.eq (v "r") NONE)
      (seqs [
        .load "x" (nvnOf (v "i")),
        .ite (.ne (v "x") NONE)
          (seqs [
            .load "rc" (vcntOf (v "x")),
            .ite (.eq (v "rc") (.lit 1))
              (seqs [
                .xchg "en" (nidOf (v "i")) (.lit 0),
                .xchg "ec" (cntOf (v "i")) (.lit 0),
                .ghost (.xchg "_" (owedOf (v "en")) (.lit 0)),
                .xchg "_" (nvnOf (v "i")) NONE,
                .assign "r" (v "x")])
              .skip])
          .skip])
      .skip,
    .assign "i" (.add (v "i") (.lit 1))]),
  unlockT rel,
  .xchg "_" (Ref.at "o_nodeid" (v "o")) (v "en"),
  .xchg "_" (Ref.at "o_count" (v "o")) (v "ec")]

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

def ops (acq rel : Stmt) : List Stmt := [
  -- 0: a new vnode, nobody else's
  .ite (.eq (v "nv") (.lit 0))
    (seqs [.choose "x" (.lit (NV + 1)),
           .ite (.ne (v "x") (.lit 0))
             (seqs [.cas "ok" (vcntOf (v "x")) (.lit 0) (.lit 1),
                    .ite (.eq (v "ok") (.lit 0)) (.assign "nv" (v "x")) .skip])
             .skip])
    .skip,
  -- 1: another reference to the hand's vnode, kept elsewhere
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.assign "x" (v "hv"), vnodeGet "x", .fetchAdd "_" (extOf (v "x")) (.lit 1)])
    .skip,
  -- 2: a reference kept elsewhere, into the hand
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.choose "x" (.lit (NV + 1)),
           .load "e" (extOf (v "x")),
           .ite (.and (.ne (v "x") (.lit 0)) (.ne (v "e") (.lit 0)))
             (seqs [.cas "ok" (extOf (v "x")) (v "e") (.sub (v "e") (.lit 1)),
                    .ite (.eq (v "ok") (v "e")) (.assign "hv" (v "x")) .skip])
             .skip])
    .skip,
  -- 3: drop the made vnode, or the hand
  seqs [.assign "x" (.lit 0),
        .ite (.ne (v "nv") (.lit 0))
          (seqs [.assign "x" (v "nv"), .assign "nv" (.lit 0)])
          (.ite (.ne (v "hv") (.lit 0)) (seqs [.assign "x" (v "hv"), .assign "hv" (.lit 0)]) .skip),
        .ite (.ne (v "x") (.lit 0)) (vnodePut "x") .skip],
  -- 4: a LOOKUP's answer, as files/fuse_vnops.c's node_for does
  .ite (.and (.ne (v "nv") (.lit 0)) (.eq (v "hv") (.lit 0)))
    (seqs [.choose "nodeid" (.lit NN),
           .assign "nodeid" (.add (v "nodeid") (.lit 1)),
           .call "r = fnode_get(t, nodeid, nv)" (getS acq rel),
           .ite (.eq (v "r") (v "nv"))
             (seqs [.assign "nv" (.lit 0), .assign "hv" (v "r")])
             (.assign "hv" (v "r"))])
    .skip,
  -- 5: room made
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.call "r = fnode_evict(t, o)" (evictS acq rel), .assign "hv" (v "r")])
    .skip]

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs [.choose "op" (.lit 6), opChain 0 (ops acq rel)]))

/-- The program the invariant is proved of: the lock's
specification for its bodies. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The program, an instruction a line: the pcs the invariant names
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 142,   -- 2
      .choose "op" (.lit 6),   -- 3
      .br (.eq (.var "op") (.lit 0)) 15,   -- 4
      .br (.eq (.var "nv") (.lit 0)) 14,   -- 5
      .choose "x" (.lit 4),   -- 6
      .br (.ne (.var "x") (.lit 0)) 13,   -- 7
      .cas "ok" (Ref.at "vcnt" (.var "x")) (.lit 0) (.lit 1),   -- 8
      .br (.eq (.var "ok") (.lit 0)) 12,   -- 9
      .assign "nv" (.var "x"),   -- 10
      .jmp 12,   -- 11
      .jmp 13,   -- 12
      .jmp 14,   -- 13
      .jmp 141,   -- 14
      .br (.eq (.var "op") (.lit 1)) 22,   -- 15
      .br (.ne (.var "hv") (.lit 0)) 21,   -- 16
      .assign "x" (.var "hv"),   -- 17
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 18
      .fetchAdd "_" (Ref.at "ext" (.var "x")) (.lit 1),   -- 19
      .jmp 21,   -- 20
      .jmp 141,   -- 21
      .br (.eq (.var "op") (.lit 2)) 34,   -- 22
      .br (.eq (.var "hv") (.lit 0)) 33,   -- 23
      .choose "x" (.lit 4),   -- 24
      .load "e" (Ref.at "ext" (.var "x")),   -- 25
      .br (.and (.ne (.var "x") (.lit 0)) (.ne (.var "e") (.lit 0))) 32,   -- 26
      .cas "ok" (Ref.at "ext" (.var "x")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 27
      .br (.eq (.var "ok") (.var "e")) 31,   -- 28
      .assign "hv" (.var "x"),   -- 29
      .jmp 31,   -- 30
      .jmp 32,   -- 31
      .jmp 33,   -- 32
      .jmp 141,   -- 33
      .br (.eq (.var "op") (.lit 3)) 56,   -- 34
      .assign "x" (.lit 0),   -- 35
      .br (.ne (.var "nv") (.lit 0)) 40,   -- 36
      .assign "x" (.var "nv"),   -- 37
      .assign "nv" (.lit 0),   -- 38
      .jmp 44,   -- 39
      .br (.ne (.var "hv") (.lit 0)) 44,   -- 40
      .assign "x" (.var "hv"),   -- 41
      .assign "hv" (.lit 0),   -- 42
      .jmp 44,   -- 43
      .br (.ne (.var "x") (.lit 0)) 55,   -- 44
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 45
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 46
      .br (.ne (.var "sn") (.var "ov")) 51,   -- 47
      .assign "ov" (.var "sn"),   -- 48
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 49
      .jmp 47,   -- 50
      .br (.eq (.var "ov") (.lit 1)) 54,   -- 51
      .prim "vnode_release(x)",   -- 52
      .jmp 54,   -- 53
      .jmp 55,   -- 54
      .jmp 141,   -- 55
      .br (.eq (.var "op") (.lit 4)) 106,   -- 56
      .br (.and (.ne (.var "nv") (.lit 0)) (.eq (.var "hv") (.lit 0))) 105,   -- 57
      .choose "nodeid" (.lit 3),   -- 58
      .assign "nodeid" (.add (.var "nodeid") (.lit 1)),   -- 59
      .assign "l" (.lit 0),   -- 60
      .assign "me" .cpu,   -- 61
      .load "self" (Ref.at "current" (.var "me")),   -- 62
      .br .tt 69,   -- 63
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 64
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 68,   -- 65
      .jmp 69,   -- 66
      .jmp 68,   -- 67
      .jmp 63,   -- 68
      .assign "i" (.lit 0),   -- 69
      .assign "hit" (.sym "FUSE_NODES_MAX" NT),   -- 70
      .assign "fr" (.sym "FUSE_NODES_MAX" NT),   -- 71
      .br (.lt (.var "i") (.sym "FUSE_NODES_MAX" NT)) 83,   -- 72
      .load "k" (Ref.at "nid" (.var "i")),   -- 73
      .br (.eq (.var "k") (.var "nodeid")) 77,   -- 74
      .assign "hit" (.var "i"),   -- 75
      .jmp 77,   -- 76
      .load "q" (Ref.at "nvn" (.var "i")),   -- 77
      .br (.eq (.var "q") (.sym "NULL" 0)) 81,   -- 78
      .assign "fr" (.var "i"),   -- 79
      .jmp 81,   -- 80
      .assign "i" (.add (.var "i") (.lit 1)),   -- 81
      .jmp 72,   -- 82
      .br (.ne (.var "hit") (.sym "FUSE_NODES_MAX" NT)) 89,   -- 83
      .load "r" (Ref.at "nvn" (.var "hit")),   -- 84
      .fetchAdd "_" (Ref.at "vcnt" (.var "r")) (.lit 1),   -- 85
      .fetchAdd "_" (Ref.at "cnt" (.var "hit")) (.lit 1),   -- 86
      .fetchAdd "_" (Ref.at "owed" (.var "nodeid")) (.lit 1),   -- 87
      .jmp 98,   -- 88
      .br (.ne (.var "fr") (.sym "FUSE_NODES_MAX" NT)) 97,   -- 89
      .fetchAdd "_" (Ref.at "vcnt" (.var "nv")) (.lit 1),   -- 90
      .xchg "_" (Ref.at "nvn" (.var "fr")) (.var "nv"),   -- 91
      .xchg "_" (Ref.at "cnt" (.var "fr")) (.lit 1),   -- 92
      .xchg "_" (Ref.at "owed" (.var "nodeid")) (.lit 1),   -- 93
      .xchg "_" (Ref.at "nid" (.var "fr")) (.var "nodeid"),   -- 94
      .assign "r" (.var "nv"),   -- 95
      .jmp 98,   -- 96
      .assign "r" (.sym "NULL" 0),   -- 97
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 98
      .br (.eq (.var "r") (.var "nv")) 103,   -- 99
      .assign "nv" (.lit 0),   -- 100
      .assign "hv" (.var "r"),   -- 101
      .jmp 104,   -- 102
      .assign "hv" (.var "r"),   -- 103
      .jmp 105,   -- 104
      .jmp 141,   -- 105
      .br (.eq (.var "hv") (.lit 0)) 141,   -- 106
      .assign "l" (.lit 0),   -- 107
      .assign "me" .cpu,   -- 108
      .load "self" (Ref.at "current" (.var "me")),   -- 109
      .br .tt 116,   -- 110
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 111
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 115,   -- 112
      .jmp 116,   -- 113
      .jmp 115,   -- 114
      .jmp 110,   -- 115
      .assign "i" (.lit 0),   -- 116
      .assign "r" (.sym "NULL" 0),   -- 117
      .assign "en" (.lit 0),   -- 118
      .assign "ec" (.lit 0),   -- 119
      .br (.lt (.var "i") (.sym "FUSE_NODES_MAX" NT)) 136,   -- 120
      .br (.eq (.var "r") (.sym "NULL" 0)) 134,   -- 121
      .load "x" (Ref.at "nvn" (.var "i")),   -- 122
      .br (.ne (.var "x") (.sym "NULL" 0)) 133,   -- 123
      .load "rc" (Ref.at "vcnt" (.var "x")),   -- 124
      .br (.eq (.var "rc") (.lit 1)) 132,   -- 125
      .xchg "en" (Ref.at "nid" (.var "i")) (.lit 0),   -- 126
      .xchg "ec" (Ref.at "cnt" (.var "i")) (.lit 0),   -- 127
      .xchg "_" (Ref.at "owed" (.var "en")) (.lit 0),   -- 128
      .xchg "_" (Ref.at "nvn" (.var "i")) (.sym "NULL" 0),   -- 129
      .assign "r" (.var "x"),   -- 130
      .jmp 132,   -- 131
      .jmp 133,   -- 132
      .jmp 134,   -- 133
      .assign "i" (.add (.var "i") (.lit 1)),   -- 134
      .jmp 120,   -- 135
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 136
      .xchg "_" (Ref.at "o_nodeid" (.var "o")) (.var "en"),   -- 137
      .xchg "_" (Ref.at "o_count" (.var "o")) (.var "ec"),   -- 138
      .assign "hv" (.var "r"),   -- 139
      .jmp 141,   -- 140
      .jmp 2   -- 141
    ] := by
  decide

end Files.FuseNode
