-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/tmpfs_dir.lean

A tmpfs directory (PLAN.md, w2b; doc/tmpfs-survey.md, section 3):
the program. Four functions, emitted as files/tmpfs_dir.c, by which a
name is looked up, made, removed and listed while lookups on other
CPUs go on.

## The design

* A directory is a list of entry records from its `head` through
  `next`, newest first. A record is a name, the node it names
  (`node`, a vnode) and a cookie. The records are the filesystem's
  (files/tmpfs.c: kmalloc and kfree, trusted); a record is in the
  list exactly from its insert's store of `head` to its remove's
  store that unlinks it.
* One lock per tmpfs, the name lock (concurrency/LOCKORDER, class
  tmpfs): every function here is one section of it, and every write
  of a directory's words, a record's words or a node's link count is
  an exchange made inside one. So a lookup is answered for the
  directory as it is at one instant, that of its release.
* A name is a reference. The record of a name holds one reference to
  its node, taken by `tmpfs_dir_insert` (vnode_get) before the
  record's `node` word is stored, and dropped by `tmpfs_dir_remove`
  (vnode_put) after the word is cleared, the record is out of the
  list and the lock is released. A lookup takes its own reference
  inside the section in which it found the record, so it never takes
  one of a node whose count can have reached zero
  (files/INVARIANTS.md, "vnode_ops": the filesystem's obligation).
* `nlink`, a node's link count, is the number of records naming it:
  counted up before the record's word is stored and down after it is
  cleared, inside the same section.
* A cookie is drawn from the directory's counter (`nextc`) at the
  insert and never used again; `tmpfs_dir_next(pos)` answers the
  record of the greatest cookie below `pos`, which is how a readdir
  goes through a directory that changes (newest first, an entry
  removed is not answered, one made later is not seen).

`x = tmpfs_dir_lookup(tf, d, name, len)`: the node the name names,
with a reference for the caller, or NULL.

`x2 = tmpfs_dir_insert(tf, d, e, x, name, len)`: with no record of
that name, the caller's blank record `e` becomes the name's, naming
`x`, and the answer is NULL; with one, nothing changes, `e` is still
the caller's and the answer is the node that record names, with a
reference for the caller. The caller holds `x`.

`cur = tmpfs_dir_remove(tf, d, name, len)`: the record of that name
taken out of the list, its reference to its node put; the record is
the caller's to free. NULL with no such name.

`bc = tmpfs_dir_next(tf, d, pos, out)`: the cookie of the record with
the greatest cookie below `pos`, that record reported into `out`
(tmpfs_ent_out, files/tmpfs.c, under the lock), or 0 with none.

## The model

A name is a number here (`nm`, a ghost of the caller's `name` and
`len`) and bytes in the C: `tmpfs_name_eq(cur, name, len)` answers
whether the record's name is those bytes, and `tmpfs_ent_name(e,
name, len)` writes them (files/tmpfs_prims.h, trusted: read). A
record is a number 1..NE and a vnode 1..NV; 0 is NULL. `estate` is
the allocator's word for a record (kmalloc's claim and kfree: a
compare-and-swap and an exchange in the test, as mount_alloc's in
files/mtabd.lean). The directory `d` is the one directory of the
test (0); the C's is a pointer (w2b's tmpfs has one directory, the
root: a second directory's list beside the first is w2d's to prove).

## The test

Every CPU, forever, with a vnode reference in its hand (`hv`) or
none: takes a new vnode from the filesystem, hands another reference
to the rest of the kernel or takes one back (`ext`: open files,
contexts, mounts), drops its hand; looks a name up into its hand;
claims a record and inserts its hand's vnode under a name (so one
vnode can have several names here: w2f's hard links are in the
model), freeing the record and dropping the reference it was handed
when the name exists; removes a name and frees its record; asks for
the next record below any cookie.

`vnode_get` and `vnode_put` are files/vnode.c's, with their bodies
here. The lock is taken through its specification
(concurrency/adaptive_spec.lean). No plain store: every write is an
exchange, a compare-and-swap or an increment, so the theorems hold of
x86-TSO runs as stated (files/tmpfs_dir_inv.lean, `prog_storeFree`).
-/

set_option warningAsError true

namespace Files.TmpfsDir
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- Vnodes are 1..NV in the test, records 1..NE and names 0..NN-1. -/
def NV : Nat := 3
def NE : Nat := 3
def NN : Nat := 2

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0

def vcntOf (x : Expr) : Ref := Ref.at "vcnt" x
def extOf (x : Expr) : Ref := Ref.at "ext" x
def nlinkOf (x : Expr) : Ref := Ref.at "nlink" x
def dheadOf (d : Expr) : Ref := Ref.at "dhead" d
def dnextcOf (d : Expr) : Ref := Ref.at "dnextc" d
def enextOf (e : Expr) : Ref := Ref.at "enext" e
def enodeOf (e : Expr) : Ref := Ref.at "enode" e
def enameOf (e : Expr) : Ref := Ref.at "ename" e
def ecookieOf (e : Expr) : Ref := Ref.at "ecookie" e
def estateOf (e : Expr) : Ref := Ref.at "estate" e

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def lockT (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (.lit 0))) (.call "adaptive_acquire(&tf->lock)" acq)
def unlockT (rel : Stmt) : Stmt := .call "adaptive_release(&tf->lock)" rel

/-- `vnode_get(x)`, `vnode_put(x)`: files/vnode.c's, their bodies as
files/vnode.lean has them. -/
def vnodeGet (x : String) : Stmt := .call s!"vnode_get({x})" (.fetchAdd "_" (vcntOf (v x)) (.lit 1))
def vnodePut (x : String) : Stmt := .call s!"vnode_put({x})" (seqs [
  .load "ov" (vcntOf (v x)),
  .cas "sn" (vcntOf (v x)) (v "ov") (.sub (v "ov") (.lit 1)),
  .«while» (.ne (v "sn") (v "ov"))
    (.seq (.assign "ov" (v "sn")) (.cas "sn" (vcntOf (v x)) (v "ov") (.sub (v "ov") (.lit 1)))),
  .ite (.eq (v "ov") (.lit 1)) (.prim s!"vnode_release({x})") .skip])

/-- `ok = tmpfs_name_eq(cur, name, len)`: whether the record's name
is the caller's. -/
def nameEq : Stmt := .call "ok = tmpfs_name_eq(cur, name, len)" (seqs [
  .load "k" (enameOf (v "cur")),
  .ite (.eq (v "k") (v "nm")) (.assign "ok" (.lit 1)) (.assign "ok" (.lit 0))])

/-- `tmpfs_ent_name(e, name, len)`: the caller's name into the
record. -/
def nameSet : Stmt := .call "tmpfs_ent_name(e, name, len)" (.xchg "_" (enameOf (v "e")) (v "nm"))

def entFree (e : String) : Stmt := .call s!"tmpfs_ent_free({e})" (.xchg "_" (estateOf (v e)) (.lit 0))

/-- `x = tmpfs_dir_lookup(tf, d, name, len)`. -/
def lookupS (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .assign "x" NONE,
  .load "cur" (dheadOf (v "d")),
  .«while» (.and (.ne (v "cur") NONE) (.eq (v "x") NONE)) (seqs [
    nameEq,
    .ite (.ne (v "ok") (.lit 0))
      (seqs [.load "x" (enodeOf (v "cur")), vnodeGet "x"])
      (.load "cur" (enextOf (v "cur")))]),
  unlockT rel]

/-- `x2 = tmpfs_dir_insert(tf, d, e, x, name, len)`. -/
def insertS (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .assign "x2" NONE,
  .load "cur" (dheadOf (v "d")),
  .«while» (.and (.ne (v "cur") NONE) (.eq (v "x2") NONE)) (seqs [
    nameEq,
    .ite (.ne (v "ok") (.lit 0))
      (seqs [.load "x2" (enodeOf (v "cur")), vnodeGet "x2"])
      (.load "cur" (enextOf (v "cur")))]),
  .ite (.eq (v "x2") NONE)
    (seqs [
      nameSet,
      .load "c" (dnextcOf (v "d")),
      .xchg "_" (dnextcOf (v "d")) (.add (v "c") (.lit 1)),
      .xchg "_" (ecookieOf (v "e")) (v "c"),
      vnodeGet "x",
      .load "c" (nlinkOf (v "x")),
      .xchg "_" (nlinkOf (v "x")) (.add (v "c") (.lit 1)),
      .xchg "_" (enodeOf (v "e")) (v "x"),
      .load "nx" (dheadOf (v "d")),
      .xchg "_" (enextOf (v "e")) (v "nx"),
      .xchg "_" (dheadOf (v "d")) (v "e")])
    .skip,
  unlockT rel]

/-- `cur = tmpfs_dir_remove(tf, d, name, len)`. -/
def removeS (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .assign "nd" NONE,
  .assign "prev" NONE,
  .load "cur" (dheadOf (v "d")),
  .«while» (.and (.ne (v "cur") NONE) (.eq (v "nd") NONE)) (seqs [
    nameEq,
    .ite (.ne (v "ok") (.lit 0))
      (seqs [
        .load "nx" (enextOf (v "cur")),
        .ite (.eq (v "prev") NONE)
          (.xchg "_" (dheadOf (v "d")) (v "nx"))
          (.xchg "_" (enextOf (v "prev")) (v "nx")),
        .xchg "nd" (enodeOf (v "cur")) NONE,
        .load "c" (nlinkOf (v "nd")),
        .xchg "_" (nlinkOf (v "nd")) (.sub (v "c") (.lit 1))])
      (seqs [.assign "prev" (v "cur"), .load "cur" (enextOf (v "cur"))])]),
  unlockT rel,
  .ite (.ne (v "nd") NONE) (vnodePut "nd") .skip]

/-- `bc = tmpfs_dir_next(tf, d, pos, out)`. -/
def nextS (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .assign "best" NONE,
  .assign "bc" (.lit 0),
  .load "cur" (dheadOf (v "d")),
  .«while» (.ne (v "cur") NONE) (seqs [
    .load "c" (ecookieOf (v "cur")),
    .ite (.and (.lt (v "c") (v "pos")) (.lt (v "bc") (v "c")))
      (seqs [.assign "best" (v "cur"), .assign "bc" (v "c")])
      .skip,
    .load "cur" (enextOf (v "cur"))]),
  .ite (.ne (v "best") NONE) (.call "tmpfs_ent_out(best, out)" (.prim "tmpfs_ent_out")) .skip,
  unlockT rel]

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

def ops (acq rel : Stmt) : List Stmt := [
  -- 0: a new vnode from the filesystem, into the hand
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.choose "x" (.lit (NV + 1)),
           .ite (.ne (v "x") (.lit 0))
             (seqs [.cas "ok" (vcntOf (v "x")) (.lit 0) (.lit 1),
                    .ite (.eq (v "ok") (.lit 0)) (.assign "hv" (v "x")) .skip])
             .skip])
    .skip,
  -- 1: another reference to the hand's vnode, kept elsewhere
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.assign "x" (v "hv"), vnodeGet "x", .fetchAdd "_" (extOf (v "x")) (.lit 1)])
    .skip,
  -- 2: a reference kept elsewhere, into the hand
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.choose "x" (.lit (NV + 1)),
           .load "k" (extOf (v "x")),
           .ite (.and (.ne (v "x") (.lit 0)) (.ne (v "k") (.lit 0)))
             (seqs [.cas "ok" (extOf (v "x")) (v "k") (.sub (v "k") (.lit 1)),
                    .ite (.eq (v "ok") (v "k")) (.assign "hv" (v "x")) .skip])
             .skip])
    .skip,
  -- 3: drop the hand
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.assign "x" (v "hv"), .assign "hv" (.lit 0), vnodePut "x"])
    .skip,
  -- 4: a name looked up, into the hand
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.choose "nm" (.lit NN),
           .assign "d" (.lit 0),
           .call "x = tmpfs_dir_lookup(tf, d, name, len)" (lookupS acq rel),
           .assign "hv" (v "x")])
    .skip,
  -- 5: the hand's vnode under a name, in a record claimed for it
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.choose "e" (.lit NE),
           .assign "e" (.add (v "e") (.lit 1)),
           .cas "ok" (estateOf (v "e")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0))
             (seqs [.choose "nm" (.lit NN),
                    .assign "d" (.lit 0),
                    .assign "x" (v "hv"),
                    .call "x2 = tmpfs_dir_insert(tf, d, e, x, name, len)" (insertS acq rel),
                    .ite (.ne (v "x2") NONE) (seqs [entFree "e", vnodePut "x2"]) .skip])
             .skip])
    .skip,
  -- 6: a name removed, its record freed
  seqs [.choose "nm" (.lit NN),
        .assign "d" (.lit 0),
        .call "cur = tmpfs_dir_remove(tf, d, name, len)" (removeS acq rel),
        .ite (.ne (v "cur") NONE) (entFree "cur") .skip],
  -- 7: the next record below a cookie
  seqs [.choose "pos" (.lit 8),
        .assign "d" (.lit 0),
        .call "bc = tmpfs_dir_next(tf, d, pos, out)" (nextS acq rel)]]

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs [.choose "op" (.lit 8), opChain 0 (ops acq rel)]))

/-- The program the invariant is proved of: the lock's
specification for its bodies. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 218,   -- 2
      .choose "op" (.lit 8),   -- 3
      .br (.eq (.var "op") (.lit 0)) 15,   -- 4
      .br (.eq (.var "hv") (.lit 0)) 14,   -- 5
      .choose "x" (.lit 4),   -- 6
      .br (.ne (.var "x") (.lit 0)) 13,   -- 7
      .cas "ok" (Ref.at "vcnt" (.var "x")) (.lit 0) (.lit 1),   -- 8
      .br (.eq (.var "ok") (.lit 0)) 12,   -- 9
      .assign "hv" (.var "x"),   -- 10
      .jmp 12,   -- 11
      .jmp 13,   -- 12
      .jmp 14,   -- 13
      .jmp 217,   -- 14
      .br (.eq (.var "op") (.lit 1)) 22,   -- 15
      .br (.ne (.var "hv") (.lit 0)) 21,   -- 16
      .assign "x" (.var "hv"),   -- 17
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 18
      .fetchAdd "_" (Ref.at "ext" (.var "x")) (.lit 1),   -- 19
      .jmp 21,   -- 20
      .jmp 217,   -- 21
      .br (.eq (.var "op") (.lit 2)) 34,   -- 22
      .br (.eq (.var "hv") (.lit 0)) 33,   -- 23
      .choose "x" (.lit 4),   -- 24
      .load "k" (Ref.at "ext" (.var "x")),   -- 25
      .br (.and (.ne (.var "x") (.lit 0)) (.ne (.var "k") (.lit 0))) 32,   -- 26
      .cas "ok" (Ref.at "ext" (.var "x")) (.var "k") (.sub (.var "k") (.lit 1)),   -- 27
      .br (.eq (.var "ok") (.var "k")) 31,   -- 28
      .assign "hv" (.var "x"),   -- 29
      .jmp 31,   -- 30
      .jmp 32,   -- 31
      .jmp 33,   -- 32
      .jmp 217,   -- 33
      .br (.eq (.var "op") (.lit 3)) 49,   -- 34
      .br (.ne (.var "hv") (.lit 0)) 48,   -- 35
      .assign "x" (.var "hv"),   -- 36
      .assign "hv" (.lit 0),   -- 37
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 38
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 39
      .br (.ne (.var "sn") (.var "ov")) 44,   -- 40
      .assign "ov" (.var "sn"),   -- 41
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 42
      .jmp 40,   -- 43
      .br (.eq (.var "ov") (.lit 1)) 47,   -- 44
      .prim "vnode_release(x)",   -- 45
      .jmp 47,   -- 46
      .jmp 48,   -- 47
      .jmp 217,   -- 48
      .br (.eq (.var "op") (.lit 4)) 80,   -- 49
      .br (.eq (.var "hv") (.lit 0)) 79,   -- 50
      .choose "nm" (.lit 2),   -- 51
      .assign "d" (.lit 0),   -- 52
      .assign "l" (.lit 0),   -- 53
      .assign "me" .cpu,   -- 54
      .load "self" (Ref.at "current" (.var "me")),   -- 55
      .br .tt 62,   -- 56
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 57
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 61,   -- 58
      .jmp 62,   -- 59
      .jmp 61,   -- 60
      .jmp 56,   -- 61
      .assign "x" (.sym "NULL" 0),   -- 62
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 63
      .br (.and (.ne (.var "cur") (.sym "NULL" 0)) (.eq (.var "x") (.sym "NULL" 0))) 76,   -- 64
      .load "k" (Ref.at "ename" (.var "cur")),   -- 65
      .br (.eq (.var "k") (.var "nm")) 69,   -- 66
      .assign "ok" (.lit 1),   -- 67
      .jmp 70,   -- 68
      .assign "ok" (.lit 0),   -- 69
      .br (.ne (.var "ok") (.lit 0)) 74,   -- 70
      .load "x" (Ref.at "enode" (.var "cur")),   -- 71
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 72
      .jmp 75,   -- 73
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 74
      .jmp 64,   -- 75
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 76
      .assign "hv" (.var "x"),   -- 77
      .jmp 79,   -- 78
      .jmp 217,   -- 79
      .br (.eq (.var "op") (.lit 5)) 141,   -- 80
      .br (.ne (.var "hv") (.lit 0)) 140,   -- 81
      .choose "e" (.lit 3),   -- 82
      .assign "e" (.add (.var "e") (.lit 1)),   -- 83
      .cas "ok" (Ref.at "estate" (.var "e")) (.lit 0) (.lit 1),   -- 84
      .br (.eq (.var "ok") (.lit 0)) 139,   -- 85
      .choose "nm" (.lit 2),   -- 86
      .assign "d" (.lit 0),   -- 87
      .assign "x" (.var "hv"),   -- 88
      .assign "l" (.lit 0),   -- 89
      .assign "me" .cpu,   -- 90
      .load "self" (Ref.at "current" (.var "me")),   -- 91
      .br .tt 98,   -- 92
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 93
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 97,   -- 94
      .jmp 98,   -- 95
      .jmp 97,   -- 96
      .jmp 92,   -- 97
      .assign "x2" (.sym "NULL" 0),   -- 98
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 99
      .br (.and (.ne (.var "cur") (.sym "NULL" 0)) (.eq (.var "x2") (.sym "NULL" 0))) 112,   -- 100
      .load "k" (Ref.at "ename" (.var "cur")),   -- 101
      .br (.eq (.var "k") (.var "nm")) 105,   -- 102
      .assign "ok" (.lit 1),   -- 103
      .jmp 106,   -- 104
      .assign "ok" (.lit 0),   -- 105
      .br (.ne (.var "ok") (.lit 0)) 110,   -- 106
      .load "x2" (Ref.at "enode" (.var "cur")),   -- 107
      .fetchAdd "_" (Ref.at "vcnt" (.var "x2")) (.lit 1),   -- 108
      .jmp 111,   -- 109
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 110
      .jmp 100,   -- 111
      .br (.eq (.var "x2") (.sym "NULL" 0)) 125,   -- 112
      .xchg "_" (Ref.at "ename" (.var "e")) (.var "nm"),   -- 113
      .load "c" (Ref.at "dnextc" (.var "d")),   -- 114
      .xchg "_" (Ref.at "dnextc" (.var "d")) (.add (.var "c") (.lit 1)),   -- 115
      .xchg "_" (Ref.at "ecookie" (.var "e")) (.var "c"),   -- 116
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 117
      .load "c" (Ref.at "nlink" (.var "x")),   -- 118
      .xchg "_" (Ref.at "nlink" (.var "x")) (.add (.var "c") (.lit 1)),   -- 119
      .xchg "_" (Ref.at "enode" (.var "e")) (.var "x"),   -- 120
      .load "nx" (Ref.at "dhead" (.var "d")),   -- 121
      .xchg "_" (Ref.at "enext" (.var "e")) (.var "nx"),   -- 122
      .xchg "_" (Ref.at "dhead" (.var "d")) (.var "e"),   -- 123
      .jmp 125,   -- 124
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 125
      .br (.ne (.var "x2") (.sym "NULL" 0)) 138,   -- 126
      .xchg "_" (Ref.at "estate" (.var "e")) (.lit 0),   -- 127
      .load "ov" (Ref.at "vcnt" (.var "x2")),   -- 128
      .cas "sn" (Ref.at "vcnt" (.var "x2")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 129
      .br (.ne (.var "sn") (.var "ov")) 134,   -- 130
      .assign "ov" (.var "sn"),   -- 131
      .cas "sn" (Ref.at "vcnt" (.var "x2")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 132
      .jmp 130,   -- 133
      .br (.eq (.var "ov") (.lit 1)) 137,   -- 134
      .prim "vnode_release(x2)",   -- 135
      .jmp 137,   -- 136
      .jmp 138,   -- 137
      .jmp 139,   -- 138
      .jmp 140,   -- 139
      .jmp 217,   -- 140
      .br (.eq (.var "op") (.lit 6)) 191,   -- 141
      .choose "nm" (.lit 2),   -- 142
      .assign "d" (.lit 0),   -- 143
      .assign "l" (.lit 0),   -- 144
      .assign "me" .cpu,   -- 145
      .load "self" (Ref.at "current" (.var "me")),   -- 146
      .br .tt 153,   -- 147
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 148
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 152,   -- 149
      .jmp 153,   -- 150
      .jmp 152,   -- 151
      .jmp 147,   -- 152
      .assign "nd" (.sym "NULL" 0),   -- 153
      .assign "prev" (.sym "NULL" 0),   -- 154
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 155
      .br (.and (.ne (.var "cur") (.sym "NULL" 0)) (.eq (.var "nd") (.sym "NULL" 0))) 175,   -- 156
      .load "k" (Ref.at "ename" (.var "cur")),   -- 157
      .br (.eq (.var "k") (.var "nm")) 161,   -- 158
      .assign "ok" (.lit 1),   -- 159
      .jmp 162,   -- 160
      .assign "ok" (.lit 0),   -- 161
      .br (.ne (.var "ok") (.lit 0)) 172,   -- 162
      .load "nx" (Ref.at "enext" (.var "cur")),   -- 163
      .br (.eq (.var "prev") (.sym "NULL" 0)) 167,   -- 164
      .xchg "_" (Ref.at "dhead" (.var "d")) (.var "nx"),   -- 165
      .jmp 168,   -- 166
      .xchg "_" (Ref.at "enext" (.var "prev")) (.var "nx"),   -- 167
      .xchg "nd" (Ref.at "enode" (.var "cur")) (.sym "NULL" 0),   -- 168
      .load "c" (Ref.at "nlink" (.var "nd")),   -- 169
      .xchg "_" (Ref.at "nlink" (.var "nd")) (.sub (.var "c") (.lit 1)),   -- 170
      .jmp 174,   -- 171
      .assign "prev" (.var "cur"),   -- 172
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 173
      .jmp 156,   -- 174
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 175
      .br (.ne (.var "nd") (.sym "NULL" 0)) 187,   -- 176
      .load "ov" (Ref.at "vcnt" (.var "nd")),   -- 177
      .cas "sn" (Ref.at "vcnt" (.var "nd")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 178
      .br (.ne (.var "sn") (.var "ov")) 183,   -- 179
      .assign "ov" (.var "sn"),   -- 180
      .cas "sn" (Ref.at "vcnt" (.var "nd")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 181
      .jmp 179,   -- 182
      .br (.eq (.var "ov") (.lit 1)) 186,   -- 183
      .prim "vnode_release(nd)",   -- 184
      .jmp 186,   -- 185
      .jmp 187,   -- 186
      .br (.ne (.var "cur") (.sym "NULL" 0)) 190,   -- 187
      .xchg "_" (Ref.at "estate" (.var "cur")) (.lit 0),   -- 188
      .jmp 190,   -- 189
      .jmp 217,   -- 190
      .choose "pos" (.lit 8),   -- 191
      .assign "d" (.lit 0),   -- 192
      .assign "l" (.lit 0),   -- 193
      .assign "me" .cpu,   -- 194
      .load "self" (Ref.at "current" (.var "me")),   -- 195
      .br .tt 202,   -- 196
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 197
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 201,   -- 198
      .jmp 202,   -- 199
      .jmp 201,   -- 200
      .jmp 196,   -- 201
      .assign "best" (.sym "NULL" 0),   -- 202
      .assign "bc" (.lit 0),   -- 203
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 204
      .br (.ne (.var "cur") (.sym "NULL" 0)) 213,   -- 205
      .load "c" (Ref.at "ecookie" (.var "cur")),   -- 206
      .br (.and (.lt (.var "c") (.var "pos")) (.lt (.var "bc") (.var "c"))) 211,   -- 207
      .assign "best" (.var "cur"),   -- 208
      .assign "bc" (.var "c"),   -- 209
      .jmp 211,   -- 210
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 211
      .jmp 205,   -- 212
      .br (.ne (.var "best") (.sym "NULL" 0)) 216,   -- 213
      .prim "tmpfs_ent_out",   -- 214
      .jmp 216,   -- 215
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 216
      .jmp 2   -- 217
    ] := by
  decide

end Files.TmpfsDir
