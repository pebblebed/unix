-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/tmpfs_dir.lean

A tmpfs's directories (PLAN.md, w2b and w2d; doc/tmpfs-survey.md,
section 3): the program. Seven functions, emitted as
files/tmpfs_dir.c, by which a name is looked up, made, removed and
listed, a directory made and removed, and a parent word read, while
lookups on other CPUs go on.

## The design

* A directory is a node with a list of entry records from its `head`
  through `next`, newest first. A record is a name, the node it names
  (`node`, a vnode) and a cookie. The records are the filesystem's
  (files/tmpfs.c: kmalloc and kfree, trusted); a record is in a list
  exactly from its insert's store of `head` to its remove's store
  that unlinks it.
* One lock per tmpfs, the name lock (concurrency/LOCKORDER, class
  tmpfs): every function here is one section of it, and every write
  of a directory's words, a record's words, a node's link count, a
  node's state or a parent word is an exchange made inside one. So a
  lookup is answered for its directory as it is at one instant, that
  of its release.
* A name is a reference. The record of a name holds one reference to
  its node, taken by `tmpfs_dir_insert` (vnode_get) before the
  record's `node` word is stored, and dropped by `tmpfs_dir_remove`
  (vnode_put) after the word is cleared, the record is out of the
  list and the lock is released. A lookup takes its own reference
  inside the section in which it found the record, so it never takes
  one of a node whose count can have reached zero
  (files/INVARIANTS.md, "vnode_ops": the filesystem's obligation).
* A node's `state` says what it is to this file: 0, no directory (a
  file, or a directory not yet made one); TMPFS_LIVE, a directory
  that takes names, from its making to its rmdir; TMPFS_DEAD, one
  removed. Only a live directory lists anything: an insert tests the
  state in the section in which it links its record, and an rmdir
  tests that the list is empty in the section in which it makes the
  directory dead, so no create comes between the test and the death,
  and none after. A removed directory is still a node while a
  reference holds it (a process's cwd, an open file): lookups in it
  answer NULL and inserts the error, which is the reference kernel's
  ENOENT for both.
* A directory's `parent` word is the directory it was made in (a
  root's is itself), what ".." answers. The word is a reference:
  taken (vnode_get) before the word is stored, when the node is made
  a directory, in the insert's section; kept when the directory is
  removed, as the reference kernel keeps a removed directory's
  parent, so ".." from a removed cwd still answers; and taken out by
  `tmpfs_dir_orphan`, which the node's release calls and which acts
  only on a dead directory whose count is zero: the caller puts the
  reference it is handed. So a parent word never names a freed node,
  and the words have no cycle: a word is stored only into a node
  that is no directory yet, which is no node's parent.
* `nlink`, a node's link count, is the number of records naming it,
  one more while it is a live directory (its "."), and one for each
  live directory whose parent word names it (their ".."): counted up
  before the word it counts is stored and down after it is cleared,
  inside the same section. A new directory has 2, its parent one
  more; a root, its own parent, 2.
* A cookie is drawn from the directory's counter (`nextc`) at the
  insert and never used again; `tmpfs_dir_next(pos)` answers the
  record of the greatest cookie below `pos`, which is how a readdir
  goes through a directory that changes (newest first, an entry
  removed is not answered, one made later is not seen).

`x = tmpfs_dir_lookup(tf, d, name, len)`: the node the name names in
`d`, with a reference for the caller, or NULL.

`x2 = tmpfs_dir_insert(tf, d, e, x, kd, name, len, err)`: with no
record of that name in the live directory `d`, the caller's blank
record `e` becomes the name's, naming `x`, the answer is NULL and
`*err` 0; with `kd` not 0 and `x` no directory yet, `x` is made a
live directory whose parent is `d` in the same section. With a record
of the name, nothing changes, `e` is still the caller's and the
answer is the node that record names, with a reference for the
caller. With none and `d` not a live directory, nothing changes, the
answer is NULL and `*err` is ERR(ENOENT). The caller holds `d` and
`x`.

`cur = tmpfs_dir_remove(tf, d, wd, name, len, err)`: the record of
that name taken out of `d`'s list, its reference to its node put; the
record is the caller's to free. With `wd` 0 the node must be no
directory (ERR(EISDIR)); with `wd` not 0 it must be a live directory
(ERR(ENOTDIR)) whose list is empty (ERR(ENOTEMPTY)), and it is made
dead in the same section. NULL with no such name, or with the error
and nothing changed.

`bc = tmpfs_dir_next(tf, d, pos, out)`: the cookie of the record with
the greatest cookie below `pos`, that record reported into `out`
(tmpfs_ent_out, files/tmpfs.c, under the lock), or 0 with none.

`tmpfs_dir_root(tf, x)`: `x`, no directory yet, made a live directory
that is its own parent (a mount's root).

`p = tmpfs_dir_parent(tf, x)`: the node `x`'s parent word names, with
a reference for the caller, or NULL.

`p = tmpfs_dir_orphan(tf, x)`: where `x` is a dead directory whose
count is zero, its parent word taken out and `x` no directory; the
word's reference is the caller's to put. NULL otherwise.

## The model

A name is a number here (`nm`, a ghost of the caller's `name` and
`len`) and bytes in the C: `tmpfs_name_eq(cur, name, len)` answers
whether the record's name is those bytes, and `tmpfs_ent_name(e,
name, len)` writes them (files/tmpfs_prims.h, trusted: read). A
record is a number 1..NE and a vnode 1..NV; 0 is NULL. `estate` is
the allocator's word for a record (kmalloc's claim and kfree: a
compare-and-swap and an exchange in the test, as mount_alloc's in
files/mtabd.lean). A directory is its node: `dhead`, `dnextc`,
`dstate` and `parent` are indexed by vnodes, and the C's are fields
of the node (files/tmpfs.h, tmpfs_nd).

## The test

Every CPU, forever, with a vnode reference in each of two hands (`hv`
and `hd`, the directory the name operations act in) or none: takes a
new vnode from the filesystem, hands another reference to the rest of
the kernel or takes one back (`ext`: open files, contexts, mounts),
drops a hand, moves the one hand's reference into the other; looks a
name up into its hand; claims a record and inserts its hand's vnode
under a name, as a file's name or as a new directory (so one vnode
can have several names here, a directory too: w2f's hard links are in
the model, and more than the C does), freeing the record and
dropping the reference it was handed when the name exists; removes a
name, as a file's or as an empty directory's, and frees its record;
asks for the next record below any cookie; makes its hand's vnode a
root; takes its hand's vnode's parent and drops it; orphans any
vnode. A vnode whose count reached zero is taken again by the first
of these with whatever state it had (the C's node is freed and a new
one is zeros: the test's is the wider).

`vnode_get` and `vnode_put` are files/vnode.c's, with their bodies
here. The lock is taken through its specification
(concurrency/adaptive_spec.lean). No plain store: every write is an
exchange, a compare-and-swap or an increment, so the theorems hold of
x86-TSO runs as stated (files/tmpfs_dir_thm.lean, `prog_storeFree`).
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
def dstateOf (x : Expr) : Ref := Ref.at "dstate" x
def parentOf (x : Expr) : Ref := Ref.at "parent" x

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

/-- A directory's state word: 0 for a node that is no directory (a
file, or a directory not yet made one), TMPFS_LIVE from its making to
its rmdir, TMPFS_DEAD after. -/
def LIVE : Expr := .sym "TMPFS_LIVE" 1
def DEAD : Expr := .sym "TMPFS_DEAD" 2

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

/-- The node `x`, no directory until now, made a live directory whose
parent word is `d` (itself, for a root): its link count one more (its
"."), its state, a reference to `d` for the parent word, `d`'s link
count one more (the ".." of `x`), the word. Each count goes up before
the word it counts is stored. Inside a section. -/
def dirLink (d x : String) : Stmt := seqs [
  .load "c" (nlinkOf (v x)),
  .xchg "_" (nlinkOf (v x)) (.add (v "c") (.lit 1)),
  .xchg "_" (dstateOf (v x)) LIVE,
  vnodeGet d,
  .load "c" (nlinkOf (v d)),
  .xchg "_" (nlinkOf (v d)) (.add (v "c") (.lit 1)),
  .xchg "_" (parentOf (v x)) (v d)]

/-- `x2 = tmpfs_dir_insert(tf, d, e, x, kd, name, len, err)`. -/
def insertS (acq rel : Stmt) : Stmt := seqs [
  .assign "er" (.lit 0),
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
      .load "ds" (dstateOf (v "d")),
      .ite (.eq (v "ds") LIVE)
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
          .xchg "_" (dheadOf (v "d")) (v "e"),
          .ite (.ne (v "kd") (.lit 0))
            (seqs [.load "ds" (dstateOf (v "x")),
                   .ite (.eq (v "ds") (.lit 0)) (dirLink "d" "x") .skip])
            .skip])
        (.assign "er" (.sym "ERR(ENOENT)" 1))])
    .skip,
  unlockT rel,
  .call "*err = er" .skip]

/-- `cur = tmpfs_dir_remove(tf, d, wd, name, len, err)`. -/
def removeS (acq rel : Stmt) : Stmt := seqs [
  .assign "er" (.lit 0),
  lockT acq,
  .assign "nd" NONE,
  .assign "prev" NONE,
  .load "cur" (dheadOf (v "d")),
  .«while» (.and (.and (.ne (v "cur") NONE) (.eq (v "nd") NONE)) (.eq (v "er") (.lit 0))) (seqs [
    nameEq,
    .ite (.ne (v "ok") (.lit 0))
      (seqs [
        .load "vx" (enodeOf (v "cur")),
        .load "ds" (dstateOf (v "vx")),
        .ite (.eq (v "wd") (.lit 0))
          (.ite (.ne (v "ds") (.lit 0)) (.assign "er" (.sym "ERR(EISDIR)" 1)) .skip)
          (.ite (.ne (v "ds") LIVE) (.assign "er" (.sym "ERR(ENOTDIR)" 2))
            (seqs [.load "nx" (dheadOf (v "vx")),
                   .ite (.ne (v "nx") NONE) (.assign "er" (.sym "ERR(ENOTEMPTY)" 3)) .skip])),
        .ite (.eq (v "er") (.lit 0))
          (seqs [
            .load "nx" (enextOf (v "cur")),
            .ite (.eq (v "prev") NONE)
              (.xchg "_" (dheadOf (v "d")) (v "nx"))
              (.xchg "_" (enextOf (v "prev")) (v "nx")),
            .xchg "nd" (enodeOf (v "cur")) NONE,
            .load "c" (nlinkOf (v "nd")),
            .xchg "_" (nlinkOf (v "nd")) (.sub (v "c") (.lit 1)),
            .ite (.ne (v "wd") (.lit 0))
              (seqs [
                .load "p" (parentOf (v "nd")),
                .xchg "_" (dstateOf (v "nd")) DEAD,
                .load "c" (nlinkOf (v "nd")),
                .xchg "_" (nlinkOf (v "nd")) (.sub (v "c") (.lit 1)),
                .ite (.ne (v "p") NONE)
                  (seqs [.load "c" (nlinkOf (v "p")),
                         .xchg "_" (nlinkOf (v "p")) (.sub (v "c") (.lit 1))])
                  .skip])
              .skip])
          .skip])
      (seqs [.assign "prev" (v "cur"), .load "cur" (enextOf (v "cur"))])]),
  unlockT rel,
  -- The trusted wrapper touches only attributes outside this model,
  -- then drops the name's reference by this same vnodePut body.
  .ite (.ne (v "nd") NONE) (.call "tmpfs_unlinked(nd)" (vnodePut "nd")) (.assign "cur" NONE),
  .call "*err = er" .skip]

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

/-- `tmpfs_dir_root(tf, x)`: a node that is no directory made a live
one that is its own parent. -/
def rootS (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .load "ds" (dstateOf (v "x")),
  .ite (.eq (v "ds") (.lit 0)) (dirLink "x" "x") .skip,
  unlockT rel]

/-- `p = tmpfs_dir_parent(tf, x)`. -/
def parentS (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .load "p" (parentOf (v "x")),
  .ite (.ne (v "p") NONE) (vnodeGet "p") .skip,
  unlockT rel]

/-- `p = tmpfs_dir_orphan(tf, x)`. -/
def orphanS (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .assign "p" NONE,
  .load "ds" (dstateOf (v "x")),
  .load "k" (vcntOf (v "x")),
  .ite (.and (.eq (v "ds") DEAD) (.eq (v "k") (.lit 0)))
    (seqs [.xchg "p" (parentOf (v "x")) NONE, .xchg "_" (dstateOf (v "x")) (.lit 0)])
    .skip,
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
  -- 4: a name of the directory in the other hand looked up, into the hand
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.choose "nm" (.lit NN),
           .assign "d" (v "hd"),
           .call "x = tmpfs_dir_lookup(tf, d, name, len)" (lookupS acq rel),
           .assign "hv" (v "x")])
    .skip,
  -- 5: the hand's vnode under a name of the directory in the other
  -- hand, in a record claimed for it; as a file's name or as a new
  -- directory
  .ite (.and (.ne (v "hv") (.lit 0)) (.lt (v "hv") (.lit (NV + 1))))
    (seqs [.choose "e" (.lit NE),
           .assign "e" (.add (v "e") (.lit 1)),
           .cas "ok" (estateOf (v "e")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0))
             (seqs [.choose "nm" (.lit NN),
                    .assign "d" (v "hd"),
                    .assign "x" (v "hv"),
                    .choose "kd" (.lit 2),
                    .call "x2 = tmpfs_dir_insert(tf, d, e, x, kd, name, len, err)" (insertS acq rel),
                    .ite (.ne (v "x2") NONE) (seqs [entFree "e", vnodePut "x2"])
                      (.ite (.ne (v "er") (.lit 0)) (entFree "e") .skip)])
             .skip])
    .skip,
  -- 6: a name removed, as a file's or as an empty directory's, its
  -- record freed
  seqs [.choose "nm" (.lit NN),
        .assign "d" (v "hd"),
        .choose "wd" (.lit 2),
        .call "cur = tmpfs_dir_remove(tf, d, wd, name, len, err)" (removeS acq rel),
        .ite (.ne (v "cur") NONE) (entFree "cur") .skip],
  -- 7: the next record below a cookie
  seqs [.choose "pos" (.lit 8),
        .assign "d" (v "hd"),
        .call "bc = tmpfs_dir_next(tf, d, pos, out)" (nextS acq rel)],
  -- 8: the hand's reference into the other hand
  .ite (.and (.ne (v "hv") (.lit 0)) (.eq (v "hd") (.lit 0)))
    (seqs [.assign "hd" (v "hv"), .assign "hv" (.lit 0)])
    .skip,
  -- 9: drop the other hand
  .ite (.ne (v "hd") (.lit 0))
    (seqs [.assign "x" (v "hd"), .assign "hd" (.lit 0), vnodePut "x"])
    .skip,
  -- 10: the hand's vnode made a root
  .ite (.and (.ne (v "hv") (.lit 0)) (.lt (v "hv") (.lit (NV + 1))))
    (seqs [.assign "x" (v "hv"),
           .call "tmpfs_dir_root(tf, x)" (rootS acq rel)])
    .skip,
  -- 11: the parent of the hand's vnode, taken and dropped
  .ite (.and (.ne (v "hv") (.lit 0)) (.lt (v "hv") (.lit (NV + 1))))
    (seqs [.assign "x" (v "hv"),
           .call "p = tmpfs_dir_parent(tf, x)" (parentS acq rel),
           .ite (.ne (v "p") NONE) (vnodePut "p") .skip])
    .skip,
  -- 12: any vnode's parent word taken, if it is a removed directory
  -- nothing references, and the word's reference dropped
  seqs [.choose "x" (.lit (NV + 1)),
        .ite (.ne (v "x") (.lit 0))
          (seqs [.call "p = tmpfs_dir_orphan(tf, x)" (orphanS acq rel),
                 .ite (.ne (v "p") NONE) (vnodePut "p") .skip])
          .skip]]

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs [.choose "op" (.lit 13), opChain 0 (ops acq rel)]))

/-- The program the invariant is proved of: the lock's
specification for its bodies. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 377,   -- 2
      .choose "op" (.lit 13),   -- 3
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
      .jmp 376,   -- 14
      .br (.eq (.var "op") (.lit 1)) 22,   -- 15
      .br (.ne (.var "hv") (.lit 0)) 21,   -- 16
      .assign "x" (.var "hv"),   -- 17
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 18
      .fetchAdd "_" (Ref.at "ext" (.var "x")) (.lit 1),   -- 19
      .jmp 21,   -- 20
      .jmp 376,   -- 21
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
      .jmp 376,   -- 33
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
      .jmp 376,   -- 48
      .br (.eq (.var "op") (.lit 4)) 80,   -- 49
      .br (.eq (.var "hv") (.lit 0)) 79,   -- 50
      .choose "nm" (.lit 2),   -- 51
      .assign "d" (.var "hd"),   -- 52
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
      .jmp 376,   -- 79
      .br (.eq (.var "op") (.lit 5)) 162,   -- 80
      .br (.and (.ne (.var "hv") (.lit 0)) (.lt (.var "hv") (.lit 4))) 161,   -- 81
      .choose "e" (.lit 3),   -- 82
      .assign "e" (.add (.var "e") (.lit 1)),   -- 83
      .cas "ok" (Ref.at "estate" (.var "e")) (.lit 0) (.lit 1),   -- 84
      .br (.eq (.var "ok") (.lit 0)) 160,   -- 85
      .choose "nm" (.lit 2),   -- 86
      .assign "d" (.var "hd"),   -- 87
      .assign "x" (.var "hv"),   -- 88
      .choose "kd" (.lit 2),   -- 89
      .assign "er" (.lit 0),   -- 90
      .assign "l" (.lit 0),   -- 91
      .assign "me" .cpu,   -- 92
      .load "self" (Ref.at "current" (.var "me")),   -- 93
      .br .tt 100,   -- 94
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 95
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 99,   -- 96
      .jmp 100,   -- 97
      .jmp 99,   -- 98
      .jmp 94,   -- 99
      .assign "x2" (.sym "NULL" 0),   -- 100
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 101
      .br (.and (.ne (.var "cur") (.sym "NULL" 0)) (.eq (.var "x2") (.sym "NULL" 0))) 114,   -- 102
      .load "k" (Ref.at "ename" (.var "cur")),   -- 103
      .br (.eq (.var "k") (.var "nm")) 107,   -- 104
      .assign "ok" (.lit 1),   -- 105
      .jmp 108,   -- 106
      .assign "ok" (.lit 0),   -- 107
      .br (.ne (.var "ok") (.lit 0)) 112,   -- 108
      .load "x2" (Ref.at "enode" (.var "cur")),   -- 109
      .fetchAdd "_" (Ref.at "vcnt" (.var "x2")) (.lit 1),   -- 110
      .jmp 113,   -- 111
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 112
      .jmp 102,   -- 113
      .br (.eq (.var "x2") (.sym "NULL" 0)) 143,   -- 114
      .load "ds" (Ref.at "dstate" (.var "d")),   -- 115
      .br (.eq (.var "ds") (.sym "TMPFS_LIVE" 1)) 141,   -- 116
      .xchg "_" (Ref.at "ename" (.var "e")) (.var "nm"),   -- 117
      .load "c" (Ref.at "dnextc" (.var "d")),   -- 118
      .xchg "_" (Ref.at "dnextc" (.var "d")) (.add (.var "c") (.lit 1)),   -- 119
      .xchg "_" (Ref.at "ecookie" (.var "e")) (.var "c"),   -- 120
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 121
      .load "c" (Ref.at "nlink" (.var "x")),   -- 122
      .xchg "_" (Ref.at "nlink" (.var "x")) (.add (.var "c") (.lit 1)),   -- 123
      .xchg "_" (Ref.at "enode" (.var "e")) (.var "x"),   -- 124
      .load "nx" (Ref.at "dhead" (.var "d")),   -- 125
      .xchg "_" (Ref.at "enext" (.var "e")) (.var "nx"),   -- 126
      .xchg "_" (Ref.at "dhead" (.var "d")) (.var "e"),   -- 127
      .br (.ne (.var "kd") (.lit 0)) 140,   -- 128
      .load "ds" (Ref.at "dstate" (.var "x")),   -- 129
      .br (.eq (.var "ds") (.lit 0)) 139,   -- 130
      .load "c" (Ref.at "nlink" (.var "x")),   -- 131
      .xchg "_" (Ref.at "nlink" (.var "x")) (.add (.var "c") (.lit 1)),   -- 132
      .xchg "_" (Ref.at "dstate" (.var "x")) (.sym "TMPFS_LIVE" 1),   -- 133
      .fetchAdd "_" (Ref.at "vcnt" (.var "d")) (.lit 1),   -- 134
      .load "c" (Ref.at "nlink" (.var "d")),   -- 135
      .xchg "_" (Ref.at "nlink" (.var "d")) (.add (.var "c") (.lit 1)),   -- 136
      .xchg "_" (Ref.at "parent" (.var "x")) (.var "d"),   -- 137
      .jmp 139,   -- 138
      .jmp 140,   -- 139
      .jmp 142,   -- 140
      .assign "er" (.sym "ERR(ENOENT)" 1),   -- 141
      .jmp 143,   -- 142
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 143
      .br (.ne (.var "x2") (.sym "NULL" 0)) 156,   -- 144
      .xchg "_" (Ref.at "estate" (.var "e")) (.lit 0),   -- 145
      .load "ov" (Ref.at "vcnt" (.var "x2")),   -- 146
      .cas "sn" (Ref.at "vcnt" (.var "x2")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 147
      .br (.ne (.var "sn") (.var "ov")) 152,   -- 148
      .assign "ov" (.var "sn"),   -- 149
      .cas "sn" (Ref.at "vcnt" (.var "x2")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 150
      .jmp 148,   -- 151
      .br (.eq (.var "ov") (.lit 1)) 155,   -- 152
      .prim "vnode_release(x2)",   -- 153
      .jmp 155,   -- 154
      .jmp 159,   -- 155
      .br (.ne (.var "er") (.lit 0)) 159,   -- 156
      .xchg "_" (Ref.at "estate" (.var "e")) (.lit 0),   -- 157
      .jmp 159,   -- 158
      .jmp 160,   -- 159
      .jmp 161,   -- 160
      .jmp 376,   -- 161
      .br (.eq (.var "op") (.lit 6)) 241,   -- 162
      .choose "nm" (.lit 2),   -- 163
      .assign "d" (.var "hd"),   -- 164
      .choose "wd" (.lit 2),   -- 165
      .assign "er" (.lit 0),   -- 166
      .assign "l" (.lit 0),   -- 167
      .assign "me" .cpu,   -- 168
      .load "self" (Ref.at "current" (.var "me")),   -- 169
      .br .tt 176,   -- 170
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 171
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 175,   -- 172
      .jmp 176,   -- 173
      .jmp 175,   -- 174
      .jmp 170,   -- 175
      .assign "nd" (.sym "NULL" 0),   -- 176
      .assign "prev" (.sym "NULL" 0),   -- 177
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 178
      .br (.and (.and (.ne (.var "cur") (.sym "NULL" 0)) (.eq (.var "nd") (.sym "NULL" 0))) (.eq (.var "er") (.lit 0))) 224,   -- 179
      .load "k" (Ref.at "ename" (.var "cur")),   -- 180
      .br (.eq (.var "k") (.var "nm")) 184,   -- 181
      .assign "ok" (.lit 1),   -- 182
      .jmp 185,   -- 183
      .assign "ok" (.lit 0),   -- 184
      .br (.ne (.var "ok") (.lit 0)) 221,   -- 185
      .load "vx" (Ref.at "enode" (.var "cur")),   -- 186
      .load "ds" (Ref.at "dstate" (.var "vx")),   -- 187
      .br (.eq (.var "wd") (.lit 0)) 193,   -- 188
      .br (.ne (.var "ds") (.lit 0)) 192,   -- 189
      .assign "er" (.sym "ERR(EISDIR)" 1),   -- 190
      .jmp 192,   -- 191
      .jmp 200,   -- 192
      .br (.ne (.var "ds") (.sym "TMPFS_LIVE" 1)) 196,   -- 193
      .assign "er" (.sym "ERR(ENOTDIR)" 2),   -- 194
      .jmp 200,   -- 195
      .load "nx" (Ref.at "dhead" (.var "vx")),   -- 196
      .br (.ne (.var "nx") (.sym "NULL" 0)) 200,   -- 197
      .assign "er" (.sym "ERR(ENOTEMPTY)" 3),   -- 198
      .jmp 200,   -- 199
      .br (.eq (.var "er") (.lit 0)) 220,   -- 200
      .load "nx" (Ref.at "enext" (.var "cur")),   -- 201
      .br (.eq (.var "prev") (.sym "NULL" 0)) 205,   -- 202
      .xchg "_" (Ref.at "dhead" (.var "d")) (.var "nx"),   -- 203
      .jmp 206,   -- 204
      .xchg "_" (Ref.at "enext" (.var "prev")) (.var "nx"),   -- 205
      .xchg "nd" (Ref.at "enode" (.var "cur")) (.sym "NULL" 0),   -- 206
      .load "c" (Ref.at "nlink" (.var "nd")),   -- 207
      .xchg "_" (Ref.at "nlink" (.var "nd")) (.sub (.var "c") (.lit 1)),   -- 208
      .br (.ne (.var "wd") (.lit 0)) 219,   -- 209
      .load "p" (Ref.at "parent" (.var "nd")),   -- 210
      .xchg "_" (Ref.at "dstate" (.var "nd")) (.sym "TMPFS_DEAD" 2),   -- 211
      .load "c" (Ref.at "nlink" (.var "nd")),   -- 212
      .xchg "_" (Ref.at "nlink" (.var "nd")) (.sub (.var "c") (.lit 1)),   -- 213
      .br (.ne (.var "p") (.sym "NULL" 0)) 218,   -- 214
      .load "c" (Ref.at "nlink" (.var "p")),   -- 215
      .xchg "_" (Ref.at "nlink" (.var "p")) (.sub (.var "c") (.lit 1)),   -- 216
      .jmp 218,   -- 217
      .jmp 219,   -- 218
      .jmp 220,   -- 219
      .jmp 223,   -- 220
      .assign "prev" (.var "cur"),   -- 221
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 222
      .jmp 179,   -- 223
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 224
      .br (.ne (.var "nd") (.sym "NULL" 0)) 236,   -- 225
      .load "ov" (Ref.at "vcnt" (.var "nd")),   -- 226
      .cas "sn" (Ref.at "vcnt" (.var "nd")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 227
      .br (.ne (.var "sn") (.var "ov")) 232,   -- 228
      .assign "ov" (.var "sn"),   -- 229
      .cas "sn" (Ref.at "vcnt" (.var "nd")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 230
      .jmp 228,   -- 231
      .br (.eq (.var "ov") (.lit 1)) 235,   -- 232
      .prim "vnode_release(nd)",   -- 233
      .jmp 235,   -- 234
      .jmp 237,   -- 235
      .assign "cur" (.sym "NULL" 0),   -- 236
      .br (.ne (.var "cur") (.sym "NULL" 0)) 240,   -- 237
      .xchg "_" (Ref.at "estate" (.var "cur")) (.lit 0),   -- 238
      .jmp 240,   -- 239
      .jmp 376,   -- 240
      .br (.eq (.var "op") (.lit 7)) 269,   -- 241
      .choose "pos" (.lit 8),   -- 242
      .assign "d" (.var "hd"),   -- 243
      .assign "l" (.lit 0),   -- 244
      .assign "me" .cpu,   -- 245
      .load "self" (Ref.at "current" (.var "me")),   -- 246
      .br .tt 253,   -- 247
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 248
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 252,   -- 249
      .jmp 253,   -- 250
      .jmp 252,   -- 251
      .jmp 247,   -- 252
      .assign "best" (.sym "NULL" 0),   -- 253
      .assign "bc" (.lit 0),   -- 254
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 255
      .br (.ne (.var "cur") (.sym "NULL" 0)) 264,   -- 256
      .load "c" (Ref.at "ecookie" (.var "cur")),   -- 257
      .br (.and (.lt (.var "c") (.var "pos")) (.lt (.var "bc") (.var "c"))) 262,   -- 258
      .assign "best" (.var "cur"),   -- 259
      .assign "bc" (.var "c"),   -- 260
      .jmp 262,   -- 261
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 262
      .jmp 256,   -- 263
      .br (.ne (.var "best") (.sym "NULL" 0)) 267,   -- 264
      .prim "tmpfs_ent_out",   -- 265
      .jmp 267,   -- 266
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 267
      .jmp 376,   -- 268
      .br (.eq (.var "op") (.lit 8)) 275,   -- 269
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hd") (.lit 0))) 274,   -- 270
      .assign "hd" (.var "hv"),   -- 271
      .assign "hv" (.lit 0),   -- 272
      .jmp 274,   -- 273
      .jmp 376,   -- 274
      .br (.eq (.var "op") (.lit 9)) 290,   -- 275
      .br (.ne (.var "hd") (.lit 0)) 289,   -- 276
      .assign "x" (.var "hd"),   -- 277
      .assign "hd" (.lit 0),   -- 278
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 279
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 280
      .br (.ne (.var "sn") (.var "ov")) 285,   -- 281
      .assign "ov" (.var "sn"),   -- 282
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 283
      .jmp 281,   -- 284
      .br (.eq (.var "ov") (.lit 1)) 288,   -- 285
      .prim "vnode_release(x)",   -- 286
      .jmp 288,   -- 287
      .jmp 289,   -- 288
      .jmp 376,   -- 289
      .br (.eq (.var "op") (.lit 10)) 315,   -- 290
      .br (.and (.ne (.var "hv") (.lit 0)) (.lt (.var "hv") (.lit 4))) 314,   -- 291
      .assign "x" (.var "hv"),   -- 292
      .assign "l" (.lit 0),   -- 293
      .assign "me" .cpu,   -- 294
      .load "self" (Ref.at "current" (.var "me")),   -- 295
      .br .tt 302,   -- 296
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 297
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 301,   -- 298
      .jmp 302,   -- 299
      .jmp 301,   -- 300
      .jmp 296,   -- 301
      .load "ds" (Ref.at "dstate" (.var "x")),   -- 302
      .br (.eq (.var "ds") (.lit 0)) 312,   -- 303
      .load "c" (Ref.at "nlink" (.var "x")),   -- 304
      .xchg "_" (Ref.at "nlink" (.var "x")) (.add (.var "c") (.lit 1)),   -- 305
      .xchg "_" (Ref.at "dstate" (.var "x")) (.sym "TMPFS_LIVE" 1),   -- 306
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 307
      .load "c" (Ref.at "nlink" (.var "x")),   -- 308
      .xchg "_" (Ref.at "nlink" (.var "x")) (.add (.var "c") (.lit 1)),   -- 309
      .xchg "_" (Ref.at "parent" (.var "x")) (.var "x"),   -- 310
      .jmp 312,   -- 311
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 312
      .jmp 314,   -- 313
      .jmp 376,   -- 314
      .br (.eq (.var "op") (.lit 11)) 345,   -- 315
      .br (.and (.ne (.var "hv") (.lit 0)) (.lt (.var "hv") (.lit 4))) 344,   -- 316
      .assign "x" (.var "hv"),   -- 317
      .assign "l" (.lit 0),   -- 318
      .assign "me" .cpu,   -- 319
      .load "self" (Ref.at "current" (.var "me")),   -- 320
      .br .tt 327,   -- 321
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 322
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 326,   -- 323
      .jmp 327,   -- 324
      .jmp 326,   -- 325
      .jmp 321,   -- 326
      .load "p" (Ref.at "parent" (.var "x")),   -- 327
      .br (.ne (.var "p") (.sym "NULL" 0)) 331,   -- 328
      .fetchAdd "_" (Ref.at "vcnt" (.var "p")) (.lit 1),   -- 329
      .jmp 331,   -- 330
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 331
      .br (.ne (.var "p") (.sym "NULL" 0)) 343,   -- 332
      .load "ov" (Ref.at "vcnt" (.var "p")),   -- 333
      .cas "sn" (Ref.at "vcnt" (.var "p")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 334
      .br (.ne (.var "sn") (.var "ov")) 339,   -- 335
      .assign "ov" (.var "sn"),   -- 336
      .cas "sn" (Ref.at "vcnt" (.var "p")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 337
      .jmp 335,   -- 338
      .br (.eq (.var "ov") (.lit 1)) 342,   -- 339
      .prim "vnode_release(p)",   -- 340
      .jmp 342,   -- 341
      .jmp 343,   -- 342
      .jmp 344,   -- 343
      .jmp 376,   -- 344
      .choose "x" (.lit 4),   -- 345
      .br (.ne (.var "x") (.lit 0)) 376,   -- 346
      .assign "l" (.lit 0),   -- 347
      .assign "me" .cpu,   -- 348
      .load "self" (Ref.at "current" (.var "me")),   -- 349
      .br .tt 356,   -- 350
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 351
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 355,   -- 352
      .jmp 356,   -- 353
      .jmp 355,   -- 354
      .jmp 350,   -- 355
      .assign "p" (.sym "NULL" 0),   -- 356
      .load "ds" (Ref.at "dstate" (.var "x")),   -- 357
      .load "k" (Ref.at "vcnt" (.var "x")),   -- 358
      .br (.and (.eq (.var "ds") (.sym "TMPFS_DEAD" 2)) (.eq (.var "k") (.lit 0))) 363,   -- 359
      .xchg "p" (Ref.at "parent" (.var "x")) (.sym "NULL" 0),   -- 360
      .xchg "_" (Ref.at "dstate" (.var "x")) (.lit 0),   -- 361
      .jmp 363,   -- 362
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 363
      .br (.ne (.var "p") (.sym "NULL" 0)) 375,   -- 364
      .load "ov" (Ref.at "vcnt" (.var "p")),   -- 365
      .cas "sn" (Ref.at "vcnt" (.var "p")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 366
      .br (.ne (.var "sn") (.var "ov")) 371,   -- 367
      .assign "ov" (.var "sn"),   -- 368
      .cas "sn" (Ref.at "vcnt" (.var "p")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 369
      .jmp 367,   -- 370
      .br (.eq (.var "ov") (.lit 1)) 374,   -- 371
      .prim "vnode_release(p)",   -- 372
      .jmp 374,   -- 373
      .jmp 375,   -- 374
      .jmp 376,   -- 375
      .jmp 2   -- 376
    ] := by
  decide

end Files.TmpfsDir
