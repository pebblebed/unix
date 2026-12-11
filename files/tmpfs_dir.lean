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

`x2 = tmpfs_dir_insert(tf, d, e, x, kd, nw, name, len, err)`: with no
record of that name in the live directory `d` and either `nw` not 0
(the caller's node is new) or `x`'s link count not 0, the caller's
blank record `e` becomes the name's, naming `x`, the answer is NULL
and `*err` 0; with `kd` not 0 and `x` no directory yet, `x` is made a
live directory whose parent is `d` in the same section. With a record
of the name, nothing changes, `e` is still the caller's and the
answer is the node that record names, with a reference for the
caller. With none and either `d` not a live directory or `nw` 0 and
`x`'s link count 0, nothing changes, the answer is NULL and `*err` is
ERR(ENOENT). The caller holds `d` and `x`.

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

/-- `x2 = tmpfs_dir_insert(tf, d, e, x, kd, nw, name, len, err)`. -/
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
          .load "nl" (nlinkOf (v "x")),
          .ite (.or (.ne (v "nw") (.lit 0)) (.ne (v "nl") (.lit 0)))
            (seqs [
              nameSet,
              .load "c" (dnextcOf (v "d")),
              .xchg "_" (dnextcOf (v "d")) (.add (v "c") (.lit 1)),
              .xchg "_" (ecookieOf (v "e")) (v "c"),
              vnodeGet "x",
              .xchg "_" (nlinkOf (v "x")) (.add (v "nl") (.lit 1)),
              .xchg "_" (enodeOf (v "e")) (v "x"),
              .load "nx" (dheadOf (v "d")),
              .xchg "_" (enextOf (v "e")) (v "nx"),
              .xchg "_" (dheadOf (v "d")) (v "e"),
              .ite (.ne (v "kd") (.lit 0))
                (seqs [.load "ds" (dstateOf (v "x")),
                       .ite (.eq (v "ds") (.lit 0)) (dirLink "d" "x") .skip])
                .skip])
            (.assign "er" (.sym "ERR(ENOENT)" 1))])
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
                    .choose "nw" (.lit 2),
                    .call "x2 = tmpfs_dir_insert(tf, d, e, x, kd, nw, name, len, err)" (insertS acq rel),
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
      .br .tt 381,   -- 2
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
      .jmp 380,   -- 14
      .br (.eq (.var "op") (.lit 1)) 22,   -- 15
      .br (.ne (.var "hv") (.lit 0)) 21,   -- 16
      .assign "x" (.var "hv"),   -- 17
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 18
      .fetchAdd "_" (Ref.at "ext" (.var "x")) (.lit 1),   -- 19
      .jmp 21,   -- 20
      .jmp 380,   -- 21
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
      .jmp 380,   -- 33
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
      .jmp 380,   -- 48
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
      .jmp 380,   -- 79
      .br (.eq (.var "op") (.lit 5)) 166,   -- 80
      .br (.and (.ne (.var "hv") (.lit 0)) (.lt (.var "hv") (.lit 4))) 165,   -- 81
      .choose "e" (.lit 3),   -- 82
      .assign "e" (.add (.var "e") (.lit 1)),   -- 83
      .cas "ok" (Ref.at "estate" (.var "e")) (.lit 0) (.lit 1),   -- 84
      .br (.eq (.var "ok") (.lit 0)) 164,   -- 85
      .choose "nm" (.lit 2),   -- 86
      .assign "d" (.var "hd"),   -- 87
      .assign "x" (.var "hv"),   -- 88
      .choose "kd" (.lit 2),   -- 89
      .choose "nw" (.lit 2),   -- 90
      .assign "er" (.lit 0),   -- 91
      .assign "l" (.lit 0),   -- 92
      .assign "me" .cpu,   -- 93
      .load "self" (Ref.at "current" (.var "me")),   -- 94
      .br .tt 101,   -- 95
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 96
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 100,   -- 97
      .jmp 101,   -- 98
      .jmp 100,   -- 99
      .jmp 95,   -- 100
      .assign "x2" (.sym "NULL" 0),   -- 101
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 102
      .br (.and (.ne (.var "cur") (.sym "NULL" 0)) (.eq (.var "x2") (.sym "NULL" 0))) 115,   -- 103
      .load "k" (Ref.at "ename" (.var "cur")),   -- 104
      .br (.eq (.var "k") (.var "nm")) 108,   -- 105
      .assign "ok" (.lit 1),   -- 106
      .jmp 109,   -- 107
      .assign "ok" (.lit 0),   -- 108
      .br (.ne (.var "ok") (.lit 0)) 113,   -- 109
      .load "x2" (Ref.at "enode" (.var "cur")),   -- 110
      .fetchAdd "_" (Ref.at "vcnt" (.var "x2")) (.lit 1),   -- 111
      .jmp 114,   -- 112
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 113
      .jmp 103,   -- 114
      .br (.eq (.var "x2") (.sym "NULL" 0)) 147,   -- 115
      .load "ds" (Ref.at "dstate" (.var "d")),   -- 116
      .br (.eq (.var "ds") (.sym "TMPFS_LIVE" 1)) 145,   -- 117
      .load "nl" (Ref.at "nlink" (.var "x")),   -- 118
      .br (.or (.ne (.var "nw") (.lit 0)) (.ne (.var "nl") (.lit 0))) 143,   -- 119
      .xchg "_" (Ref.at "ename" (.var "e")) (.var "nm"),   -- 120
      .load "c" (Ref.at "dnextc" (.var "d")),   -- 121
      .xchg "_" (Ref.at "dnextc" (.var "d")) (.add (.var "c") (.lit 1)),   -- 122
      .xchg "_" (Ref.at "ecookie" (.var "e")) (.var "c"),   -- 123
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 124
      .xchg "_" (Ref.at "nlink" (.var "x")) (.add (.var "nl") (.lit 1)),   -- 125
      .xchg "_" (Ref.at "enode" (.var "e")) (.var "x"),   -- 126
      .load "nx" (Ref.at "dhead" (.var "d")),   -- 127
      .xchg "_" (Ref.at "enext" (.var "e")) (.var "nx"),   -- 128
      .xchg "_" (Ref.at "dhead" (.var "d")) (.var "e"),   -- 129
      .br (.ne (.var "kd") (.lit 0)) 142,   -- 130
      .load "ds" (Ref.at "dstate" (.var "x")),   -- 131
      .br (.eq (.var "ds") (.lit 0)) 141,   -- 132
      .load "c" (Ref.at "nlink" (.var "x")),   -- 133
      .xchg "_" (Ref.at "nlink" (.var "x")) (.add (.var "c") (.lit 1)),   -- 134
      .xchg "_" (Ref.at "dstate" (.var "x")) (.sym "TMPFS_LIVE" 1),   -- 135
      .fetchAdd "_" (Ref.at "vcnt" (.var "d")) (.lit 1),   -- 136
      .load "c" (Ref.at "nlink" (.var "d")),   -- 137
      .xchg "_" (Ref.at "nlink" (.var "d")) (.add (.var "c") (.lit 1)),   -- 138
      .xchg "_" (Ref.at "parent" (.var "x")) (.var "d"),   -- 139
      .jmp 141,   -- 140
      .jmp 142,   -- 141
      .jmp 144,   -- 142
      .assign "er" (.sym "ERR(ENOENT)" 1),   -- 143
      .jmp 146,   -- 144
      .assign "er" (.sym "ERR(ENOENT)" 1),   -- 145
      .jmp 147,   -- 146
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 147
      .br (.ne (.var "x2") (.sym "NULL" 0)) 160,   -- 148
      .xchg "_" (Ref.at "estate" (.var "e")) (.lit 0),   -- 149
      .load "ov" (Ref.at "vcnt" (.var "x2")),   -- 150
      .cas "sn" (Ref.at "vcnt" (.var "x2")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 151
      .br (.ne (.var "sn") (.var "ov")) 156,   -- 152
      .assign "ov" (.var "sn"),   -- 153
      .cas "sn" (Ref.at "vcnt" (.var "x2")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 154
      .jmp 152,   -- 155
      .br (.eq (.var "ov") (.lit 1)) 159,   -- 156
      .prim "vnode_release(x2)",   -- 157
      .jmp 159,   -- 158
      .jmp 163,   -- 159
      .br (.ne (.var "er") (.lit 0)) 163,   -- 160
      .xchg "_" (Ref.at "estate" (.var "e")) (.lit 0),   -- 161
      .jmp 163,   -- 162
      .jmp 164,   -- 163
      .jmp 165,   -- 164
      .jmp 380,   -- 165
      .br (.eq (.var "op") (.lit 6)) 245,   -- 166
      .choose "nm" (.lit 2),   -- 167
      .assign "d" (.var "hd"),   -- 168
      .choose "wd" (.lit 2),   -- 169
      .assign "er" (.lit 0),   -- 170
      .assign "l" (.lit 0),   -- 171
      .assign "me" .cpu,   -- 172
      .load "self" (Ref.at "current" (.var "me")),   -- 173
      .br .tt 180,   -- 174
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 175
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 179,   -- 176
      .jmp 180,   -- 177
      .jmp 179,   -- 178
      .jmp 174,   -- 179
      .assign "nd" (.sym "NULL" 0),   -- 180
      .assign "prev" (.sym "NULL" 0),   -- 181
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 182
      .br (.and (.and (.ne (.var "cur") (.sym "NULL" 0)) (.eq (.var "nd") (.sym "NULL" 0))) (.eq (.var "er") (.lit 0))) 228,   -- 183
      .load "k" (Ref.at "ename" (.var "cur")),   -- 184
      .br (.eq (.var "k") (.var "nm")) 188,   -- 185
      .assign "ok" (.lit 1),   -- 186
      .jmp 189,   -- 187
      .assign "ok" (.lit 0),   -- 188
      .br (.ne (.var "ok") (.lit 0)) 225,   -- 189
      .load "vx" (Ref.at "enode" (.var "cur")),   -- 190
      .load "ds" (Ref.at "dstate" (.var "vx")),   -- 191
      .br (.eq (.var "wd") (.lit 0)) 197,   -- 192
      .br (.ne (.var "ds") (.lit 0)) 196,   -- 193
      .assign "er" (.sym "ERR(EISDIR)" 1),   -- 194
      .jmp 196,   -- 195
      .jmp 204,   -- 196
      .br (.ne (.var "ds") (.sym "TMPFS_LIVE" 1)) 200,   -- 197
      .assign "er" (.sym "ERR(ENOTDIR)" 2),   -- 198
      .jmp 204,   -- 199
      .load "nx" (Ref.at "dhead" (.var "vx")),   -- 200
      .br (.ne (.var "nx") (.sym "NULL" 0)) 204,   -- 201
      .assign "er" (.sym "ERR(ENOTEMPTY)" 3),   -- 202
      .jmp 204,   -- 203
      .br (.eq (.var "er") (.lit 0)) 224,   -- 204
      .load "nx" (Ref.at "enext" (.var "cur")),   -- 205
      .br (.eq (.var "prev") (.sym "NULL" 0)) 209,   -- 206
      .xchg "_" (Ref.at "dhead" (.var "d")) (.var "nx"),   -- 207
      .jmp 210,   -- 208
      .xchg "_" (Ref.at "enext" (.var "prev")) (.var "nx"),   -- 209
      .xchg "nd" (Ref.at "enode" (.var "cur")) (.sym "NULL" 0),   -- 210
      .load "c" (Ref.at "nlink" (.var "nd")),   -- 211
      .xchg "_" (Ref.at "nlink" (.var "nd")) (.sub (.var "c") (.lit 1)),   -- 212
      .br (.ne (.var "wd") (.lit 0)) 223,   -- 213
      .load "p" (Ref.at "parent" (.var "nd")),   -- 214
      .xchg "_" (Ref.at "dstate" (.var "nd")) (.sym "TMPFS_DEAD" 2),   -- 215
      .load "c" (Ref.at "nlink" (.var "nd")),   -- 216
      .xchg "_" (Ref.at "nlink" (.var "nd")) (.sub (.var "c") (.lit 1)),   -- 217
      .br (.ne (.var "p") (.sym "NULL" 0)) 222,   -- 218
      .load "c" (Ref.at "nlink" (.var "p")),   -- 219
      .xchg "_" (Ref.at "nlink" (.var "p")) (.sub (.var "c") (.lit 1)),   -- 220
      .jmp 222,   -- 221
      .jmp 223,   -- 222
      .jmp 224,   -- 223
      .jmp 227,   -- 224
      .assign "prev" (.var "cur"),   -- 225
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 226
      .jmp 183,   -- 227
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 228
      .br (.ne (.var "nd") (.sym "NULL" 0)) 240,   -- 229
      .load "ov" (Ref.at "vcnt" (.var "nd")),   -- 230
      .cas "sn" (Ref.at "vcnt" (.var "nd")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 231
      .br (.ne (.var "sn") (.var "ov")) 236,   -- 232
      .assign "ov" (.var "sn"),   -- 233
      .cas "sn" (Ref.at "vcnt" (.var "nd")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 234
      .jmp 232,   -- 235
      .br (.eq (.var "ov") (.lit 1)) 239,   -- 236
      .prim "vnode_release(nd)",   -- 237
      .jmp 239,   -- 238
      .jmp 241,   -- 239
      .assign "cur" (.sym "NULL" 0),   -- 240
      .br (.ne (.var "cur") (.sym "NULL" 0)) 244,   -- 241
      .xchg "_" (Ref.at "estate" (.var "cur")) (.lit 0),   -- 242
      .jmp 244,   -- 243
      .jmp 380,   -- 244
      .br (.eq (.var "op") (.lit 7)) 273,   -- 245
      .choose "pos" (.lit 8),   -- 246
      .assign "d" (.var "hd"),   -- 247
      .assign "l" (.lit 0),   -- 248
      .assign "me" .cpu,   -- 249
      .load "self" (Ref.at "current" (.var "me")),   -- 250
      .br .tt 257,   -- 251
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 252
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 256,   -- 253
      .jmp 257,   -- 254
      .jmp 256,   -- 255
      .jmp 251,   -- 256
      .assign "best" (.sym "NULL" 0),   -- 257
      .assign "bc" (.lit 0),   -- 258
      .load "cur" (Ref.at "dhead" (.var "d")),   -- 259
      .br (.ne (.var "cur") (.sym "NULL" 0)) 268,   -- 260
      .load "c" (Ref.at "ecookie" (.var "cur")),   -- 261
      .br (.and (.lt (.var "c") (.var "pos")) (.lt (.var "bc") (.var "c"))) 266,   -- 262
      .assign "best" (.var "cur"),   -- 263
      .assign "bc" (.var "c"),   -- 264
      .jmp 266,   -- 265
      .load "cur" (Ref.at "enext" (.var "cur")),   -- 266
      .jmp 260,   -- 267
      .br (.ne (.var "best") (.sym "NULL" 0)) 271,   -- 268
      .prim "tmpfs_ent_out",   -- 269
      .jmp 271,   -- 270
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 271
      .jmp 380,   -- 272
      .br (.eq (.var "op") (.lit 8)) 279,   -- 273
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hd") (.lit 0))) 278,   -- 274
      .assign "hd" (.var "hv"),   -- 275
      .assign "hv" (.lit 0),   -- 276
      .jmp 278,   -- 277
      .jmp 380,   -- 278
      .br (.eq (.var "op") (.lit 9)) 294,   -- 279
      .br (.ne (.var "hd") (.lit 0)) 293,   -- 280
      .assign "x" (.var "hd"),   -- 281
      .assign "hd" (.lit 0),   -- 282
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 283
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 284
      .br (.ne (.var "sn") (.var "ov")) 289,   -- 285
      .assign "ov" (.var "sn"),   -- 286
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 287
      .jmp 285,   -- 288
      .br (.eq (.var "ov") (.lit 1)) 292,   -- 289
      .prim "vnode_release(x)",   -- 290
      .jmp 292,   -- 291
      .jmp 293,   -- 292
      .jmp 380,   -- 293
      .br (.eq (.var "op") (.lit 10)) 319,   -- 294
      .br (.and (.ne (.var "hv") (.lit 0)) (.lt (.var "hv") (.lit 4))) 318,   -- 295
      .assign "x" (.var "hv"),   -- 296
      .assign "l" (.lit 0),   -- 297
      .assign "me" .cpu,   -- 298
      .load "self" (Ref.at "current" (.var "me")),   -- 299
      .br .tt 306,   -- 300
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 301
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 305,   -- 302
      .jmp 306,   -- 303
      .jmp 305,   -- 304
      .jmp 300,   -- 305
      .load "ds" (Ref.at "dstate" (.var "x")),   -- 306
      .br (.eq (.var "ds") (.lit 0)) 316,   -- 307
      .load "c" (Ref.at "nlink" (.var "x")),   -- 308
      .xchg "_" (Ref.at "nlink" (.var "x")) (.add (.var "c") (.lit 1)),   -- 309
      .xchg "_" (Ref.at "dstate" (.var "x")) (.sym "TMPFS_LIVE" 1),   -- 310
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 311
      .load "c" (Ref.at "nlink" (.var "x")),   -- 312
      .xchg "_" (Ref.at "nlink" (.var "x")) (.add (.var "c") (.lit 1)),   -- 313
      .xchg "_" (Ref.at "parent" (.var "x")) (.var "x"),   -- 314
      .jmp 316,   -- 315
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 316
      .jmp 318,   -- 317
      .jmp 380,   -- 318
      .br (.eq (.var "op") (.lit 11)) 349,   -- 319
      .br (.and (.ne (.var "hv") (.lit 0)) (.lt (.var "hv") (.lit 4))) 348,   -- 320
      .assign "x" (.var "hv"),   -- 321
      .assign "l" (.lit 0),   -- 322
      .assign "me" .cpu,   -- 323
      .load "self" (Ref.at "current" (.var "me")),   -- 324
      .br .tt 331,   -- 325
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 326
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 330,   -- 327
      .jmp 331,   -- 328
      .jmp 330,   -- 329
      .jmp 325,   -- 330
      .load "p" (Ref.at "parent" (.var "x")),   -- 331
      .br (.ne (.var "p") (.sym "NULL" 0)) 335,   -- 332
      .fetchAdd "_" (Ref.at "vcnt" (.var "p")) (.lit 1),   -- 333
      .jmp 335,   -- 334
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 335
      .br (.ne (.var "p") (.sym "NULL" 0)) 347,   -- 336
      .load "ov" (Ref.at "vcnt" (.var "p")),   -- 337
      .cas "sn" (Ref.at "vcnt" (.var "p")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 338
      .br (.ne (.var "sn") (.var "ov")) 343,   -- 339
      .assign "ov" (.var "sn"),   -- 340
      .cas "sn" (Ref.at "vcnt" (.var "p")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 341
      .jmp 339,   -- 342
      .br (.eq (.var "ov") (.lit 1)) 346,   -- 343
      .prim "vnode_release(p)",   -- 344
      .jmp 346,   -- 345
      .jmp 347,   -- 346
      .jmp 348,   -- 347
      .jmp 380,   -- 348
      .choose "x" (.lit 4),   -- 349
      .br (.ne (.var "x") (.lit 0)) 380,   -- 350
      .assign "l" (.lit 0),   -- 351
      .assign "me" .cpu,   -- 352
      .load "self" (Ref.at "current" (.var "me")),   -- 353
      .br .tt 360,   -- 354
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 355
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 359,   -- 356
      .jmp 360,   -- 357
      .jmp 359,   -- 358
      .jmp 354,   -- 359
      .assign "p" (.sym "NULL" 0),   -- 360
      .load "ds" (Ref.at "dstate" (.var "x")),   -- 361
      .load "k" (Ref.at "vcnt" (.var "x")),   -- 362
      .br (.and (.eq (.var "ds") (.sym "TMPFS_DEAD" 2)) (.eq (.var "k") (.lit 0))) 367,   -- 363
      .xchg "p" (Ref.at "parent" (.var "x")) (.sym "NULL" 0),   -- 364
      .xchg "_" (Ref.at "dstate" (.var "x")) (.lit 0),   -- 365
      .jmp 367,   -- 366
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 367
      .br (.ne (.var "p") (.sym "NULL" 0)) 379,   -- 368
      .load "ov" (Ref.at "vcnt" (.var "p")),   -- 369
      .cas "sn" (Ref.at "vcnt" (.var "p")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 370
      .br (.ne (.var "sn") (.var "ov")) 375,   -- 371
      .assign "ov" (.var "sn"),   -- 372
      .cas "sn" (Ref.at "vcnt" (.var "p")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 373
      .jmp 371,   -- 374
      .br (.eq (.var "ov") (.lit 1)) 378,   -- 375
      .prim "vnode_release(p)",   -- 376
      .jmp 378,   -- 377
      .jmp 379,   -- 378
      .jmp 380,   -- 379
      .jmp 2   -- 380
    ] := by
  decide

end Files.TmpfsDir
