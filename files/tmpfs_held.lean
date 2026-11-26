-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Count
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/tmpfs_held.lean

The lifetime of the vnode a tmpfs hands to the rest of the kernel
(files/INVARIANTS.md, "A tmpfs's busy answer is a count"; PLAN.md,
x-tmpfs-busy and x-tmpfs-held-emit): the program, emitted as
files/tmpfs_held.c by files/tmpfs_held_gen.lean.

There are two nodes here, as for a filesystem on a disk. The storage
node is the tmpfs's own record: it happens to reside in memory and
has a vnode's layout (`n->own`), and its count (`ocnt`) is the
filesystem's own references: a record's (a name), a parent word's,
a unit for each time the node is in use, and the references in a
hand inside an operation. The vnode (`n->v`) is the ordinary
in-memory vnode of a file in active use, the only one the rest of
the kernel is ever handed: its count (`vcnt`) is the emitted
vnode_get's and vnode_put's, and it is in use while that count is
not zero. The mount's `held` counts the nodes in use.

    tmpfs_hand_out(tf, n)      a reference to the storage node,
                               which the caller holds, becomes one
                               to its vnode. Where the vnode is in
                               use, one is added to a count that is
                               not zero by compare-and-swap, with no
                               lock, and the storage reference is
                               put. Where it is not, under the name
                               lock: the count read again, `held`
                               one more, the count exchanged for 1;
                               the storage reference stays, the
                               use's unit.
    tmpfs_held_release(tf, n)  what the vnode's put calls at zero:
                               the unit put, which may free the
                               storage node, and then `held` one
                               fewer, its last touch of the mount.
    tmpfs_held_busy(tf)        under the name lock, `held` and then
                               the root vnode's count: not busy
                               exactly if they are 1 and 2 (the
                               mount's reference and the caller's).

What the module calls and does not emit: `vnode_put` of the storage
node's vnode-shaped record (files/vnode.c's, emitted from
files/vnode.lean: the body here is its statement with the locals
renamed `oo` and `so`, the model having one namespace a CPU where C
has scopes), whose release at zero is files/tmpfs.c's tmpfs_release,
trusted: in the model it reads the vnode's count (its panic) and
gives the record back (`nlive`). The name lock is the adaptive lock
through its specification (concurrency/adaptive_spec.lean): lock 0;
the mount lock of the test is lock 1.

The model's words: per node (1..NV; the root is 1) `vcnt`, `ocnt`,
`nlive` (the allocator's view: 1 while allocated) and `names` (the
storage node's records and parent words: files/tmpfs_dir.lean's,
whose program is proved there and is a counter here); `held`; and
`mst`, the mount: 0 none, SETUP being made, ON published, OFF
unpublished and being torn down.

## The test: the callers

files/tmpfs.c's operations, files/vfs.c's mount and unmount and the
emitted files/vnode.c and files/mtabd.c are not emitted from this;
what the test does is what the proof assumes of them, and
files/INVARIANTS.md lists it as what they must keep. A CPU has two
hands for references to vnodes (`hd`, and `hv`), and is inside the
mount exactly while `hd` is not 0: the rest of the kernel calls an
operation of a vnode only across a reference to a vnode of the mount.

* Outside (`hd` 0): it makes the mount, if there is none
  (tmpfs_mount: the root's storage node with its maker's reference
  and its parent word's, `held` 1, the root vnode's count 1, with no
  lock, nothing reaching the mount yet; then the record published,
  or refused, and then vfs_mount puts the reference and unmounts);
  or crosses in (a walk's mount_root_get: under the mount lock, a
  reference to the root's vnode if the mount is published).
* Inside: a lookup (in one section of the name lock, a name's
  storage node with a reference: tmpfs_dir_lookup or
  tmpfs_dir_parent; then the hand-out); a create (a storage node
  from the allocator with its maker's reference, node_new; then
  either a name for it, tmpfs_dir_insert's reference and record in
  one section, and the hand-out, or nothing made and the reference
  put); a link (one more name for the vnode in the hand); an unlink
  (a name taken off in a section, its reference put after it:
  tmpfs_unlinked; never the root's parent word); a duplicate
  (vnode_get of a vnode in the hand); a put of either hand
  (vnode_put, whose zero calls tmpfs_held_release); and, with the
  root in the one hand, an unmount (files/mtabd.c's mount_remove:
  under the mount lock, busy; not busy, the record unpublished and
  the mount's reference taken into the other hand).
* The unmounter (`um`), after its not-busy answer: puts the two
  references to the root and tears the mount down (tmpfs_unmount:
  `held` read, its panic; each node still allocated has its names'
  references taken off, both its counts read, its panic, and is
  freed; the mount's record freed).

A storage reference to hand out (`ho`), a vnode reference to put
(`pv`) and a storage reference to put (`po`) are dealt with once, at
the end of the round, so each of the three functions is in the
program once.

What the model does not have: directories below the root and the
records themselves (a name is a count on its node; any CPU inside
looks any name up, which is more than a walk can); the parent's put
in tmpfs_release's chain (an orphan's parent word is a name here,
taken off by an unlink); the bytes, the times and the charges;
MNT_EXPIRE's busy, whose answer nothing acts on.

Assumptions beyond the model. The semantics is sequentially
consistent; the program has no plain store (`prog_storeFree`,
files/tmpfs_held_thm.lean), so its x86-TSO runs are these. A count
does not wrap. One thread per CPU. `choose` models the callers and
the allocator; a `call`'s text names the function whose body is the
inlined statement (model/Lang.lean). The lock's real bodies have
private locals (`b`, `m`, `t`, `w` and others,
concurrency/adaptive_spec.lean), none of them a local here.
-/

set_option warningAsError true

namespace Files.TmpfsHeld
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Constants and words -/

/-- Nodes are 1..NV in the test; the root is 1. -/
def NV : Nat := 3

/-- The root (`tf->rootn`). -/
def ROOT : Expr := .sym "tf->rootn" 1
/-- The mount's states (`mst`): published, unpublished, being made. -/
def ON : Expr := .sym "MNT_ON" 1
def OFF : Expr := .sym "MNT_OFF" 2
def SETUP : Expr := .sym "MNT_SETUP" 3

/-- A vnode's count (`n->v.refs`): the references from outside the
filesystem. -/
def vcntOf (x : Expr) : Ref := Ref.at "vcnt" x
/-- A storage node's count (`n->own.refs`): the filesystem's own. -/
def ocntOf (x : Expr) : Ref := Ref.at "ocnt" x
/-- The allocator's view of a storage node: 1 while allocated. -/
def nliveOf (x : Expr) : Ref := Ref.at "nlive" x
/-- A storage node's records and parent words. -/
def namesOf (x : Expr) : Ref := Ref.at "names" x
/-- The mount's count of its nodes in use (`tf->held`). -/
def heldR : Ref := Ref.scalar "held"
/-- The mount's state. -/
def mstR : Ref := Ref.scalar "mst"

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def v (x : String) : Expr := .var x

/-! ## The program -/

/-- The name lock, lock 0 (a ghost assignment: the C names the lock
by its address). -/
def lockT (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (.lit 0))) (.call "adaptive_acquire(&tf->lock)" acq)
def unlockT (rel : Stmt) : Stmt := .call "adaptive_release(&tf->lock)" rel

/-- The mount lock, lock 1 (files/mtabd.c's; the test's). -/
def lockM (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (.lit 1))) (.call "adaptive_acquire(&mount_lock)" acq)
def unlockM (rel : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (.lit 1))) (.call "adaptive_release(&mount_lock)" rel)

/-- tmpfs_release (files/tmpfs.c, trusted), what the storage node's
count calls at zero: the vnode's count read (its panic), the record
given back. -/
def storageFree (x : String) : Stmt := seqs [
  .load "pr" (vcntOf (v x)),
  .xchg "_" (nliveOf (v x)) (.lit 0)]

/-- `vnode_put(&x->own)`: files/vnode.c's vnode_put of the storage
node's record, its body as files/vnode.lean has it, the locals
renamed. -/
def ownPut (x : String) : Stmt := .call s!"vnode_put(&{x}->own)" (seqs [
  .load "oo" (ocntOf (v x)),
  .cas "so" (ocntOf (v x)) (v "oo") (.sub (v "oo") (.lit 1)),
  .«while» (.ne (v "so") (v "oo"))
    (.seq (.assign "oo" (v "so")) (.cas "so" (ocntOf (v x)) (v "oo") (.sub (v "oo") (.lit 1)))),
  .ite (.eq (v "oo") (.lit 1)) (storageFree x) .skip])

/-- `tmpfs_hand_out(tf, n)`: the caller's reference to the storage
node `n` becomes one to its vnode. -/
def handOut (acq rel : Stmt) : Stmt := seqs [
  .assign "got" (.lit 0),
  .assign "lk" (.lit 0),
  .load "c" (vcntOf (v "n")),
  .«while» (.and (.eq (v "got") (.lit 0)) (.or (.ne (v "c") (.lit 0)) (.eq (v "lk") (.lit 0))))
    (.ite (.ne (v "c") (.lit 0))
      (seqs [.cas "sn" (vcntOf (v "n")) (v "c") (.add (v "c") (.lit 1)),
             .ite (.eq (v "sn") (v "c")) (.assign "got" (.lit 1)) (.assign "c" (v "sn"))])
      (seqs [lockT acq, .assign "lk" (.lit 1), .load "c" (vcntOf (v "n"))])),
  .ite (.eq (v "got") (.lit 0))
    (seqs [.fetchAdd "_" heldR (.lit 1), .xchg "_" (vcntOf (v "n")) (.lit 1)])
    .skip,
  .ite (.ne (v "lk") (.lit 0)) (unlockT rel) .skip,
  .ite (.ne (v "got") (.lit 0)) (ownPut "n") .skip]

/-- `tmpfs_held_release(tf, n)`: the vnode's count reached zero. The
unit put, then `held` one fewer. -/
def heldRelease : Stmt := seqs [
  ownPut "n",
  .load "oh" heldR,
  .cas "sh" heldR (v "oh") (.sub (v "oh") (.lit 1)),
  .«while» (.ne (v "sh") (v "oh"))
    (.seq (.assign "oh" (v "sh")) (.cas "sh" heldR (v "oh") (.sub (v "oh") (.lit 1))))]

/-- `bz = tmpfs_held_busy(tf)`: whether a node of the mount is in use
beyond the mount's reference to the root and the caller's. -/
def heldBusy (acq rel : Stmt) : Stmt := seqs [
  lockT acq,
  .load "h" heldR,
  .load "r" (vcntOf ROOT),
  unlockT rel,
  .ite (.or (.ne (v "h") (.lit 1)) (.ne (v "r") (.lit 2)))
    (.assign "bz" (.lit 1))
    (.assign "bz" (.lit 0))]

/-! ## The test: the callers -/

/-- files/vnode.c's vnode_put of the vnode in `pv`; its release at
zero is the tmpfs's (tmpfs_pub_release, which calls
tmpfs_held_release). -/
def vnodePut : Stmt := .call "vnode_put(pv)" (seqs [
  .load "ov" (vcntOf (v "pv")),
  .cas "sn" (vcntOf (v "pv")) (v "ov") (.sub (v "ov") (.lit 1)),
  .«while» (.ne (v "sn") (v "ov"))
    (.seq (.assign "ov" (v "sn")) (.cas "sn" (vcntOf (v "pv")) (v "ov") (.sub (v "ov") (.lit 1)))),
  .ite (.eq (v "ov") (.lit 1))
    (seqs [.assign "n" (v "pv"), .call "tmpfs_held_release(tf, n)" heldRelease])
    .skip])

/-- tmpfs_mount, and the record's publication or its refusal. -/
def mountS : Stmt := seqs [
  .cas "ok" mstR (.lit 0) SETUP,
  .ite (.eq (v "ok") (.lit 0))
    (seqs [
      .xchg "_" (nliveOf ROOT) (.lit 1),
      .xchg "_" (ocntOf ROOT) (.lit 1),
      .fetchAdd "_" (ocntOf ROOT) (.lit 1),
      .fetchAdd "_" (namesOf ROOT) (.lit 1),
      .xchg "_" heldR (.lit 1),
      .xchg "_" (vcntOf ROOT) (.lit 1),
      .choose "fl" (.lit 2),
      .ite (.eq (v "fl") (.lit 0))
        (.xchg "_" mstR ON)
        (seqs [.assign "hd" ROOT, .xchg "_" mstR OFF, .assign "um" (.lit 1)])])
    .skip]

/-- A walk's crossing into the mount: mount_root_get. -/
def crossS (acq rel : Stmt) : Stmt := seqs [
  lockM acq,
  .load "ms" mstR,
  .ite (.eq (v "ms") ON)
    (seqs [.fetchAdd "_" (vcntOf ROOT) (.lit 1), .assign "hd" ROOT])
    .skip,
  unlockM rel]

/-- A lookup's section: a name's storage node, with a reference. -/
def lookupS (acq rel : Stmt) : Stmt := seqs [
  .choose "x" (.lit NV),
  .assign "x" (.add (v "x") (.lit 1)),
  lockT acq,
  .load "nm" (namesOf (v "x")),
  .ite (.ne (v "nm") (.lit 0))
    (seqs [.fetchAdd "_" (ocntOf (v "x")) (.lit 1), .assign "ho" (v "x")])
    .skip,
  unlockT rel]

/-- A create: node_new, then a name for the node and its hand-out,
or nothing made. -/
def createS : Stmt := seqs [
  .choose "x" (.lit (NV + 1)),
  .ite (.ne (v "x") (.lit 0))
    (seqs [.cas "ok" (nliveOf (v "x")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0))
             (.xchg "_" (ocntOf (v "x")) (.lit 1))
             (.assign "x" (.lit 0))])
    .skip,
  .ite (.ne (v "x") (.lit 0))
    (seqs [
      .choose "fl" (.lit 2),
      .ite (.eq (v "fl") (.lit 0))
        (seqs [.assign "ins" (v "x"), .assign "ho" (v "x")])
        (.assign "po" (v "x"))])
    .skip]

/-- An unlink's section: a name taken off, its reference the
caller's to put. Never the root's parent word. -/
def unlinkS (acq rel : Stmt) : Stmt := seqs [
  .choose "x" (.lit (NV - 1)),
  .assign "x" (.add (v "x") (.lit 2)),
  lockT acq,
  .load "nm" (namesOf (v "x")),
  .ite (.ne (v "nm") (.lit 0))
    (seqs [.xchg "_" (namesOf (v "x")) (.sub (v "nm") (.lit 1)), .assign "po" (v "x")])
    .skip,
  unlockT rel]

/-- An unmount, to its answer: mount_remove. -/
def umountS (acq rel : Stmt) : Stmt := seqs [
  lockM acq,
  .load "ms" mstR,
  .ite (.eq (v "ms") ON)
    (seqs [
      .call "bz = mount_busy(m)" (heldBusy acq rel),
      .ite (.eq (v "bz") (.lit 0))
        (seqs [.xchg "_" mstR OFF, .assign "hv" ROOT, .assign "um" (.lit 1)])
        .skip])
    .skip,
  unlockM rel]

/-- tmpfs_unmount (trusted): the teardown. -/
def teardown : Stmt := seqs [
  .load "th" heldR,
  .assign "x" (.lit 1),
  .«while» (.lt (v "x") (.lit (NV + 1))) (seqs [
    .load "tl" (nliveOf (v "x")),
    .ite (.ne (v "tl") (.lit 0))
      (seqs [
        .xchg "tn" (namesOf (v "x")) (.lit 0),
        .load "to" (ocntOf (v "x")),
        .load "tv" (vcntOf (v "x")),
        .xchg "_" (ocntOf (v "x")) (.lit 0),
        .xchg "_" (nliveOf (v "x")) (.lit 0)])
      .skip,
    .assign "x" (.add (v "x") (.lit 1))]),
  .xchg "_" mstR (.lit 0)]

/-- What every CPU in the proof runs, forever (the header's list). -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (seqs [
    .choose "op" (.lit 6),
    .ite (.ne (v "um") (.lit 0))
      -- the unmounter: its two references, then the teardown
      (.ite (.ne (v "hv") (.lit 0))
        (seqs [.assign "pv" (v "hv"), .assign "hv" (.lit 0)])
        (.ite (.ne (v "hd") (.lit 0))
          (seqs [.assign "pv" (v "hd"), .assign "hd" (.lit 0)])
          (seqs [teardown, .assign "um" (.lit 0)])))
      (.ite (.eq (v "hd") (.lit 0))
        -- outside the mount
        (.ite (.eq (v "op") (.lit 0)) mountS (crossS acq rel))
        -- inside
        (.ite (.eq (v "op") (.lit 3)) (unlinkS acq rel)
        (.ite (.eq (v "op") (.lit 5))
          (seqs [.assign "pv" (v "hd"), .assign "hd" (v "hv"), .assign "hv" (.lit 0)])
        (.ite (.eq (v "hv") (.lit 0))
          (.ite (.eq (v "op") (.lit 0)) (lookupS acq rel)
          (.ite (.eq (v "op") (.lit 1)) createS
          (.ite (.eq (v "op") (.lit 2))
            (seqs [.fetchAdd "_" (vcntOf (v "hd")) (.lit 1), .assign "hv" (v "hd")])
          (.ite (.eq (v "hd") ROOT) (umountS acq rel) .skip))))
          (.ite (.eq (v "op") (.lit 0)) (.assign "ins" (v "hv"))
            (seqs [.assign "pv" (v "hv"), .assign "hv" (.lit 0)])))))),
    -- a name for the node in `ins`: tmpfs_dir_insert's section
    .ite (.ne (v "ins") (.lit 0))
      (seqs [lockT acq,
             .fetchAdd "_" (ocntOf (v "ins")) (.lit 1),
             .fetchAdd "_" (namesOf (v "ins")) (.lit 1),
             unlockT rel,
             .assign "ins" (.lit 0)])
      .skip,
    -- the round's hand-out
    .ite (.ne (v "ho") (.lit 0))
      (seqs [.assign "n" (v "ho"),
             .call "tmpfs_hand_out(tf, n)" (handOut acq rel),
             .assign "hv" (v "ho"),
             .assign "ho" (.lit 0)])
      .skip,
    -- the round's put of a vnode
    .ite (.ne (v "pv") (.lit 0))
      (seqs [vnodePut, .assign "pv" (.lit 0)])
      .skip,
    -- the round's put of a storage reference
    .ite (.ne (v "po") (.lit 0))
      (seqs [.assign "n" (v "po"), ownPut "n", .assign "po" (.lit 0)])
      .skip]))

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0
/-- The program the proof is over, the lock's specification inlined. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

variable {n : Nat}

set_option maxRecDepth 16000 in
/-- The program as a literal; the pcs are what the invariant names. -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 279,   -- 2
      .choose "op" (.lit 6),   -- 3
      .br (.ne (.var "um") (.lit 0)) 29,   -- 4
      .br (.ne (.var "hv") (.lit 0)) 9,   -- 5
      .assign "pv" (.var "hv"),   -- 6
      .assign "hv" (.lit 0),   -- 7
      .jmp 28,   -- 8
      .br (.ne (.var "hd") (.lit 0)) 13,   -- 9
      .assign "pv" (.var "hd"),   -- 10
      .assign "hd" (.lit 0),   -- 11
      .jmp 28,   -- 12
      .load "th" (Ref.scalar "held"),   -- 13
      .assign "x" (.lit 1),   -- 14
      .br (.lt (.var "x") (.lit 4)) 26,   -- 15
      .load "tl" (Ref.at "nlive" (.var "x")),   -- 16
      .br (.ne (.var "tl") (.lit 0)) 24,   -- 17
      .xchg "tn" (Ref.at "names" (.var "x")) (.lit 0),   -- 18
      .load "to" (Ref.at "ocnt" (.var "x")),   -- 19
      .load "tv" (Ref.at "vcnt" (.var "x")),   -- 20
      .xchg "_" (Ref.at "ocnt" (.var "x")) (.lit 0),   -- 21
      .xchg "_" (Ref.at "nlive" (.var "x")) (.lit 0),   -- 22
      .jmp 24,   -- 23
      .assign "x" (.add (.var "x") (.lit 1)),   -- 24
      .jmp 15,   -- 25
      .xchg "_" (Ref.scalar "mst") (.lit 0),   -- 26
      .assign "um" (.lit 0),   -- 27
      .jmp 174,   -- 28
      .br (.eq (.var "hd") (.lit 0)) 65,   -- 29
      .br (.eq (.var "op") (.lit 0)) 48,   -- 30
      .cas "ok" (Ref.scalar "mst") (.lit 0) (.sym "MNT_SETUP" 3),   -- 31
      .br (.eq (.var "ok") (.lit 0)) 47,   -- 32
      .xchg "_" (Ref.at "nlive" (.sym "tf->rootn" 1)) (.lit 1),   -- 33
      .xchg "_" (Ref.at "ocnt" (.sym "tf->rootn" 1)) (.lit 1),   -- 34
      .fetchAdd "_" (Ref.at "ocnt" (.sym "tf->rootn" 1)) (.lit 1),   -- 35
      .fetchAdd "_" (Ref.at "names" (.sym "tf->rootn" 1)) (.lit 1),   -- 36
      .xchg "_" (Ref.scalar "held") (.lit 1),   -- 37
      .xchg "_" (Ref.at "vcnt" (.sym "tf->rootn" 1)) (.lit 1),   -- 38
      .choose "fl" (.lit 2),   -- 39
      .br (.eq (.var "fl") (.lit 0)) 43,   -- 40
      .xchg "_" (Ref.scalar "mst") (.sym "MNT_ON" 1),   -- 41
      .jmp 46,   -- 42
      .assign "hd" (.sym "tf->rootn" 1),   -- 43
      .xchg "_" (Ref.scalar "mst") (.sym "MNT_OFF" 2),   -- 44
      .assign "um" (.lit 1),   -- 45
      .jmp 47,   -- 46
      .jmp 64,   -- 47
      .assign "l" (.lit 1),   -- 48
      .assign "me" .cpu,   -- 49
      .load "self" (Ref.at "current" (.var "me")),   -- 50
      .br .tt 57,   -- 51
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 52
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 56,   -- 53
      .jmp 57,   -- 54
      .jmp 56,   -- 55
      .jmp 51,   -- 56
      .load "ms" (Ref.scalar "mst"),   -- 57
      .br (.eq (.var "ms") (.sym "MNT_ON" 1)) 62,   -- 58
      .fetchAdd "_" (Ref.at "vcnt" (.sym "tf->rootn" 1)) (.lit 1),   -- 59
      .assign "hd" (.sym "tf->rootn" 1),   -- 60
      .jmp 62,   -- 61
      .assign "l" (.lit 1),   -- 62
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 63
      .jmp 174,   -- 64
      .br (.eq (.var "op") (.lit 3)) 84,   -- 65
      .choose "x" (.lit 2),   -- 66
      .assign "x" (.add (.var "x") (.lit 2)),   -- 67
      .assign "l" (.lit 0),   -- 68
      .assign "me" .cpu,   -- 69
      .load "self" (Ref.at "current" (.var "me")),   -- 70
      .br .tt 77,   -- 71
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 72
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 76,   -- 73
      .jmp 77,   -- 74
      .jmp 76,   -- 75
      .jmp 71,   -- 76
      .load "nm" (Ref.at "names" (.var "x")),   -- 77
      .br (.ne (.var "nm") (.lit 0)) 82,   -- 78
      .xchg "_" (Ref.at "names" (.var "x")) (.sub (.var "nm") (.lit 1)),   -- 79
      .assign "po" (.var "x"),   -- 80
      .jmp 82,   -- 81
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 82
      .jmp 174,   -- 83
      .br (.eq (.var "op") (.lit 5)) 89,   -- 84
      .assign "pv" (.var "hd"),   -- 85
      .assign "hd" (.var "hv"),   -- 86
      .assign "hv" (.lit 0),   -- 87
      .jmp 174,   -- 88
      .br (.eq (.var "hv") (.lit 0)) 169,   -- 89
      .br (.eq (.var "op") (.lit 0)) 109,   -- 90
      .choose "x" (.lit 3),   -- 91
      .assign "x" (.add (.var "x") (.lit 1)),   -- 92
      .assign "l" (.lit 0),   -- 93
      .assign "me" .cpu,   -- 94
      .load "self" (Ref.at "current" (.var "me")),   -- 95
      .br .tt 102,   -- 96
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 97
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 101,   -- 98
      .jmp 102,   -- 99
      .jmp 101,   -- 100
      .jmp 96,   -- 101
      .load "nm" (Ref.at "names" (.var "x")),   -- 102
      .br (.ne (.var "nm") (.lit 0)) 107,   -- 103
      .fetchAdd "_" (Ref.at "ocnt" (.var "x")) (.lit 1),   -- 104
      .assign "ho" (.var "x"),   -- 105
      .jmp 107,   -- 106
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 107
      .jmp 168,   -- 108
      .br (.eq (.var "op") (.lit 1)) 127,   -- 109
      .choose "x" (.lit 4),   -- 110
      .br (.ne (.var "x") (.lit 0)) 118,   -- 111
      .cas "ok" (Ref.at "nlive" (.var "x")) (.lit 0) (.lit 1),   -- 112
      .br (.eq (.var "ok") (.lit 0)) 116,   -- 113
      .xchg "_" (Ref.at "ocnt" (.var "x")) (.lit 1),   -- 114
      .jmp 117,   -- 115
      .assign "x" (.lit 0),   -- 116
      .jmp 118,   -- 117
      .br (.ne (.var "x") (.lit 0)) 126,   -- 118
      .choose "fl" (.lit 2),   -- 119
      .br (.eq (.var "fl") (.lit 0)) 124,   -- 120
      .assign "ins" (.var "x"),   -- 121
      .assign "ho" (.var "x"),   -- 122
      .jmp 125,   -- 123
      .assign "po" (.var "x"),   -- 124
      .jmp 126,   -- 125
      .jmp 168,   -- 126
      .br (.eq (.var "op") (.lit 2)) 131,   -- 127
      .fetchAdd "_" (Ref.at "vcnt" (.var "hd")) (.lit 1),   -- 128
      .assign "hv" (.var "hd"),   -- 129
      .jmp 168,   -- 130
      .br (.eq (.var "hd") (.sym "tf->rootn" 1)) 168,   -- 131
      .assign "l" (.lit 1),   -- 132
      .assign "me" .cpu,   -- 133
      .load "self" (Ref.at "current" (.var "me")),   -- 134
      .br .tt 141,   -- 135
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 136
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 140,   -- 137
      .jmp 141,   -- 138
      .jmp 140,   -- 139
      .jmp 135,   -- 140
      .load "ms" (Ref.scalar "mst"),   -- 141
      .br (.eq (.var "ms") (.sym "MNT_ON" 1)) 165,   -- 142
      .assign "l" (.lit 0),   -- 143
      .assign "me" .cpu,   -- 144
      .load "self" (Ref.at "current" (.var "me")),   -- 145
      .br .tt 152,   -- 146
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 147
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 151,   -- 148
      .jmp 152,   -- 149
      .jmp 151,   -- 150
      .jmp 146,   -- 151
      .load "h" (Ref.scalar "held"),   -- 152
      .load "r" (Ref.at "vcnt" (.sym "tf->rootn" 1)),   -- 153
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 154
      .br (.or (.ne (.var "h") (.lit 1)) (.ne (.var "r") (.lit 2))) 158,   -- 155
      .assign "bz" (.lit 1),   -- 156
      .jmp 159,   -- 157
      .assign "bz" (.lit 0),   -- 158
      .br (.eq (.var "bz") (.lit 0)) 164,   -- 159
      .xchg "_" (Ref.scalar "mst") (.sym "MNT_OFF" 2),   -- 160
      .assign "hv" (.sym "tf->rootn" 1),   -- 161
      .assign "um" (.lit 1),   -- 162
      .jmp 164,   -- 163
      .jmp 165,   -- 164
      .assign "l" (.lit 1),   -- 165
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 166
      .jmp 168,   -- 167
      .jmp 174,   -- 168
      .br (.eq (.var "op") (.lit 0)) 172,   -- 169
      .assign "ins" (.var "hv"),   -- 170
      .jmp 174,   -- 171
      .assign "pv" (.var "hv"),   -- 172
      .assign "hv" (.lit 0),   -- 173
      .br (.ne (.var "ins") (.lit 0)) 189,   -- 174
      .assign "l" (.lit 0),   -- 175
      .assign "me" .cpu,   -- 176
      .load "self" (Ref.at "current" (.var "me")),   -- 177
      .br .tt 184,   -- 178
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 179
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 183,   -- 180
      .jmp 184,   -- 181
      .jmp 183,   -- 182
      .jmp 178,   -- 183
      .fetchAdd "_" (Ref.at "ocnt" (.var "ins")) (.lit 1),   -- 184
      .fetchAdd "_" (Ref.at "names" (.var "ins")) (.lit 1),   -- 185
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 186
      .assign "ins" (.lit 0),   -- 187
      .jmp 189,   -- 188
      .br (.ne (.var "ho") (.lit 0)) 236,   -- 189
      .assign "n" (.var "ho"),   -- 190
      .assign "got" (.lit 0),   -- 191
      .assign "lk" (.lit 0),   -- 192
      .load "c" (Ref.at "vcnt" (.var "n")),   -- 193
      .br (.and (.eq (.var "got") (.lit 0)) (.or (.ne (.var "c") (.lit 0)) (.eq (.var "lk") (.lit 0)))) 214,   -- 194
      .br (.ne (.var "c") (.lit 0)) 202,   -- 195
      .cas "sn" (Ref.at "vcnt" (.var "n")) (.var "c") (.add (.var "c") (.lit 1)),   -- 196
      .br (.eq (.var "sn") (.var "c")) 200,   -- 197
      .assign "got" (.lit 1),   -- 198
      .jmp 201,   -- 199
      .assign "c" (.var "sn"),   -- 200
      .jmp 213,   -- 201
      .assign "l" (.lit 0),   -- 202
      .assign "me" .cpu,   -- 203
      .load "self" (Ref.at "current" (.var "me")),   -- 204
      .br .tt 211,   -- 205
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 206
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 210,   -- 207
      .jmp 211,   -- 208
      .jmp 210,   -- 209
      .jmp 205,   -- 210
      .assign "lk" (.lit 1),   -- 211
      .load "c" (Ref.at "vcnt" (.var "n")),   -- 212
      .jmp 194,   -- 213
      .br (.eq (.var "got") (.lit 0)) 218,   -- 214
      .fetchAdd "_" (Ref.scalar "held") (.lit 1),   -- 215
      .xchg "_" (Ref.at "vcnt" (.var "n")) (.lit 1),   -- 216
      .jmp 218,   -- 217
      .br (.ne (.var "lk") (.lit 0)) 221,   -- 218
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 219
      .jmp 221,   -- 220
      .br (.ne (.var "got") (.lit 0)) 233,   -- 221
      .load "oo" (Ref.at "ocnt" (.var "n")),   -- 222
      .cas "so" (Ref.at "ocnt" (.var "n")) (.var "oo") (.sub (.var "oo") (.lit 1)),   -- 223
      .br (.ne (.var "so") (.var "oo")) 228,   -- 224
      .assign "oo" (.var "so"),   -- 225
      .cas "so" (Ref.at "ocnt" (.var "n")) (.var "oo") (.sub (.var "oo") (.lit 1)),   -- 226
      .jmp 224,   -- 227
      .br (.eq (.var "oo") (.lit 1)) 232,   -- 228
      .load "pr" (Ref.at "vcnt" (.var "n")),   -- 229
      .xchg "_" (Ref.at "nlive" (.var "n")) (.lit 0),   -- 230
      .jmp 232,   -- 231
      .jmp 233,   -- 232
      .assign "hv" (.var "ho"),   -- 233
      .assign "ho" (.lit 0),   -- 234
      .jmp 236,   -- 235
      .br (.ne (.var "pv") (.lit 0)) 264,   -- 236
      .load "ov" (Ref.at "vcnt" (.var "pv")),   -- 237
      .cas "sn" (Ref.at "vcnt" (.var "pv")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 238
      .br (.ne (.var "sn") (.var "ov")) 243,   -- 239
      .assign "ov" (.var "sn"),   -- 240
      .cas "sn" (Ref.at "vcnt" (.var "pv")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 241
      .jmp 239,   -- 242
      .br (.eq (.var "ov") (.lit 1)) 262,   -- 243
      .assign "n" (.var "pv"),   -- 244
      .load "oo" (Ref.at "ocnt" (.var "n")),   -- 245
      .cas "so" (Ref.at "ocnt" (.var "n")) (.var "oo") (.sub (.var "oo") (.lit 1)),   -- 246
      .br (.ne (.var "so") (.var "oo")) 251,   -- 247
      .assign "oo" (.var "so"),   -- 248
      .cas "so" (Ref.at "ocnt" (.var "n")) (.var "oo") (.sub (.var "oo") (.lit 1)),   -- 249
      .jmp 247,   -- 250
      .br (.eq (.var "oo") (.lit 1)) 255,   -- 251
      .load "pr" (Ref.at "vcnt" (.var "n")),   -- 252
      .xchg "_" (Ref.at "nlive" (.var "n")) (.lit 0),   -- 253
      .jmp 255,   -- 254
      .load "oh" (Ref.scalar "held"),   -- 255
      .cas "sh" (Ref.scalar "held") (.var "oh") (.sub (.var "oh") (.lit 1)),   -- 256
      .br (.ne (.var "sh") (.var "oh")) 261,   -- 257
      .assign "oh" (.var "sh"),   -- 258
      .cas "sh" (Ref.scalar "held") (.var "oh") (.sub (.var "oh") (.lit 1)),   -- 259
      .jmp 257,   -- 260
      .jmp 262,   -- 261
      .assign "pv" (.lit 0),   -- 262
      .jmp 264,   -- 263
      .br (.ne (.var "po") (.lit 0)) 278,   -- 264
      .assign "n" (.var "po"),   -- 265
      .load "oo" (Ref.at "ocnt" (.var "n")),   -- 266
      .cas "so" (Ref.at "ocnt" (.var "n")) (.var "oo") (.sub (.var "oo") (.lit 1)),   -- 267
      .br (.ne (.var "so") (.var "oo")) 272,   -- 268
      .assign "oo" (.var "so"),   -- 269
      .cas "so" (Ref.at "ocnt" (.var "n")) (.var "oo") (.sub (.var "oo") (.lit 1)),   -- 270
      .jmp 268,   -- 271
      .br (.eq (.var "oo") (.lit 1)) 276,   -- 272
      .load "pr" (Ref.at "vcnt" (.var "n")),   -- 273
      .xchg "_" (Ref.at "nlive" (.var "n")) (.lit 0),   -- 274
      .jmp 276,   -- 275
      .assign "po" (.lit 0),   -- 276
      .jmp 278,   -- 277
      .jmp 2   -- 278
    ] := by
  decide

end Files.TmpfsHeld
