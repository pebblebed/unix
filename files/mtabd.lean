-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/mtabd.lean

The mount table after boot (PLAN.md, u1b): the program. Four
functions, emitted as files/mtabd.c, by which a walk crosses a mount
and a mount is made and unmade while walks on other CPUs go on.

## The design

* The records are a pool, linked into the table's list once, at
  boot, and never unlinked or freed (files/vfs.c: MOUNT_MAX of them).
  So the list files/mtab.lean's readers walk is the same list for
  ever, and a record's address is a record's for ever. What changes
  is a record's two words: `root` and `covered`. A record is free
  (`mstate` 0, both words NULL), claimed by one CPU (mount_alloc's
  compare-and-swap; both words still NULL), or published (`root` not
  NULL; `covered` not NULL but for the root mount's).
* Every write of a record's words is made under one adaptive lock,
  the mount lock (concurrency/LOCKORDER, class mount), and is an
  exchange; so is a vnode's `mounted` flag, set while a record covers
  it.
* The walk's two questions, files/mtab.lean's `mount_rooted_at(dir)`
  and `mount_covering(w)`, take no lock: the first reads one word
  that changes, the second one word a record, and at most one record
  covers a vnode (`Tab.uniq`), so each answers for the table at some
  instant of its run (files/INVARIANTS.md, "The mount table after
  boot", has the argument; files/mtab_sim.py checks it of every
  crossing).
* What needs the lock is the reference: `mount_down(m, w)` and
  `mount_up(m, dir)` take it, look again (`m->covered == w`,
  `m->root == dir`: the record may have been unmounted, and used
  again, since the question was answered), read the other word and
  take the vnode's reference before they release it. An unmount
  takes the words out under the same lock and puts the references
  after its release, so the reference a crossing takes is of a vnode
  the record still holds (`get_live`).
* `mount_add(m, at, root)` publishes a claimed record: under the
  lock it refuses a mount on a mount's root (EBUSY; so a second
  mount on one directory, which the caller's walk reaches as the
  first's root, is refused, where the reference kernel stacks:
  syscall/ABI.md), on a vnode already covered (EBUSY: two mounters
  that both walked before either mounted), and a root that is the
  mount point, is another record's or is covered (EINVAL, EBUSY);
  then the flag, the reference to `at`, `root`, `covered`, in that
  order, so that at every instant a record that covers has its root.
* `mount_remove(m, root)` unpublishes: under the lock it refuses a
  record whose root is not `root` or that covers nothing (EINVAL:
  not mounted, used again, or the root mount) and a filesystem that
  says it is busy (EBUSY; `mount_busy`, the filesystem's own answer,
  asked under the lock so that no crossing enters meanwhile: the
  reference kernel's rule for a plain umount); then `covered`, the
  flag and `root` are cleared, the lock released and both references
  put. The record is the caller's to free.

## The test

Every CPU, forever, with a vnode reference in its hand (`hv`) or
none: takes a new vnode from a filesystem, hands another reference
to the rest of the kernel or takes one back (`ext`, the references
kept elsewhere: files, contexts, a filesystem's own), drops its
hand; crosses down or up through any record with its hand; claims a
record, has a filesystem make a root, and mounts it on its hand,
freeing the record when the filesystem or `mount_add` refuses;
unmounts any record with its hand as the root, and frees it. A
record is a number here and a pointer in the C; 0 is NULL, no record
(the claim is of 1..NM; a crossing may be asked of 0, as of any
record that is not mounted).

`mount_alloc` and `mount_free` are files/vfs.c's, trusted: the claim
is a compare-and-swap of `mstate`. `vnode_get` and `vnode_put` are
files/vnode.c's, with their bodies here. `mount_busy(m)` is the
filesystem's answer, any. `vmnt`, a vnode's mount, is written by no
instruction.

The lock is taken through its specification
(concurrency/adaptive_spec.lean). No plain store: every write is an
exchange, a compare-and-swap or an increment, so the theorems hold of
x86-TSO runs as stated (files/mtabd_inv.lean, `prog_storeFree`).
-/

set_option warningAsError true

namespace Files.Mtabd
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- Vnodes are 1..NV in the test and records 0..NM. -/
def NV : Nat := 3
def NM : Nat := 2

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0
def errEBUSY : Expr := .sym "ERR(EBUSY)" (2 ^ 64 - 16)
def errEINVAL : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)

def vcntOf (x : Expr) : Ref := Ref.at "vcnt" x
def extOf (x : Expr) : Ref := Ref.at "ext" x
def vmntOf (x : Expr) : Ref := Ref.at "vmnt" x
def vcovdOf (x : Expr) : Ref := Ref.at "vcovd" x
def mrootOf (m : Expr) : Ref := Ref.at "mroot" m
def mcovOf (m : Expr) : Ref := Ref.at "mcov" m
def mstateOf (m : Expr) : Ref := Ref.at "mstate" m

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def lockM (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (.lit 0))) (.call "adaptive_acquire(&mount_lock)" acq)
def unlockM (rel : Stmt) : Stmt := .call "adaptive_release(&mount_lock)" rel

/-- `vnode_get(x)`, `vnode_put(x)`: files/vnode.c's, their bodies as
files/vnode.lean has them. -/
def vnodeGet (x : String) : Stmt := .call s!"vnode_get({x})" (.fetchAdd "_" (vcntOf (v x)) (.lit 1))
def vnodePut (x : String) : Stmt := .call s!"vnode_put({x})" (seqs [
  .load "ov" (vcntOf (v x)),
  .cas "sn" (vcntOf (v x)) (v "ov") (.sub (v "ov") (.lit 1)),
  .«while» (.ne (v "sn") (v "ov"))
    (.seq (.assign "ov" (v "sn")) (.cas "sn" (vcntOf (v x)) (v "ov") (.sub (v "ov") (.lit 1)))),
  .ite (.eq (v "ov") (.lit 1)) (.prim s!"vnode_release({x})") .skip])

def mountFree : Stmt := .call "mount_free(m)" (.xchg "_" (mstateOf (v "m")) (.lit 0))

/-- `x = mount_down(m, w)`: the root of the mount `m` if it covers
`w` now, with a reference; NULL otherwise. -/
def downS (acq rel : Stmt) : Stmt := seqs [
  lockM acq,
  .assign "x" NONE,
  .load "c0" (mcovOf (v "m")),
  .ite (.eq (v "c0") (v "w"))
    (seqs [.load "x" (mrootOf (v "m")), .ite (.ne (v "x") NONE) (vnodeGet "x") .skip])
    .skip,
  unlockM rel]

/-- `x = mount_up(m, dir)`: the vnode the mount `m` covers if `dir`
is its root now, with a reference; NULL otherwise (and for the root
mount, which covers nothing). -/
def upS (acq rel : Stmt) : Stmt := seqs [
  lockM acq,
  .assign "x" NONE,
  .load "r0" (mrootOf (v "m")),
  .ite (.eq (v "r0") (v "dir"))
    (seqs [.load "x" (mcovOf (v "m")), .ite (.ne (v "x") NONE) (vnodeGet "x") .skip])
    .skip,
  unlockM rel]

/-- `r = mount_add(m, at, root)`: the claimed record `m` published as
a mount of `root` over `at`; the record takes the caller's reference
to `root` and one of its own to `at`. A refusal changes nothing. -/
def addS (acq rel : Stmt) : Stmt := seqs [
  lockM acq,
  .load "mm" (vmntOf (v "at")),
  .assign "r0" NONE,
  .ite (.ne (v "mm") NONE) (.load "r0" (mrootOf (v "mm"))) .skip,
  .ite (.eq (v "r0") (v "at"))
    (.assign "r" errEBUSY)
    (seqs [
      .load "mm" (vmntOf (v "root")),
      .ite (.or (.ne (v "mm") (v "m")) (.eq (v "at") (v "root")))
        (.assign "r" errEINVAL)
        (seqs [
          .load "f" (vcovdOf (v "root")),
          .ite (.ne (v "f") (.lit 0))
            (.assign "r" errEBUSY)
            (seqs [
              .xchg "f" (vcovdOf (v "at")) (.lit 1),
              .ite (.ne (v "f") (.lit 0))
                (.assign "r" errEBUSY)
                (seqs [
                  vnodeGet "at",
                  .xchg "_" (mrootOf (v "m")) (v "root"),
                  .xchg "_" (mcovOf (v "m")) (v "at"),
                  .assign "r" (.lit 0)])])])]),
  unlockM rel]

/-- `r = mount_remove(m, root)`: the mount `m`, whose root the caller
says is `root`, unpublished, and its two references put. On 0 the
record is the caller's, both words NULL. -/
def removeS (acq rel : Stmt) : Stmt := seqs [
  lockM acq,
  .load "c" (mcovOf (v "m")),
  .load "r0" (mrootOf (v "m")),
  .ite (.ne (v "r0") (v "root"))
    (.assign "r" errEINVAL)
    (.ite (.eq (v "c") NONE)
        (.assign "r" errEINVAL)
        (seqs [
          .call "b = mount_busy(m)" (.choose "b" (.lit 2)),
          .ite (.ne (v "b") (.lit 0))
            (.assign "r" errEBUSY)
            (seqs [
              .xchg "_" (mcovOf (v "m")) NONE,
              .xchg "_" (vcovdOf (v "c")) (.lit 0),
              .xchg "_" (mrootOf (v "m")) NONE,
              .assign "r" (.lit 0)])])),
  unlockM rel,
  .ite (.eq (v "r") (.lit 0)) (seqs [vnodePut "c", vnodePut "root"]) .skip]

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

def ops (acq rel : Stmt) : List Stmt := [
  -- 0: a new vnode from a filesystem, into the hand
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
           .load "e" (extOf (v "x")),
           .ite (.and (.ne (v "x") (.lit 0)) (.ne (v "e") (.lit 0)))
             (seqs [.cas "ok" (extOf (v "x")) (v "e") (.sub (v "e") (.lit 1)),
                    .ite (.eq (v "ok") (v "e")) (.assign "hv" (v "x")) .skip])
             .skip])
    .skip,
  -- 3: drop the hand
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.assign "x" (v "hv"), .assign "hv" (.lit 0), vnodePut "x"])
    .skip,
  -- 4: down through a record, as vfs_step does after a lookup
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.choose "m" (.lit (NM + 1)),
           .assign "w" (v "hv"),
           .call "x = mount_down(m, w)" (downS acq rel),
           .ite (.ne (v "x") NONE) (seqs [.assign "hv" (v "x"), vnodePut "w"]) .skip])
    .skip,
  -- 5: up through a record, as vfs_step does at ".."
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.choose "m" (.lit (NM + 1)),
           .assign "dir" (v "hv"),
           .call "x = mount_up(m, dir)" (upS acq rel),
           .ite (.ne (v "x") NONE) (seqs [.assign "hv" (v "x"), vnodePut "dir"]) .skip])
    .skip,
  -- 6: a mount over the hand's vnode, as vfs_mount_at does
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.choose "m" (.lit NM),
           .assign "m" (.add (v "m") (.lit 1)),
           .cas "ok" (mstateOf (v "m")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0))
             (seqs [.choose "root" (.lit (NV + 1)),
                    .ite (.ne (v "root") (.lit 0))
                      (seqs [.cas "ok" (vcntOf (v "root")) (.lit 0) (.lit 1),
                             .ite (.eq (v "ok") (.lit 0))
                               (seqs [.assign "at" (v "hv"),
                                      .call "r = mount_add(m, at, root)" (addS acq rel),
                                      .ite (.ne (v "r") (.lit 0)) (seqs [vnodePut "root", mountFree]) .skip])
                               mountFree])
                      mountFree])
             .skip])
    .skip,
  -- 7: an unmount of a record with the hand as its root, as vfs_umount does
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.choose "m" (.lit (NM + 1)),
           .assign "root" (v "hv"),
           .call "r = mount_remove(m, root)" (removeS acq rel),
           .ite (.eq (v "r") (.lit 0)) mountFree .skip])
    .skip]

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
      .br .tt 239,   -- 2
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
      .jmp 238,   -- 14
      .br (.eq (.var "op") (.lit 1)) 22,   -- 15
      .br (.ne (.var "hv") (.lit 0)) 21,   -- 16
      .assign "x" (.var "hv"),   -- 17
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 18
      .fetchAdd "_" (Ref.at "ext" (.var "x")) (.lit 1),   -- 19
      .jmp 21,   -- 20
      .jmp 238,   -- 21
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
      .jmp 238,   -- 33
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
      .jmp 238,   -- 48
      .br (.eq (.var "op") (.lit 4)) 85,   -- 49
      .br (.ne (.var "hv") (.lit 0)) 84,   -- 50
      .choose "m" (.lit 3),   -- 51
      .assign "w" (.var "hv"),   -- 52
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
      .load "c0" (Ref.at "mcov" (.var "m")),   -- 63
      .br (.eq (.var "c0") (.var "w")) 70,   -- 64
      .load "x" (Ref.at "mroot" (.var "m")),   -- 65
      .br (.ne (.var "x") (.sym "NULL" 0)) 69,   -- 66
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 67
      .jmp 69,   -- 68
      .jmp 70,   -- 69
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 70
      .br (.ne (.var "x") (.sym "NULL" 0)) 83,   -- 71
      .assign "hv" (.var "x"),   -- 72
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 73
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 74
      .br (.ne (.var "sn") (.var "ov")) 79,   -- 75
      .assign "ov" (.var "sn"),   -- 76
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 77
      .jmp 75,   -- 78
      .br (.eq (.var "ov") (.lit 1)) 82,   -- 79
      .prim "vnode_release(w)",   -- 80
      .jmp 82,   -- 81
      .jmp 83,   -- 82
      .jmp 84,   -- 83
      .jmp 238,   -- 84
      .br (.eq (.var "op") (.lit 5)) 121,   -- 85
      .br (.ne (.var "hv") (.lit 0)) 120,   -- 86
      .choose "m" (.lit 3),   -- 87
      .assign "dir" (.var "hv"),   -- 88
      .assign "l" (.lit 0),   -- 89
      .assign "me" .cpu,   -- 90
      .load "self" (Ref.at "current" (.var "me")),   -- 91
      .br .tt 98,   -- 92
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 93
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 97,   -- 94
      .jmp 98,   -- 95
      .jmp 97,   -- 96
      .jmp 92,   -- 97
      .assign "x" (.sym "NULL" 0),   -- 98
      .load "r0" (Ref.at "mroot" (.var "m")),   -- 99
      .br (.eq (.var "r0") (.var "dir")) 106,   -- 100
      .load "x" (Ref.at "mcov" (.var "m")),   -- 101
      .br (.ne (.var "x") (.sym "NULL" 0)) 105,   -- 102
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 103
      .jmp 105,   -- 104
      .jmp 106,   -- 105
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 106
      .br (.ne (.var "x") (.sym "NULL" 0)) 119,   -- 107
      .assign "hv" (.var "x"),   -- 108
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 109
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 110
      .br (.ne (.var "sn") (.var "ov")) 115,   -- 111
      .assign "ov" (.var "sn"),   -- 112
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 113
      .jmp 111,   -- 114
      .br (.eq (.var "ov") (.lit 1)) 118,   -- 115
      .prim "vnode_release(dir)",   -- 116
      .jmp 118,   -- 117
      .jmp 119,   -- 118
      .jmp 120,   -- 119
      .jmp 238,   -- 120
      .br (.eq (.var "op") (.lit 6)) 185,   -- 121
      .br (.ne (.var "hv") (.lit 0)) 184,   -- 122
      .choose "m" (.lit 2),   -- 123
      .assign "m" (.add (.var "m") (.lit 1)),   -- 124
      .cas "ok" (Ref.at "mstate" (.var "m")) (.lit 0) (.lit 1),   -- 125
      .br (.eq (.var "ok") (.lit 0)) 183,   -- 126
      .choose "root" (.lit 4),   -- 127
      .br (.ne (.var "root") (.lit 0)) 181,   -- 128
      .cas "ok" (Ref.at "vcnt" (.var "root")) (.lit 0) (.lit 1),   -- 129
      .br (.eq (.var "ok") (.lit 0)) 179,   -- 130
      .assign "at" (.var "hv"),   -- 131
      .assign "l" (.lit 0),   -- 132
      .assign "me" .cpu,   -- 133
      .load "self" (Ref.at "current" (.var "me")),   -- 134
      .br .tt 141,   -- 135
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 136
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 140,   -- 137
      .jmp 141,   -- 138
      .jmp 140,   -- 139
      .jmp 135,   -- 140
      .load "mm" (Ref.at "vmnt" (.var "at")),   -- 141
      .assign "r0" (.sym "NULL" 0),   -- 142
      .br (.ne (.var "mm") (.sym "NULL" 0)) 146,   -- 143
      .load "r0" (Ref.at "mroot" (.var "mm")),   -- 144
      .jmp 146,   -- 145
      .br (.eq (.var "r0") (.var "at")) 149,   -- 146
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 147
      .jmp 165,   -- 148
      .load "mm" (Ref.at "vmnt" (.var "root")),   -- 149
      .br (.or (.ne (.var "mm") (.var "m")) (.eq (.var "at") (.var "root"))) 153,   -- 150
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 151
      .jmp 165,   -- 152
      .load "f" (Ref.at "vcovd" (.var "root")),   -- 153
      .br (.ne (.var "f") (.lit 0)) 157,   -- 154
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 155
      .jmp 165,   -- 156
      .xchg "f" (Ref.at "vcovd" (.var "at")) (.lit 1),   -- 157
      .br (.ne (.var "f") (.lit 0)) 161,   -- 158
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 159
      .jmp 165,   -- 160
      .fetchAdd "_" (Ref.at "vcnt" (.var "at")) (.lit 1),   -- 161
      .xchg "_" (Ref.at "mroot" (.var "m")) (.var "root"),   -- 162
      .xchg "_" (Ref.at "mcov" (.var "m")) (.var "at"),   -- 163
      .assign "r" (.lit 0),   -- 164
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 165
      .br (.ne (.var "r") (.lit 0)) 178,   -- 166
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 167
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 168
      .br (.ne (.var "sn") (.var "ov")) 173,   -- 169
      .assign "ov" (.var "sn"),   -- 170
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 171
      .jmp 169,   -- 172
      .br (.eq (.var "ov") (.lit 1)) 176,   -- 173
      .prim "vnode_release(root)",   -- 174
      .jmp 176,   -- 175
      .xchg "_" (Ref.at "mstate" (.var "m")) (.lit 0),   -- 176
      .jmp 178,   -- 177
      .jmp 180,   -- 178
      .xchg "_" (Ref.at "mstate" (.var "m")) (.lit 0),   -- 179
      .jmp 182,   -- 180
      .xchg "_" (Ref.at "mstate" (.var "m")) (.lit 0),   -- 181
      .jmp 183,   -- 182
      .jmp 184,   -- 183
      .jmp 238,   -- 184
      .br (.ne (.var "hv") (.lit 0)) 238,   -- 185
      .choose "m" (.lit 3),   -- 186
      .assign "root" (.var "hv"),   -- 187
      .assign "l" (.lit 0),   -- 188
      .assign "me" .cpu,   -- 189
      .load "self" (Ref.at "current" (.var "me")),   -- 190
      .br .tt 197,   -- 191
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 192
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 196,   -- 193
      .jmp 197,   -- 194
      .jmp 196,   -- 195
      .jmp 191,   -- 196
      .load "c" (Ref.at "mcov" (.var "m")),   -- 197
      .load "r0" (Ref.at "mroot" (.var "m")),   -- 198
      .br (.ne (.var "r0") (.var "root")) 202,   -- 199
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 200
      .jmp 213,   -- 201
      .br (.eq (.var "c") (.sym "NULL" 0)) 205,   -- 202
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 203
      .jmp 213,   -- 204
      .choose "b" (.lit 2),   -- 205
      .br (.ne (.var "b") (.lit 0)) 209,   -- 206
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 207
      .jmp 213,   -- 208
      .xchg "_" (Ref.at "mcov" (.var "m")) (.sym "NULL" 0),   -- 209
      .xchg "_" (Ref.at "vcovd" (.var "c")) (.lit 0),   -- 210
      .xchg "_" (Ref.at "mroot" (.var "m")) (.sym "NULL" 0),   -- 211
      .assign "r" (.lit 0),   -- 212
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 213
      .br (.eq (.var "r") (.lit 0)) 234,   -- 214
      .load "ov" (Ref.at "vcnt" (.var "c")),   -- 215
      .cas "sn" (Ref.at "vcnt" (.var "c")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 216
      .br (.ne (.var "sn") (.var "ov")) 221,   -- 217
      .assign "ov" (.var "sn"),   -- 218
      .cas "sn" (Ref.at "vcnt" (.var "c")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 219
      .jmp 217,   -- 220
      .br (.eq (.var "ov") (.lit 1)) 224,   -- 221
      .prim "vnode_release(c)",   -- 222
      .jmp 224,   -- 223
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 224
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 225
      .br (.ne (.var "sn") (.var "ov")) 230,   -- 226
      .assign "ov" (.var "sn"),   -- 227
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 228
      .jmp 226,   -- 229
      .br (.eq (.var "ov") (.lit 1)) 233,   -- 230
      .prim "vnode_release(root)",   -- 231
      .jmp 233,   -- 232
      .jmp 234,   -- 233
      .br (.eq (.var "r") (.lit 0)) 237,   -- 234
      .xchg "_" (Ref.at "mstate" (.var "m")) (.lit 0),   -- 235
      .jmp 237,   -- 236
      .jmp 238,   -- 237
      .jmp 2   -- 238
    ] := by
  decide

end Files.Mtabd
