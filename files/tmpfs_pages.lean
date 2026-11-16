-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/tmpfs_pages.lean

A tmpfs file's pages (PLAN.md, w2b; doc/tmpfs-survey.md, section 3):
the program. Four functions, emitted as files/tmpfs_pages.c, over a
two-level sparse index of frames.

## The design

* A file's pages are named by an index of two levels: the node's
  `root` word is NULL or a root frame of TMPFS_SLOTS (512) slots, each
  NULL or a leaf frame of TMPFS_SLOTS slots, each NULL or the frame
  of one page. Page `hi * TMPFS_SLOTS + lo` of the file is slot `lo`
  of the leaf in slot `hi` of the root. A NULL anywhere on the way is
  a hole, which reads as zeros (files/tmpfs.c). TMPFS_SLOTS squared
  pages is the most a file holds (TMPFS_FILE_MAX bytes).
* The node's data lock (concurrency/LOCKORDER, class tmpnode) is held
  by the caller around `tmpfs_page_find`, `tmpfs_page_make` and
  `tmpfs_index_detach` (files/tmpfs.c takes it for one whole read,
  write or truncation of the file); every store to the node's `root`
  and to a slot of a frame of its index is an exchange made under it.
* A page's frame is charged to the mount before it is taken: `used`,
  the mount's count of page frames, moves by compare-and-swap from a
  value below `limit` (size=), so it never passes the limit, and a
  frame that cannot be had gives the charge back. The index's own
  frames are not charged (the reference kernel charges pages only).
* A truncation to nothing takes the whole index out of the node in
  one exchange under the lock (`tmpfs_index_detach`) and frees it
  afterwards with no lock held (`tmpfs_tree_free`): the tree is then
  its caller's alone, each slot is cleared before the frame it named
  is freed, and a frame is freed after every slot of it is cleared.
  So no lock's section grows with a file's size. The last reference
  to a node frees its index the same way.

`f = tmpfs_page_find(n, hi, lo)`: the page's frame, or NULL for a
hole or for a page past the index's bound.

`r = tmpfs_page_make(tf, n, hi, lo)`: 0 with the page's frame in its
slot (it was there, or a zeroed frame was taken for it, and for the
root and the leaf on the way where they were missing); ERR(EFBIG)
past the index's bound, ERR(ENOSPC) at the mount's limit, ERR(ENOMEM)
with no frame to be had (frame_alloc's FRAME_NONE, or the frame
reserve reached: files/tmpfs_prims.h, tmpfs_frame_new).

`rt = tmpfs_index_detach(n)`: the node's index taken out of it, the
caller's to free; NULL with none.

`tmpfs_tree_free(tf, rt)`: every frame of the index `rt` back to the
frame allocator and every page's charge back to the mount.

## The model

A frame is a number 1..NF and 0 is NULL; `fown` is the frame
allocator's word for it (the claim a compare-and-swap, the free an
exchange, as kmalloc's in files/tmpfs_dir.lean). A frame's slots are
the words `slot[f * TMPFS_SLOTS + i]`: the model has them for every
frame, and for a page's frame they are never written or read (its
bytes are the file's, which the model does not have). A frame handed
out reads as zeros (tmpfs_frame_new zeroes it), which the model has
as an invariant instead: a slot that is not NULL is a slot of a frame
that is taken. A ghost word says what the C does not store: `fkind`,
1 for a root, 2 for a leaf, 3 for a page, 0 for a frame that is free.

## The test

Every CPU, forever, on any node 1..NN and any `hi` and `lo`, some
past the bound: finds a page under the node's lock; makes one under
it; detaches the node's index under it and frees the tree after the
release. The lock is taken through its specification
(concurrency/adaptive_spec.lean). No plain store.
-/

set_option warningAsError true

namespace Files.TmpfsPages
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- Frames are 1..NF in the test and nodes 1..NN. -/
def NF : Nat := 4
def NN : Nat := 2

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0
def SLOTS : Expr := .sym "TMPFS_SLOTS" 512
def errEFBIG : Expr := .sym "ERR(EFBIG)" (2 ^ 64 - 27)
def errENOSPC : Expr := .sym "ERR(ENOSPC)" (2 ^ 64 - 28)
def errENOMEM : Expr := .sym "ERR(ENOMEM)" (2 ^ 64 - 12)

def prootOf (n : Expr) : Ref := Ref.at "proot" n
def slotOf (f i : Expr) : Ref := Ref.at "slot" (.add (.mul f SLOTS) i)
def fownOf (f : Expr) : Ref := Ref.at "fown" f
def fkindOf (f : Expr) : Ref := Ref.at "fkind" f
def usedOf (tf : Expr) : Ref := Ref.at "used" tf
def limitOf (tf : Expr) : Ref := Ref.at "limit" tf

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def lockN (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (v "n"))) (.call "adaptive_acquire(&n->lock)" acq)
def unlockN (rel : Stmt) : Stmt := .call "adaptive_release(&n->lock)" rel

/-- `x = tmpfs_frame_new(tag)`: a frame nobody has, zeroed, or NULL. -/
def frameNew (x tag : String) : Stmt := .call s!"{x} = tmpfs_frame_new({tag})" (seqs [
  .choose x (.lit (NF + 1)),
  .ite (.ne (v x) NONE)
    (seqs [.cas "ok" (fownOf (v x)) (.lit 0) (.lit 1),
           .ite (.ne (v "ok") (.lit 0)) (.assign x NONE) .skip])
    .skip])

/-- `tmpfs_frame_free(x)`: the frame back to the allocator. -/
def frameFree (x : String) : Stmt := .call s!"tmpfs_frame_free({x})" (seqs [
  .ghost (.xchg "_" (fkindOf (v x)) (.lit 0)),
  .xchg "_" (fownOf (v x)) (.lit 0)])

/-- The frame `x`, just taken, noted as of kind `k`. -/
def note (x : String) (k : Nat) : Stmt := .ghost (.xchg "_" (fkindOf (v x)) (.lit k))

/-- One page charged to the mount, or `r` ERR(ENOSPC) at the limit. -/
def charge : Stmt := seqs [
  .load "u" (usedOf (v "tf")),
  .load "lim" (limitOf (v "tf")),
  .assign "ok" (.lit 0),
  .«while» (.and (.eq (v "ok") (.lit 0)) (.eq (v "r") (.lit 0)))
    (.ite (.lt (v "u") (v "lim"))
      (seqs [.cas "c" (usedOf (v "tf")) (v "u") (.add (v "u") (.lit 1)),
             .ite (.eq (v "c") (v "u")) (.assign "ok" (.lit 1)) (.assign "u" (v "c"))])
      (.assign "r" errENOSPC))]

/-- One page's charge given back. -/
def uncharge : Stmt := seqs [
  .load "u" (usedOf (v "tf")),
  .cas "c" (usedOf (v "tf")) (v "u") (.sub (v "u") (.lit 1)),
  .«while» (.ne (v "c") (v "u"))
    (.seq (.assign "u" (v "c")) (.cas "c" (usedOf (v "tf")) (v "u") (.sub (v "u") (.lit 1))))]

/-- `f = tmpfs_page_find(n, hi, lo)`. -/
def findS : Stmt := seqs [
  .assign "f" NONE,
  .ite (.and (.lt (v "hi") SLOTS) (.lt (v "lo") SLOTS))
    (seqs [
      .load "rt" (prootOf (v "n")),
      .ite (.ne (v "rt") NONE)
        (seqs [
          .load "lf" (slotOf (v "rt") (v "hi")),
          .ite (.ne (v "lf") NONE) (.load "f" (slotOf (v "lf") (v "lo"))) .skip])
        .skip])
    .skip]

/-- `r = tmpfs_page_make(tf, n, hi, lo)`. -/
def makeS : Stmt :=
  .ite (.and (.lt (v "hi") SLOTS) (.lt (v "lo") SLOTS))
    (seqs [
      .assign "r" (.lit 0),
      .load "rt" (prootOf (v "n")),
      .ite (.eq (v "rt") NONE)
        (seqs [
          frameNew "rt" "FRAME_OWNER_TMPFS_INDEX",
          .ite (.eq (v "rt") NONE)
            (.assign "r" errENOMEM)
            (seqs [note "rt" 1, .xchg "_" (prootOf (v "n")) (v "rt")])])
        .skip,
      .ite (.eq (v "r") (.lit 0))
        (seqs [
          .load "lf" (slotOf (v "rt") (v "hi")),
          .ite (.eq (v "lf") NONE)
            (seqs [
              frameNew "lf" "FRAME_OWNER_TMPFS_INDEX",
              .ite (.eq (v "lf") NONE)
                (.assign "r" errENOMEM)
                (seqs [note "lf" 2, .xchg "_" (slotOf (v "rt") (v "hi")) (v "lf")])])
            .skip,
          .ite (.eq (v "r") (.lit 0))
            (seqs [
              .load "f" (slotOf (v "lf") (v "lo")),
              .ite (.eq (v "f") NONE)
                (seqs [
                  charge,
                  .ite (.eq (v "r") (.lit 0))
                    (seqs [
                      frameNew "f" "FRAME_OWNER_TMPFS",
                      .ite (.eq (v "f") NONE)
                        (seqs [uncharge, .assign "r" errENOMEM])
                        (seqs [note "f" 3, .xchg "_" (slotOf (v "lf") (v "lo")) (v "f")])])
                    .skip])
                .skip])
            .skip])
        .skip])
    (.assign "r" errEFBIG)

/-- `rt = tmpfs_index_detach(n)`. -/
def detachS : Stmt := .xchg "rt" (prootOf (v "n")) NONE

/-- `tmpfs_tree_free(tf, rt)`. -/
def treeFreeS : Stmt :=
  .ite (.ne (v "rt") NONE)
    (seqs [
      .assign "hi" (.lit 0),
      .«while» (.lt (v "hi") SLOTS) (seqs [
        .xchg "lf" (slotOf (v "rt") (v "hi")) NONE,
        .ite (.ne (v "lf") NONE)
          (seqs [
            .assign "lo" (.lit 0),
            .«while» (.lt (v "lo") SLOTS) (seqs [
              .xchg "f" (slotOf (v "lf") (v "lo")) NONE,
              .ite (.ne (v "f") NONE) (seqs [frameFree "f", uncharge]) .skip,
              .assign "lo" (.add (v "lo") (.lit 1))]),
            frameFree "lf"])
          .skip,
        .assign "hi" (.add (v "hi") (.lit 1))]),
      frameFree "rt"])
    .skip

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

def ops (acq rel : Stmt) : List Stmt := [
  -- 0: a page looked for, under the node's lock
  seqs [lockN acq, .call "f = tmpfs_page_find(n, hi, lo)" findS, unlockN rel],
  -- 1: a page made, under the node's lock
  seqs [lockN acq, .call "r = tmpfs_page_make(tf, n, hi, lo)" makeS, unlockN rel],
  -- 2: the index detached under the lock and freed after it
  seqs [lockN acq, .call "rt = tmpfs_index_detach(n)" detachS, unlockN rel,
        .call "tmpfs_tree_free(tf, rt)" treeFreeS]]

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs [
    .choose "op" (.lit 3),
    .choose "n" (.lit NN),
    .assign "n" (.add (v "n") (.lit 1)),
    .choose "hi" (.lit 514),
    .choose "lo" (.lit 514),
    .assign "tf" (.lit 0),
    opChain 0 (ops acq rel)]))

/-- The program the invariant is proved of: the lock's
specification for its bodies. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 157,   -- 2
      .choose "op" (.lit 3),   -- 3
      .choose "n" (.lit 2),   -- 4
      .assign "n" (.add (.var "n") (.lit 1)),   -- 5
      .choose "hi" (.lit 514),   -- 6
      .choose "lo" (.lit 514),   -- 7
      .assign "tf" (.lit 0),   -- 8
      .br (.eq (.var "op") (.lit 0)) 31,   -- 9
      .assign "l" (.var "n"),   -- 10
      .assign "me" .cpu,   -- 11
      .load "self" (Ref.at "current" (.var "me")),   -- 12
      .br .tt 19,   -- 13
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 14
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 18,   -- 15
      .jmp 19,   -- 16
      .jmp 18,   -- 17
      .jmp 13,   -- 18
      .assign "f" (.sym "NULL" 0),   -- 19
      .br (.and (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512))) 29,   -- 20
      .load "rt" (Ref.at "proot" (.var "n")),   -- 21
      .br (.ne (.var "rt") (.sym "NULL" 0)) 28,   -- 22
      .load "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))),   -- 23
      .br (.ne (.var "lf") (.sym "NULL" 0)) 27,   -- 24
      .load "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))),   -- 25
      .jmp 27,   -- 26
      .jmp 28,   -- 27
      .jmp 29,   -- 28
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 29
      .jmp 156,   -- 30
      .br (.eq (.var "op") (.lit 1)) 117,   -- 31
      .assign "l" (.var "n"),   -- 32
      .assign "me" .cpu,   -- 33
      .load "self" (Ref.at "current" (.var "me")),   -- 34
      .br .tt 41,   -- 35
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 36
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 40,   -- 37
      .jmp 41,   -- 38
      .jmp 40,   -- 39
      .jmp 35,   -- 40
      .br (.and (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512))) 114,   -- 41
      .assign "r" (.lit 0),   -- 42
      .load "rt" (Ref.at "proot" (.var "n")),   -- 43
      .br (.eq (.var "rt") (.sym "NULL" 0)) 58,   -- 44
      .choose "rt" (.lit 5),   -- 45
      .br (.ne (.var "rt") (.sym "NULL" 0)) 52,   -- 46
      .cas "ok" (Ref.at "fown" (.var "rt")) (.lit 0) (.lit 1),   -- 47
      .br (.ne (.var "ok") (.lit 0)) 51,   -- 48
      .assign "rt" (.sym "NULL" 0),   -- 49
      .jmp 51,   -- 50
      .jmp 52,   -- 51
      .br (.eq (.var "rt") (.sym "NULL" 0)) 55,   -- 52
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 53
      .jmp 57,   -- 54
      .xchg "_" (Ref.at "fkind" (.var "rt")) (.lit 1),   -- 55
      .xchg "_" (Ref.at "proot" (.var "n")) (.var "rt"),   -- 56
      .jmp 58,   -- 57
      .br (.eq (.var "r") (.lit 0)) 113,   -- 58
      .load "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))),   -- 59
      .br (.eq (.var "lf") (.sym "NULL" 0)) 74,   -- 60
      .choose "lf" (.lit 5),   -- 61
      .br (.ne (.var "lf") (.sym "NULL" 0)) 68,   -- 62
      .cas "ok" (Ref.at "fown" (.var "lf")) (.lit 0) (.lit 1),   -- 63
      .br (.ne (.var "ok") (.lit 0)) 67,   -- 64
      .assign "lf" (.sym "NULL" 0),   -- 65
      .jmp 67,   -- 66
      .jmp 68,   -- 67
      .br (.eq (.var "lf") (.sym "NULL" 0)) 71,   -- 68
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 69
      .jmp 73,   -- 70
      .xchg "_" (Ref.at "fkind" (.var "lf")) (.lit 2),   -- 71
      .xchg "_" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))) (.var "lf"),   -- 72
      .jmp 74,   -- 73
      .br (.eq (.var "r") (.lit 0)) 112,   -- 74
      .load "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))),   -- 75
      .br (.eq (.var "f") (.sym "NULL" 0)) 111,   -- 76
      .load "u" (Ref.at "used" (.var "tf")),   -- 77
      .load "lim" (Ref.at "limit" (.var "tf")),   -- 78
      .assign "ok" (.lit 0),   -- 79
      .br (.and (.eq (.var "ok") (.lit 0)) (.eq (.var "r") (.lit 0))) 90,   -- 80
      .br (.lt (.var "u") (.var "lim")) 88,   -- 81
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.add (.var "u") (.lit 1)),   -- 82
      .br (.eq (.var "c") (.var "u")) 86,   -- 83
      .assign "ok" (.lit 1),   -- 84
      .jmp 87,   -- 85
      .assign "u" (.var "c"),   -- 86
      .jmp 89,   -- 87
      .assign "r" (.sym "ERR(ENOSPC)" 18446744073709551588),   -- 88
      .jmp 80,   -- 89
      .br (.eq (.var "r") (.lit 0)) 110,   -- 90
      .choose "f" (.lit 5),   -- 91
      .br (.ne (.var "f") (.sym "NULL" 0)) 98,   -- 92
      .cas "ok" (Ref.at "fown" (.var "f")) (.lit 0) (.lit 1),   -- 93
      .br (.ne (.var "ok") (.lit 0)) 97,   -- 94
      .assign "f" (.sym "NULL" 0),   -- 95
      .jmp 97,   -- 96
      .jmp 98,   -- 97
      .br (.eq (.var "f") (.sym "NULL" 0)) 107,   -- 98
      .load "u" (Ref.at "used" (.var "tf")),   -- 99
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 100
      .br (.ne (.var "c") (.var "u")) 105,   -- 101
      .assign "u" (.var "c"),   -- 102
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 103
      .jmp 101,   -- 104
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 105
      .jmp 109,   -- 106
      .xchg "_" (Ref.at "fkind" (.var "f")) (.lit 3),   -- 107
      .xchg "_" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))) (.var "f"),   -- 108
      .jmp 110,   -- 109
      .jmp 111,   -- 110
      .jmp 112,   -- 111
      .jmp 113,   -- 112
      .jmp 115,   -- 113
      .assign "r" (.sym "ERR(EFBIG)" 18446744073709551589),   -- 114
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 115
      .jmp 156,   -- 116
      .assign "l" (.var "n"),   -- 117
      .assign "me" .cpu,   -- 118
      .load "self" (Ref.at "current" (.var "me")),   -- 119
      .br .tt 126,   -- 120
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 121
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 125,   -- 122
      .jmp 126,   -- 123
      .jmp 125,   -- 124
      .jmp 120,   -- 125
      .xchg "rt" (Ref.at "proot" (.var "n")) (.sym "NULL" 0),   -- 126
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 127
      .br (.ne (.var "rt") (.sym "NULL" 0)) 156,   -- 128
      .assign "hi" (.lit 0),   -- 129
      .br (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) 153,   -- 130
      .xchg "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))) (.sym "NULL" 0),   -- 131
      .br (.ne (.var "lf") (.sym "NULL" 0)) 151,   -- 132
      .assign "lo" (.lit 0),   -- 133
      .br (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512)) 148,   -- 134
      .xchg "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))) (.sym "NULL" 0),   -- 135
      .br (.ne (.var "f") (.sym "NULL" 0)) 146,   -- 136
      .xchg "_" (Ref.at "fkind" (.var "f")) (.lit 0),   -- 137
      .xchg "_" (Ref.at "fown" (.var "f")) (.lit 0),   -- 138
      .load "u" (Ref.at "used" (.var "tf")),   -- 139
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 140
      .br (.ne (.var "c") (.var "u")) 145,   -- 141
      .assign "u" (.var "c"),   -- 142
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 143
      .jmp 141,   -- 144
      .jmp 146,   -- 145
      .assign "lo" (.add (.var "lo") (.lit 1)),   -- 146
      .jmp 134,   -- 147
      .xchg "_" (Ref.at "fkind" (.var "lf")) (.lit 0),   -- 148
      .xchg "_" (Ref.at "fown" (.var "lf")) (.lit 0),   -- 149
      .jmp 151,   -- 150
      .assign "hi" (.add (.var "hi") (.lit 1)),   -- 151
      .jmp 130,   -- 152
      .xchg "_" (Ref.at "fkind" (.var "rt")) (.lit 0),   -- 153
      .xchg "_" (Ref.at "fown" (.var "rt")) (.lit 0),   -- 154
      .jmp 156,   -- 155
      .jmp 2   -- 156
    ] := by
  decide

end Files.TmpfsPages
