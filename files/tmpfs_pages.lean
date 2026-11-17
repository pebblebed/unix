-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/tmpfs_pages.lean

A tmpfs file's pages (PLAN.md, w2b and w2c; doc/tmpfs-survey.md,
section 3): the program. Six functions, emitted as
files/tmpfs_pages.c, over a two-level sparse index of frames.

## The design

* A file's pages are named by an index of two levels: the node's
  `root` word is NULL or a root frame of TMPFS_SLOTS (512) slots, each
  NULL or a leaf frame of TMPFS_SLOTS slots, each NULL or the frame
  of one page. Page `hi * TMPFS_SLOTS + lo` of the file is slot `lo`
  of the leaf in slot `hi` of the root. A NULL anywhere on the way is
  a hole, which reads as zeros (files/tmpfs.c). TMPFS_SLOTS squared
  pages is the most a file holds (TMPFS_FILE_MAX bytes).
* The node's data lock (concurrency/LOCKORDER, class tmpfs) is held
  by the caller around every function but `tmpfs_tree_free`
  (files/tmpfs.c takes it for one whole read, write or truncation
  of the file); every store to the node's `root`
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
* A truncation to a size `ns` inside the file (w2c) zeroes the tail
  of the page `ns` ends inside (`tmpfs_page_zero`, the bytes from
  `ns` to the page's end), cuts every page wholly past `ns` out of
  the index (`tmpfs_index_cut`), and only then stores the size, all
  in one section of the lock, so a later extension reads zeros where
  the file had bytes. The cut's section is as long as the index's
  shape, never the file's size: the frames of the one leaf that
  holds the first page past are freed in it (at most TMPFS_SLOTS),
  the leaves wholly past are taken out of the root (at most
  TMPFS_SLOTS), the first emptied of its frames (at most TMPFS_SLOTS)
  and made the root of a tree of their own, the rest moved into it;
  that tree is freed by `tmpfs_tree_free` after the release. Nothing
  is masked (INTR_OFF_MAX is as it was: each frame's free is the
  allocator's own short section).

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

`tmpfs_page_zero(n, hi, lo, z)`: the bytes of page (hi, lo) from `z`
to its end zeroed, where the page has a frame.

`w = tmpfs_index_cut(tf, n, hi, lo)`: every page at or past (hi, lo)
out of the index; `w` the tree of the leaves wholly past, NULL with
none.

## The model

A frame is a number 1..NF and 0 is NULL; `fown` is the frame
allocator's word for it (the claim a compare-and-swap, the free an
exchange, as kmalloc's in files/tmpfs_dir.lean). A frame's slots are
the words `slot[f * TMPFS_SLOTS + i]`: the model has them for every
frame, and for a page's frame they are never written or read. A
frame handed out reads as zeros (tmpfs_frame_new zeroes it), which
the model has as an invariant instead: a slot that is not NULL is a
slot of a frame that is taken. Ghost words say what the C does not
store: `fkind`, 1 for a root, 2 for a leaf, 3 for a page, 0 for a
frame that is free; and `fdirty`, the bound below which a frame's
bytes may be other than zero (0 for a frame tmpfs_frame_new hands
out, raised by a write's copy, cut by tmpfs_frame_zero, forgotten at
the free). `psize` is the node's size (files/tmpfs.c's `v->size`,
which the C stores under the node's lock, outside these functions).

## The test

Every CPU, forever, on any node 1..NN and any `hi` and `lo`, some
past the bound: finds a page under the node's lock; makes one under
it and writes bytes into it as files/tmpfs.c's write does (the size
raised to their end first, then the frame's ghost bound); detaches
the node's index under it, or truncates the file to any size (the
size shrinks: the zeroing, the cut, the size; it grows: the size
alone), and frees the tree taken out after the release. The lock is
taken through its specification (concurrency/adaptive_spec.lean). No
plain store.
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
def psizeOf (n : Expr) : Ref := Ref.at "psize" n
def fdirtyOf (f : Expr) : Ref := Ref.at "fdirty" f
def FS : Expr := .sym "FRAME_SIZE" 4096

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

/-- `tmpfs_frame_free(x)`: the frame back to the allocator, its bytes
forgotten (the next tmpfs_frame_new zeroes it). -/
def frameFree (x : String) : Stmt := .call s!"tmpfs_frame_free({x})" (seqs [
  .ghost (.xchg "_" (fkindOf (v x)) (.lit 0)),
  .ghost (.xchg "_" (fdirtyOf (v x)) (.lit 0)),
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

/-- `tmpfs_page_zero(n, hi, lo, z)`: the bytes of page (hi, lo) from
`z` to the page's end zeroed, where the page has a frame
(tmpfs_frame_zero, a primitive: the ghost `fdirty` of the frame, the
bound below which its bytes may be other than zero, becomes `z`). -/
def zeroS : Stmt :=
  .ite (.and (.lt (v "hi") SLOTS) (.lt (v "lo") SLOTS))
    (seqs [
      .load "rt" (prootOf (v "n")),
      .ite (.ne (v "rt") NONE)
        (seqs [
          .load "lf" (slotOf (v "rt") (v "hi")),
          .ite (.ne (v "lf") NONE)
            (seqs [
              .load "f" (slotOf (v "lf") (v "lo")),
              .ite (.ne (v "f") NONE)
                (.call "tmpfs_frame_zero(f, z)" (.ghost (.xchg "_" (fdirtyOf (v "f")) (v "z"))))
                .skip])
            .skip])
        .skip])
    .skip

/-- The frames of leaf `lf`'s slots from `j` to the end, each slot
cleared and then its frame freed and its charge given back. -/
def emptyFrom : Stmt :=
  .«while» (.lt (v "j") SLOTS) (seqs [
    .xchg "f" (slotOf (v "lf") (v "j")) NONE,
    .ite (.ne (v "f") NONE) (seqs [frameFree "f", uncharge]) .skip,
    .assign "j" (.add (v "j") (.lit 1))])

/-- `w = tmpfs_index_cut(tf, n, hi, lo)`: every page at or past (hi, lo)
out of the node's index, in one section of its lock whose length is
the index's shape, not the file's size: the leaf holding (hi, lo) has
its slots from `lo` cleared and their frames freed; the leaves wholly
past it are taken out of the root, the first emptied of its frames
and made the root of a tree of its own, `w`, and the rest moved into
it, each at the slot it had; `w` is the caller's to free after the
release (NULL when no leaf was past). -/
def cutS : Stmt := seqs [
  .assign "w" NONE,
  .ite (.and (.lt (v "hi") SLOTS) (.lt (v "lo") SLOTS))
    (seqs [
      .load "rt" (prootOf (v "n")),
      .ite (.ne (v "rt") NONE)
        (seqs [
          .assign "h" (v "hi"),
          .ite (.ne (v "lo") (.lit 0))
            (seqs [
              .load "lf" (slotOf (v "rt") (v "hi")),
              .ite (.ne (v "lf") NONE) (seqs [.assign "j" (v "lo"), emptyFrom]) .skip,
              .assign "h" (.add (v "hi") (.lit 1))])
            .skip,
          .«while» (.lt (v "h") SLOTS) (seqs [
            .xchg "lf" (slotOf (v "rt") (v "h")) NONE,
            .ite (.ne (v "lf") NONE)
              (.ite (.eq (v "w") NONE)
                (seqs [.assign "j" (.lit 0), emptyFrom, note "lf" 1, .assign "w" (v "lf")])
                (.xchg "_" (slotOf (v "w") (v "h")) (v "lf")))
              .skip,
            .assign "h" (.add (v "h") (.lit 1))])])
        .skip])
    .skip]

/-- What files/tmpfs.c's write does with the page `tmpfs_page_make` has
just made or found, `lf`'s slot `lo` (the model's, not emitted): bytes
`[in, in + k)` of it copied in, the size raised to their end where it
was below, and then the frame's ghost bound raised to cover them. -/
def writeBytes : Stmt := seqs [
  .load "f" (slotOf (v "lf") (v "lo")),
  .choose "in" (.lit 4096),
  .choose "k" (.lit 4097),
  .ite (.lt (.sub FS (v "in")) (v "k")) (.assign "k" (.sub FS (v "in"))) .skip,
  .assign "e" (.add (.mul (.add (.mul (v "hi") SLOTS) (v "lo")) FS) (.add (v "in") (v "k"))),
  .load "sz" (psizeOf (v "n")),
  .ite (.lt (v "sz") (v "e")) (.xchg "_" (psizeOf (v "n")) (v "e")) .skip,
  .ghost (.load "d" (fdirtyOf (v "f"))),
  .ite (.lt (v "d") (.add (v "in") (v "k"))) (.ghost (.xchg "_" (fdirtyOf (v "f")) (.add (v "in") (v "k")))) .skip]

/-- What files/tmpfs.c's truncation does under the node's lock (the
model's; the two calls are emitted): to nothing, the index detached;
to `ns` below the size, page `pg - 1`'s tail from `z` zeroed (where
`ns` is inside a page) and every page from `pg` cut, `pg` the first
page wholly past `ns`; then the size stored, last. Growing stores the
size alone. `rt` is the tree to free after the release. -/
def truncS : Stmt := seqs [
  .assign "rt" NONE,
  .choose "tr" (.lit 2),
  .ite (.eq (v "tr") (.lit 0))
    (seqs [.call "rt = tmpfs_index_detach(n)" detachS, .xchg "_" (psizeOf (v "n")) (.lit 0)])
    (.ite (.lt (v "lo") SLOTS)
      (seqs [
        .choose "z" (.lit 4096),
        .assign "pg" (.add (.mul (v "hi") SLOTS) (v "lo")),
        .ite (.eq (v "pg") (.lit 0)) (.assign "z" (.lit 0)) .skip,
        .ite (.eq (v "z") (.lit 0))
          (.assign "ns" (.mul (v "pg") FS))
          (.assign "ns" (.add (.mul (.sub (v "pg") (.lit 1)) FS) (v "z"))),
        .load "sz" (psizeOf (v "n")),
        .ite (.lt (v "ns") (v "sz"))
          (seqs [
            .ite (.ne (v "z") (.lit 0))
              (seqs [
                .assign "ph" (v "hi"),
                .assign "pl" (v "lo"),
                .ite (.eq (v "lo") (.lit 0))
                  (seqs [.assign "hi" (.sub (v "hi") (.lit 1)), .assign "lo" (.sub SLOTS (.lit 1))])
                  (.assign "lo" (.sub (v "lo") (.lit 1))),
                .call "tmpfs_page_zero(n, hi, lo, z)" zeroS,
                .assign "hi" (v "ph"),
                .assign "lo" (v "pl")])
              .skip,
            .call "w = tmpfs_index_cut(tf, n, hi, lo)" cutS,
            .assign "rt" (v "w")])
          .skip,
        .xchg "_" (psizeOf (v "n")) (v "ns")])
      .skip)]

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

def ops (acq rel : Stmt) : List Stmt := [
  -- 0: a page looked for, under the node's lock
  seqs [lockN acq, .call "f = tmpfs_page_find(n, hi, lo)" findS, unlockN rel],
  -- 1: a page made, under the node's lock, and bytes written into it
  seqs [lockN acq, .call "r = tmpfs_page_make(tf, n, hi, lo)" makeS,
        .ite (.eq (v "r") (.lit 0)) writeBytes .skip, unlockN rel],
  -- 2: a truncation under the lock, the tree it took out freed after it
  seqs [lockN acq, truncS, unlockN rel, .call "tmpfs_tree_free(tf, rt)" treeFreeS]]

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
      .br .tt 277,   -- 2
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
      .jmp 276,   -- 30
      .br (.eq (.var "op") (.lit 1)) 134,   -- 31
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
      .br (.eq (.var "r") (.lit 0)) 132,   -- 115
      .load "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))),   -- 116
      .choose "in" (.lit 4096),   -- 117
      .choose "k" (.lit 4097),   -- 118
      .br (.lt (.sub (.sym "FRAME_SIZE" 4096) (.var "in")) (.var "k")) 122,   -- 119
      .assign "k" (.sub (.sym "FRAME_SIZE" 4096) (.var "in")),   -- 120
      .jmp 122,   -- 121
      .assign "e" (.add (.mul (.add (.mul (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.var "lo")) (.sym "FRAME_SIZE" 4096)) (.add (.var "in") (.var "k"))),   -- 122
      .load "sz" (Ref.at "psize" (.var "n")),   -- 123
      .br (.lt (.var "sz") (.var "e")) 127,   -- 124
      .xchg "_" (Ref.at "psize" (.var "n")) (.var "e"),   -- 125
      .jmp 127,   -- 126
      .load "d" (Ref.at "fdirty" (.var "f")),   -- 127
      .br (.lt (.var "d") (.add (.var "in") (.var "k"))) 131,   -- 128
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.add (.var "in") (.var "k")),   -- 129
      .jmp 131,   -- 130
      .jmp 132,   -- 131
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 132
      .jmp 276,   -- 133
      .assign "l" (.var "n"),   -- 134
      .assign "me" .cpu,   -- 135
      .load "self" (Ref.at "current" (.var "me")),   -- 136
      .br .tt 143,   -- 137
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 138
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 142,   -- 139
      .jmp 143,   -- 140
      .jmp 142,   -- 141
      .jmp 137,   -- 142
      .assign "rt" (.sym "NULL" 0),   -- 143
      .choose "tr" (.lit 2),   -- 144
      .br (.eq (.var "tr") (.lit 0)) 149,   -- 145
      .xchg "rt" (Ref.at "proot" (.var "n")) (.sym "NULL" 0),   -- 146
      .xchg "_" (Ref.at "psize" (.var "n")) (.lit 0),   -- 147
      .jmp 244,   -- 148
      .br (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512)) 244,   -- 149
      .choose "z" (.lit 4096),   -- 150
      .assign "pg" (.add (.mul (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.var "lo")),   -- 151
      .br (.eq (.var "pg") (.lit 0)) 155,   -- 152
      .assign "z" (.lit 0),   -- 153
      .jmp 155,   -- 154
      .br (.eq (.var "z") (.lit 0)) 158,   -- 155
      .assign "ns" (.mul (.var "pg") (.sym "FRAME_SIZE" 4096)),   -- 156
      .jmp 159,   -- 157
      .assign "ns" (.add (.mul (.sub (.var "pg") (.lit 1)) (.sym "FRAME_SIZE" 4096)) (.var "z")),   -- 158
      .load "sz" (Ref.at "psize" (.var "n")),   -- 159
      .br (.lt (.var "ns") (.var "sz")) 242,   -- 160
      .br (.ne (.var "z") (.lit 0)) 184,   -- 161
      .assign "ph" (.var "hi"),   -- 162
      .assign "pl" (.var "lo"),   -- 163
      .br (.eq (.var "lo") (.lit 0)) 168,   -- 164
      .assign "hi" (.sub (.var "hi") (.lit 1)),   -- 165
      .assign "lo" (.sub (.sym "TMPFS_SLOTS" 512) (.lit 1)),   -- 166
      .jmp 169,   -- 167
      .assign "lo" (.sub (.var "lo") (.lit 1)),   -- 168
      .br (.and (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512))) 181,   -- 169
      .load "rt" (Ref.at "proot" (.var "n")),   -- 170
      .br (.ne (.var "rt") (.sym "NULL" 0)) 180,   -- 171
      .load "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))),   -- 172
      .br (.ne (.var "lf") (.sym "NULL" 0)) 179,   -- 173
      .load "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))),   -- 174
      .br (.ne (.var "f") (.sym "NULL" 0)) 178,   -- 175
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.var "z"),   -- 176
      .jmp 178,   -- 177
      .jmp 179,   -- 178
      .jmp 180,   -- 179
      .jmp 181,   -- 180
      .assign "hi" (.var "ph"),   -- 181
      .assign "lo" (.var "pl"),   -- 182
      .jmp 184,   -- 183
      .assign "w" (.sym "NULL" 0),   -- 184
      .br (.and (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512))) 240,   -- 185
      .load "rt" (Ref.at "proot" (.var "n")),   -- 186
      .br (.ne (.var "rt") (.sym "NULL" 0)) 239,   -- 187
      .assign "h" (.var "hi"),   -- 188
      .br (.ne (.var "lo") (.lit 0)) 211,   -- 189
      .load "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))),   -- 190
      .br (.ne (.var "lf") (.sym "NULL" 0)) 209,   -- 191
      .assign "j" (.var "lo"),   -- 192
      .br (.lt (.var "j") (.sym "TMPFS_SLOTS" 512)) 208,   -- 193
      .xchg "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "j"))) (.sym "NULL" 0),   -- 194
      .br (.ne (.var "f") (.sym "NULL" 0)) 206,   -- 195
      .xchg "_" (Ref.at "fkind" (.var "f")) (.lit 0),   -- 196
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.lit 0),   -- 197
      .xchg "_" (Ref.at "fown" (.var "f")) (.lit 0),   -- 198
      .load "u" (Ref.at "used" (.var "tf")),   -- 199
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 200
      .br (.ne (.var "c") (.var "u")) 205,   -- 201
      .assign "u" (.var "c"),   -- 202
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 203
      .jmp 201,   -- 204
      .jmp 206,   -- 205
      .assign "j" (.add (.var "j") (.lit 1)),   -- 206
      .jmp 193,   -- 207
      .jmp 209,   -- 208
      .assign "h" (.add (.var "hi") (.lit 1)),   -- 209
      .jmp 211,   -- 210
      .br (.lt (.var "h") (.sym "TMPFS_SLOTS" 512)) 238,   -- 211
      .xchg "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "h"))) (.sym "NULL" 0),   -- 212
      .br (.ne (.var "lf") (.sym "NULL" 0)) 236,   -- 213
      .br (.eq (.var "w") (.sym "NULL" 0)) 234,   -- 214
      .assign "j" (.lit 0),   -- 215
      .br (.lt (.var "j") (.sym "TMPFS_SLOTS" 512)) 231,   -- 216
      .xchg "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "j"))) (.sym "NULL" 0),   -- 217
      .br (.ne (.var "f") (.sym "NULL" 0)) 229,   -- 218
      .xchg "_" (Ref.at "fkind" (.var "f")) (.lit 0),   -- 219
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.lit 0),   -- 220
      .xchg "_" (Ref.at "fown" (.var "f")) (.lit 0),   -- 221
      .load "u" (Ref.at "used" (.var "tf")),   -- 222
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 223
      .br (.ne (.var "c") (.var "u")) 228,   -- 224
      .assign "u" (.var "c"),   -- 225
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 226
      .jmp 224,   -- 227
      .jmp 229,   -- 228
      .assign "j" (.add (.var "j") (.lit 1)),   -- 229
      .jmp 216,   -- 230
      .xchg "_" (Ref.at "fkind" (.var "lf")) (.lit 1),   -- 231
      .assign "w" (.var "lf"),   -- 232
      .jmp 235,   -- 233
      .xchg "_" (Ref.at "slot" (.add (.mul (.var "w") (.sym "TMPFS_SLOTS" 512)) (.var "h"))) (.var "lf"),   -- 234
      .jmp 236,   -- 235
      .assign "h" (.add (.var "h") (.lit 1)),   -- 236
      .jmp 211,   -- 237
      .jmp 239,   -- 238
      .jmp 240,   -- 239
      .assign "rt" (.var "w"),   -- 240
      .jmp 242,   -- 241
      .xchg "_" (Ref.at "psize" (.var "n")) (.var "ns"),   -- 242
      .jmp 244,   -- 243
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 244
      .br (.ne (.var "rt") (.sym "NULL" 0)) 276,   -- 245
      .assign "hi" (.lit 0),   -- 246
      .br (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) 272,   -- 247
      .xchg "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))) (.sym "NULL" 0),   -- 248
      .br (.ne (.var "lf") (.sym "NULL" 0)) 270,   -- 249
      .assign "lo" (.lit 0),   -- 250
      .br (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512)) 266,   -- 251
      .xchg "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))) (.sym "NULL" 0),   -- 252
      .br (.ne (.var "f") (.sym "NULL" 0)) 264,   -- 253
      .xchg "_" (Ref.at "fkind" (.var "f")) (.lit 0),   -- 254
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.lit 0),   -- 255
      .xchg "_" (Ref.at "fown" (.var "f")) (.lit 0),   -- 256
      .load "u" (Ref.at "used" (.var "tf")),   -- 257
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 258
      .br (.ne (.var "c") (.var "u")) 263,   -- 259
      .assign "u" (.var "c"),   -- 260
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 261
      .jmp 259,   -- 262
      .jmp 264,   -- 263
      .assign "lo" (.add (.var "lo") (.lit 1)),   -- 264
      .jmp 251,   -- 265
      .xchg "_" (Ref.at "fkind" (.var "lf")) (.lit 0),   -- 266
      .xchg "_" (Ref.at "fdirty" (.var "lf")) (.lit 0),   -- 267
      .xchg "_" (Ref.at "fown" (.var "lf")) (.lit 0),   -- 268
      .jmp 270,   -- 269
      .assign "hi" (.add (.var "hi") (.lit 1)),   -- 270
      .jmp 247,   -- 271
      .xchg "_" (Ref.at "fkind" (.var "rt")) (.lit 0),   -- 272
      .xchg "_" (Ref.at "fdirty" (.var "rt")) (.lit 0),   -- 273
      .xchg "_" (Ref.at "fown" (.var "rt")) (.lit 0),   -- 274
      .jmp 276,   -- 275
      .jmp 2   -- 276
    ] := by
  decide

end Files.TmpfsPages
