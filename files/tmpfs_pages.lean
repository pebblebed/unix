-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/tmpfs_pages.lean

A tmpfs file's pages (PLAN.md, w2b and w2c; doc/tmpfs-survey.md,
section 3): the program. Seven functions, emitted as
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
  by the caller around every function but `tmpfs_tree_free` and `tmpfs_resize`
  (files/tmpfs.c takes it for one whole read, write or truncation
  of the file); every store to the node's `root`
  and to a slot of a frame of its index is an exchange made under it.
* A page takes a unit from `room` by compare-and-swap before raising
  `used`. A return takes down `used` before adding the unit back.
  A shrinking remount competes for room on that same word. A growing
  one publishes the higher limit before giving out the difference.
  So `used` never exceeds the published limit, even in the middle of
  any of these transfers. The index's own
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

`r = tmpfs_resize(tf, goal)`: set the page limit to goal, or report
ERR(EINVAL) and give back all capacity reserved by this call. The C
caller serializes remounts. The model allows even concurrent resizes.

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
taken through its specification (concurrency/adaptive_spec.lean).
Between operations each CPU may also resize the mount. No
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
def roomOf (tf : Expr) : Ref := Ref.at "room" tf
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
  .load "u" (roomOf (v "tf")),
  .assign "ok" (.lit 0),
  .«while» (.and (.eq (v "ok") (.lit 0)) (.eq (v "r") (.lit 0)))
    (.ite (.lt (.lit 0) (v "u"))
      (seqs [.cas "c" (roomOf (v "tf")) (v "u") (.sub (v "u") (.lit 1)),
             .ite (.eq (v "c") (v "u"))
               (.seq (.fetchAdd "_" (usedOf (v "tf")) (.lit 1)) (.assign "ok" (.lit 1)))
               (.assign "u" (v "c"))])
      (.assign "r" errENOSPC))]

/-- One page's charge given back. -/
def uncharge : Stmt := seqs [
  .load "u" (usedOf (v "tf")),
  .cas "c" (usedOf (v "tf")) (v "u") (.sub (v "u") (.lit 1)),
  .«while» (.ne (v "c") (v "u"))
    (.seq (.assign "u" (v "c")) (.cas "c" (usedOf (v "tf")) (v "u") (.sub (v "u") (.lit 1)))),
  .fetchAdd "_" (roomOf (v "tf")) (.lit 1)]

def resizeTries : Expr := .sym "TMPFS_RESIZE_TRIES" 8

/-- Withdraw the difference before shrinking. A failed CAS also
samples room, including on the last try. On persistent contention
take the balance once, possibly too little, and repay by addition
so a concurrent free is kept. A losing publication repays everything.
The test of take + goal also guards the subtraction after success. -/
def resizeS : Stmt :=
  let enough := Cond.or (.lt (v "need") (v "avail")) (.eq (v "need") (v "avail"))
  let retry := Cond.and (.eq (v "take") (.lit 0)) enough
  let total := Expr.add (v "take") (v "goal")
  seqs [
    .load "prior" (limitOf (v "tf")),
    .assign "take" (.lit 0),
    .ite (.lt (v "goal") (v "prior"))
      (seqs [
        .assign "need" (.sub (v "prior") (v "goal")),
        .load "avail" (roomOf (v "tf")),
        .assign "tries" (.lit 0),
        .«while» (.and retry (.lt (v "tries") resizeTries)) (seqs [
          .cas "seen" (roomOf (v "tf")) (v "avail") (.sub (v "avail") (v "need")),
          .ite (.eq (v "seen") (v "avail"))
            (.assign "take" (v "need"))
            (.assign "avail" (v "seen")),
          .assign "tries" (.add (v "tries") (.lit 1))]),
        .ite retry (.xchg "take" (roomOf (v "tf")) (.lit 0)) .skip])
      .skip,
    .assign "r" (.sym "ERR(EINVAL)" (2 ^ 64 - 22)),
    .ite (.or (.lt (v "prior") total) (.eq (v "prior") total))
      (seqs [
        .cas "seen" (limitOf (v "tf")) (v "prior") (v "goal"),
        .ite (.eq (v "seen") (v "prior"))
          (.seq (.assign "take" (.sub total (v "prior"))) (.assign "r" (.lit 0)))
          .skip])
      .skip,
    .ite (.ne (v "take") (.lit 0)) (.fetchAdd "_" (roomOf (v "tf")) (v "take")) .skip]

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
    opChain 0 (ops acq rel),
    .choose "resize" (.lit 2),
    .ite (.ne (v "resize") (.lit 0))
      (.seq (.choose "goal" (.lit (2 ^ 64))) (.call "r = tmpfs_resize(tf, goal)" resizeS)) .skip]))

/-- The program the invariant is proved of: the lock's
specification for its bodies. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 314,   -- 2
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
      .jmp 280,   -- 30
      .br (.eq (.var "op") (.lit 1)) 135,   -- 31
      .assign "l" (.var "n"),   -- 32
      .assign "me" .cpu,   -- 33
      .load "self" (Ref.at "current" (.var "me")),   -- 34
      .br .tt 41,   -- 35
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 36
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 40,   -- 37
      .jmp 41,   -- 38
      .jmp 40,   -- 39
      .jmp 35,   -- 40
      .br (.and (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512))) 115,   -- 41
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
      .br (.eq (.var "r") (.lit 0)) 114,   -- 58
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
      .br (.eq (.var "r") (.lit 0)) 113,   -- 74
      .load "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))),   -- 75
      .br (.eq (.var "f") (.sym "NULL" 0)) 112,   -- 76
      .load "u" (Ref.at "room" (.var "tf")),   -- 77
      .assign "ok" (.lit 0),   -- 78
      .br (.and (.eq (.var "ok") (.lit 0)) (.eq (.var "r") (.lit 0))) 90,   -- 79
      .br (.lt (.lit 0) (.var "u")) 88,   -- 80
      .cas "c" (Ref.at "room" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 81
      .br (.eq (.var "c") (.var "u")) 86,   -- 82
      .fetchAdd "_" (Ref.at "used" (.var "tf")) (.lit 1),   -- 83
      .assign "ok" (.lit 1),   -- 84
      .jmp 87,   -- 85
      .assign "u" (.var "c"),   -- 86
      .jmp 89,   -- 87
      .assign "r" (.sym "ERR(ENOSPC)" 18446744073709551588),   -- 88
      .jmp 79,   -- 89
      .br (.eq (.var "r") (.lit 0)) 111,   -- 90
      .choose "f" (.lit 5),   -- 91
      .br (.ne (.var "f") (.sym "NULL" 0)) 98,   -- 92
      .cas "ok" (Ref.at "fown" (.var "f")) (.lit 0) (.lit 1),   -- 93
      .br (.ne (.var "ok") (.lit 0)) 97,   -- 94
      .assign "f" (.sym "NULL" 0),   -- 95
      .jmp 97,   -- 96
      .jmp 98,   -- 97
      .br (.eq (.var "f") (.sym "NULL" 0)) 108,   -- 98
      .load "u" (Ref.at "used" (.var "tf")),   -- 99
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 100
      .br (.ne (.var "c") (.var "u")) 105,   -- 101
      .assign "u" (.var "c"),   -- 102
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 103
      .jmp 101,   -- 104
      .fetchAdd "_" (Ref.at "room" (.var "tf")) (.lit 1),   -- 105
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 106
      .jmp 110,   -- 107
      .xchg "_" (Ref.at "fkind" (.var "f")) (.lit 3),   -- 108
      .xchg "_" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))) (.var "f"),   -- 109
      .jmp 111,   -- 110
      .jmp 112,   -- 111
      .jmp 113,   -- 112
      .jmp 114,   -- 113
      .jmp 116,   -- 114
      .assign "r" (.sym "ERR(EFBIG)" 18446744073709551589),   -- 115
      .br (.eq (.var "r") (.lit 0)) 133,   -- 116
      .load "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))),   -- 117
      .choose "in" (.lit 4096),   -- 118
      .choose "k" (.lit 4097),   -- 119
      .br (.lt (.sub (.sym "FRAME_SIZE" 4096) (.var "in")) (.var "k")) 123,   -- 120
      .assign "k" (.sub (.sym "FRAME_SIZE" 4096) (.var "in")),   -- 121
      .jmp 123,   -- 122
      .assign "e" (.add (.mul (.add (.mul (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.var "lo")) (.sym "FRAME_SIZE" 4096)) (.add (.var "in") (.var "k"))),   -- 123
      .load "sz" (Ref.at "psize" (.var "n")),   -- 124
      .br (.lt (.var "sz") (.var "e")) 128,   -- 125
      .xchg "_" (Ref.at "psize" (.var "n")) (.var "e"),   -- 126
      .jmp 128,   -- 127
      .load "d" (Ref.at "fdirty" (.var "f")),   -- 128
      .br (.lt (.var "d") (.add (.var "in") (.var "k"))) 132,   -- 129
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.add (.var "in") (.var "k")),   -- 130
      .jmp 132,   -- 131
      .jmp 133,   -- 132
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 133
      .jmp 280,   -- 134
      .assign "l" (.var "n"),   -- 135
      .assign "me" .cpu,   -- 136
      .load "self" (Ref.at "current" (.var "me")),   -- 137
      .br .tt 144,   -- 138
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 139
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 143,   -- 140
      .jmp 144,   -- 141
      .jmp 143,   -- 142
      .jmp 138,   -- 143
      .assign "rt" (.sym "NULL" 0),   -- 144
      .choose "tr" (.lit 2),   -- 145
      .br (.eq (.var "tr") (.lit 0)) 150,   -- 146
      .xchg "rt" (Ref.at "proot" (.var "n")) (.sym "NULL" 0),   -- 147
      .xchg "_" (Ref.at "psize" (.var "n")) (.lit 0),   -- 148
      .jmp 247,   -- 149
      .br (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512)) 247,   -- 150
      .choose "z" (.lit 4096),   -- 151
      .assign "pg" (.add (.mul (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.var "lo")),   -- 152
      .br (.eq (.var "pg") (.lit 0)) 156,   -- 153
      .assign "z" (.lit 0),   -- 154
      .jmp 156,   -- 155
      .br (.eq (.var "z") (.lit 0)) 159,   -- 156
      .assign "ns" (.mul (.var "pg") (.sym "FRAME_SIZE" 4096)),   -- 157
      .jmp 160,   -- 158
      .assign "ns" (.add (.mul (.sub (.var "pg") (.lit 1)) (.sym "FRAME_SIZE" 4096)) (.var "z")),   -- 159
      .load "sz" (Ref.at "psize" (.var "n")),   -- 160
      .br (.lt (.var "ns") (.var "sz")) 245,   -- 161
      .br (.ne (.var "z") (.lit 0)) 185,   -- 162
      .assign "ph" (.var "hi"),   -- 163
      .assign "pl" (.var "lo"),   -- 164
      .br (.eq (.var "lo") (.lit 0)) 169,   -- 165
      .assign "hi" (.sub (.var "hi") (.lit 1)),   -- 166
      .assign "lo" (.sub (.sym "TMPFS_SLOTS" 512) (.lit 1)),   -- 167
      .jmp 170,   -- 168
      .assign "lo" (.sub (.var "lo") (.lit 1)),   -- 169
      .br (.and (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512))) 182,   -- 170
      .load "rt" (Ref.at "proot" (.var "n")),   -- 171
      .br (.ne (.var "rt") (.sym "NULL" 0)) 181,   -- 172
      .load "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))),   -- 173
      .br (.ne (.var "lf") (.sym "NULL" 0)) 180,   -- 174
      .load "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))),   -- 175
      .br (.ne (.var "f") (.sym "NULL" 0)) 179,   -- 176
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.var "z"),   -- 177
      .jmp 179,   -- 178
      .jmp 180,   -- 179
      .jmp 181,   -- 180
      .jmp 182,   -- 181
      .assign "hi" (.var "ph"),   -- 182
      .assign "lo" (.var "pl"),   -- 183
      .jmp 185,   -- 184
      .assign "w" (.sym "NULL" 0),   -- 185
      .br (.and (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512))) 243,   -- 186
      .load "rt" (Ref.at "proot" (.var "n")),   -- 187
      .br (.ne (.var "rt") (.sym "NULL" 0)) 242,   -- 188
      .assign "h" (.var "hi"),   -- 189
      .br (.ne (.var "lo") (.lit 0)) 213,   -- 190
      .load "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))),   -- 191
      .br (.ne (.var "lf") (.sym "NULL" 0)) 211,   -- 192
      .assign "j" (.var "lo"),   -- 193
      .br (.lt (.var "j") (.sym "TMPFS_SLOTS" 512)) 210,   -- 194
      .xchg "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "j"))) (.sym "NULL" 0),   -- 195
      .br (.ne (.var "f") (.sym "NULL" 0)) 208,   -- 196
      .xchg "_" (Ref.at "fkind" (.var "f")) (.lit 0),   -- 197
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.lit 0),   -- 198
      .xchg "_" (Ref.at "fown" (.var "f")) (.lit 0),   -- 199
      .load "u" (Ref.at "used" (.var "tf")),   -- 200
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 201
      .br (.ne (.var "c") (.var "u")) 206,   -- 202
      .assign "u" (.var "c"),   -- 203
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 204
      .jmp 202,   -- 205
      .fetchAdd "_" (Ref.at "room" (.var "tf")) (.lit 1),   -- 206
      .jmp 208,   -- 207
      .assign "j" (.add (.var "j") (.lit 1)),   -- 208
      .jmp 194,   -- 209
      .jmp 211,   -- 210
      .assign "h" (.add (.var "hi") (.lit 1)),   -- 211
      .jmp 213,   -- 212
      .br (.lt (.var "h") (.sym "TMPFS_SLOTS" 512)) 241,   -- 213
      .xchg "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "h"))) (.sym "NULL" 0),   -- 214
      .br (.ne (.var "lf") (.sym "NULL" 0)) 239,   -- 215
      .br (.eq (.var "w") (.sym "NULL" 0)) 237,   -- 216
      .assign "j" (.lit 0),   -- 217
      .br (.lt (.var "j") (.sym "TMPFS_SLOTS" 512)) 234,   -- 218
      .xchg "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "j"))) (.sym "NULL" 0),   -- 219
      .br (.ne (.var "f") (.sym "NULL" 0)) 232,   -- 220
      .xchg "_" (Ref.at "fkind" (.var "f")) (.lit 0),   -- 221
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.lit 0),   -- 222
      .xchg "_" (Ref.at "fown" (.var "f")) (.lit 0),   -- 223
      .load "u" (Ref.at "used" (.var "tf")),   -- 224
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 225
      .br (.ne (.var "c") (.var "u")) 230,   -- 226
      .assign "u" (.var "c"),   -- 227
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 228
      .jmp 226,   -- 229
      .fetchAdd "_" (Ref.at "room" (.var "tf")) (.lit 1),   -- 230
      .jmp 232,   -- 231
      .assign "j" (.add (.var "j") (.lit 1)),   -- 232
      .jmp 218,   -- 233
      .xchg "_" (Ref.at "fkind" (.var "lf")) (.lit 1),   -- 234
      .assign "w" (.var "lf"),   -- 235
      .jmp 238,   -- 236
      .xchg "_" (Ref.at "slot" (.add (.mul (.var "w") (.sym "TMPFS_SLOTS" 512)) (.var "h"))) (.var "lf"),   -- 237
      .jmp 239,   -- 238
      .assign "h" (.add (.var "h") (.lit 1)),   -- 239
      .jmp 213,   -- 240
      .jmp 242,   -- 241
      .jmp 243,   -- 242
      .assign "rt" (.var "w"),   -- 243
      .jmp 245,   -- 244
      .xchg "_" (Ref.at "psize" (.var "n")) (.var "ns"),   -- 245
      .jmp 247,   -- 246
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 247
      .br (.ne (.var "rt") (.sym "NULL" 0)) 280,   -- 248
      .assign "hi" (.lit 0),   -- 249
      .br (.lt (.var "hi") (.sym "TMPFS_SLOTS" 512)) 276,   -- 250
      .xchg "lf" (Ref.at "slot" (.add (.mul (.var "rt") (.sym "TMPFS_SLOTS" 512)) (.var "hi"))) (.sym "NULL" 0),   -- 251
      .br (.ne (.var "lf") (.sym "NULL" 0)) 274,   -- 252
      .assign "lo" (.lit 0),   -- 253
      .br (.lt (.var "lo") (.sym "TMPFS_SLOTS" 512)) 270,   -- 254
      .xchg "f" (Ref.at "slot" (.add (.mul (.var "lf") (.sym "TMPFS_SLOTS" 512)) (.var "lo"))) (.sym "NULL" 0),   -- 255
      .br (.ne (.var "f") (.sym "NULL" 0)) 268,   -- 256
      .xchg "_" (Ref.at "fkind" (.var "f")) (.lit 0),   -- 257
      .xchg "_" (Ref.at "fdirty" (.var "f")) (.lit 0),   -- 258
      .xchg "_" (Ref.at "fown" (.var "f")) (.lit 0),   -- 259
      .load "u" (Ref.at "used" (.var "tf")),   -- 260
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 261
      .br (.ne (.var "c") (.var "u")) 266,   -- 262
      .assign "u" (.var "c"),   -- 263
      .cas "c" (Ref.at "used" (.var "tf")) (.var "u") (.sub (.var "u") (.lit 1)),   -- 264
      .jmp 262,   -- 265
      .fetchAdd "_" (Ref.at "room" (.var "tf")) (.lit 1),   -- 266
      .jmp 268,   -- 267
      .assign "lo" (.add (.var "lo") (.lit 1)),   -- 268
      .jmp 254,   -- 269
      .xchg "_" (Ref.at "fkind" (.var "lf")) (.lit 0),   -- 270
      .xchg "_" (Ref.at "fdirty" (.var "lf")) (.lit 0),   -- 271
      .xchg "_" (Ref.at "fown" (.var "lf")) (.lit 0),   -- 272
      .jmp 274,   -- 273
      .assign "hi" (.add (.var "hi") (.lit 1)),   -- 274
      .jmp 250,   -- 275
      .xchg "_" (Ref.at "fkind" (.var "rt")) (.lit 0),   -- 276
      .xchg "_" (Ref.at "fdirty" (.var "rt")) (.lit 0),   -- 277
      .xchg "_" (Ref.at "fown" (.var "rt")) (.lit 0),   -- 278
      .jmp 280,   -- 279
      .choose "resize" (.lit 2),   -- 280
      .br (.ne (.var "resize") (.lit 0)) 313,   -- 281
      .choose "goal" (.lit 18446744073709551616),   -- 282
      .load "prior" (Ref.at "limit" (.var "tf")),   -- 283
      .assign "take" (.lit 0),   -- 284
      .br (.lt (.var "goal") (.var "prior")) 301,   -- 285
      .assign "need" (.sub (.var "prior") (.var "goal")),   -- 286
      .load "avail" (Ref.at "room" (.var "tf")),   -- 287
      .assign "tries" (.lit 0),   -- 288
      .br (.and (.and (.eq (.var "take") (.lit 0)) (.or (.lt (.var "need") (.var "avail")) (.eq (.var "need") (.var "avail")))) (.lt (.var "tries") (.sym "TMPFS_RESIZE_TRIES" 8))) 297,   -- 289
      .cas "seen" (Ref.at "room" (.var "tf")) (.var "avail") (.sub (.var "avail") (.var "need")),   -- 290
      .br (.eq (.var "seen") (.var "avail")) 294,   -- 291
      .assign "take" (.var "need"),   -- 292
      .jmp 295,   -- 293
      .assign "avail" (.var "seen"),   -- 294
      .assign "tries" (.add (.var "tries") (.lit 1)),   -- 295
      .jmp 289,   -- 296
      .br (.and (.eq (.var "take") (.lit 0)) (.or (.lt (.var "need") (.var "avail")) (.eq (.var "need") (.var "avail")))) 300,   -- 297
      .xchg "take" (Ref.at "room" (.var "tf")) (.lit 0),   -- 298
      .jmp 300,   -- 299
      .jmp 301,   -- 300
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 301
      .br (.or (.lt (.var "prior") (.add (.var "take") (.var "goal"))) (.eq (.var "prior") (.add (.var "take") (.var "goal")))) 309,   -- 302
      .cas "seen" (Ref.at "limit" (.var "tf")) (.var "prior") (.var "goal"),   -- 303
      .br (.eq (.var "seen") (.var "prior")) 308,   -- 304
      .assign "take" (.sub (.add (.var "take") (.var "goal")) (.var "prior")),   -- 305
      .assign "r" (.lit 0),   -- 306
      .jmp 308,   -- 307
      .jmp 309,   -- 308
      .br (.ne (.var "take") (.lit 0)) 312,   -- 309
      .fetchAdd "_" (Ref.at "room" (.var "tf")) (.var "take"),   -- 310
      .jmp 312,   -- 311
      .jmp 313,   -- 312
      .jmp 2   -- 313
    ] := by
  decide

end Files.TmpfsPages
