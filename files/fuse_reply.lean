-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem

/-!
# files/fuse_reply.lean

A FUSE daemon's replies, read (PLAN.md, u1e; doc/fuse-survey.md,
section 2, "What is trusted of the daemon: nothing"). The connection
(files/fuse.lean) hands the filesystem a reply's bytes and their
count; it has checked only that they fit the buffer. Every byte of a
reply the kernel looks at is looked at here: one function a reply
shape, emitted as files/fuse_reply.c by fuse_reply_gen.lean, called
by files/fuse_node_glue.c with the buffer the reply was copied into
and the count the connection gave. The proofs are
files/fuse_reply_run.lean's: what is read is inside the count, a
reply of another length than its shape's is refused whole (never
read short), and the walk over a directory's records ends.

The shapes (Linux 6.12's include/uapi/linux/fuse.h, protocol 7.31 as
INIT offers it; the offsets are that header's):

* `fuse_reply_entry`: LOOKUP's struct fuse_entry_out, 128 bytes: the
  node id and, from byte 40, the attributes. A node id of 0 is "no
  such name" (the reference kernel's reading: ENOENT), answered with
  no look at the attributes; 1 is the root, which is no directory's
  child (refused, as the reference kernel refuses it).
* `fuse_reply_attr`: GETATTR's struct fuse_attr_out, 104 bytes, the
  attributes from byte 16.
* `fuse_reply_open`: OPEN's and OPENDIR's struct fuse_open_out, 16
  bytes: the file handle and open flags.
* `fuse_reply_init`: INIT's struct fuse_init_out, 64 bytes: major 7
  and a minor of 23 or more (the first whose structure is the 64
  bytes), max_write.
* `fuse_reply_statfs`: STATFS's struct fuse_statfs_out, 80 bytes:
  struct fuse_kstatfs's five counts and its bsize, namelen and
  frsize, taken as they are (the reference kernel copies them
  unchecked: they are numbers the caller reads, not sizes the kernel
  uses).
* `fuse_reply_write`: WRITE's 8 bytes, a count at most the payload and padding.
* `fuse_reply_read`: READ's bytes: no more than were asked for.
* `fuse_reply_dirents`: READDIR's stream of struct fuse_dirent, each
  24 bytes, a name of 1 to NAME_MAX bytes with no '/' and no NUL,
  and padding to a multiple of 8. A whole record, padding included,
  lies inside the reply or the reply is refused: no record is cut
  short and no byte is left over. Each record is handed to
  `dirent_pack` (files/pack.c, emitted from files/pack.lean), which
  writes it into the caller's getdents64 buffer or says it does not
  fit; the walk stops at the first that does not.

The attributes are refused when the mode's file type is none of the
seven or the size is past INT64_MAX (the reference kernel's
fuse_invalid_attr). The answer of each function is `err`, 0 or 1; 1
is EIO to the caller, and what `o` holds then is meaningless.

The model's words: `r8`, `r32`, `r64` at an address are the byte,
the 32-bit and the 64-bit little-endian word there (files/
fuse_reply_prims.h); `o_*` at `o` the caller's result fields. The
reply's buffer and the result are the calling thread's own, so one
CPU runs each function alone (files/fuse_reply_run.lean).
-/

set_option warningAsError true

namespace Files.FuseReply
open Model

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def v (x : String) : Expr := .var x
def n (k : Nat) : Expr := .lit k
def set (x : String) (e : Expr) : Stmt := .assign x e

/-- The reply's byte `k`: the address `p + k`. -/
def at_ (k : Nat) : Expr := .add (v "p") (n k)

/-- A field of a reply: the local it is read into, its offset and
its width in bytes (4 or 8). -/
structure Fld where
  name : String
  off : Nat
  w : Nat

def rname (w : Nat) : String := if w = 4 then "r32" else "r64"

def ld (base : Nat) (f : Fld) : Stmt := .load f.name (Ref.at (rname f.w) (at_ (base + f.off)))
def st (f : Fld) : Stmt := .store (Ref.at s!"o_{f.name}" (v "o")) (v f.name)

/-- Refuse: out, `err` still the 1 it was given at the start. -/
def refuse : Stmt := .ret

/-- A fixed shape: `err = 1`; then, only where the reply's length is
the shape's, the body, whose last statement is `err = 0`. A reply of
any other length is refused with none of it read. -/
def shape (name : String) (size : Nat) (body : List Stmt) : Stmt :=
  .block (seqs [set "err" (n 1),
    .ite (.eq (v "len") (.sym name size)) (seqs (body ++ [set "err" (n 0)])) .skip])

/-! ## The attributes -/

/-- struct fuse_attr, but its last word (flags). -/
def attrFlds : List Fld := [
  ⟨"ino", 0, 8⟩, ⟨"size", 8, 8⟩, ⟨"blocks", 16, 8⟩, ⟨"atime", 24, 8⟩, ⟨"mtime", 32, 8⟩, ⟨"ctime", 40, 8⟩,
  ⟨"atimensec", 48, 4⟩, ⟨"mtimensec", 52, 4⟩, ⟨"ctimensec", 56, 4⟩, ⟨"mode", 60, 4⟩, ⟨"nlink", 64, 4⟩,
  ⟨"uid", 68, 4⟩, ⟨"gid", 72, 4⟩, ⟨"rdev", 76, 4⟩, ⟨"blksize", 80, 4⟩]

/-- The file type bits of `mode` (S_IFMT): its bits 12 to 15. -/
def ftype : Expr := .sub (.mod (v "mode") (n 65536)) (.mod (v "mode") (n 4096))

/-- fuse_valid_type: a socket, regular file, directory, link,
character or block device, or FIFO. -/
def validType : Cond :=
  [32768, 16384, 40960, 8192, 24576, 4096].foldl (fun acc t => .or acc (.eq (v "ft") (n t)))
    (.eq (v "ft") (n 49152))

/-- The attributes at byte `base`, read, checked and stored. -/
def attrS (base : Nat) : List Stmt :=
  attrFlds.map (ld base) ++
  [set "ft" ftype,
   .ite validType .skip refuse,
   .ite (.lt (v "size") (.sym "FUSE_SIZE_LIMIT" (2 ^ 63))) .skip refuse] ++
  attrFlds.map st

/-! ## The fixed shapes -/

def nodeid : Fld := ⟨"nodeid", 0, 8⟩

def entryS : Stmt := shape "FUSE_ENTRY_OUT_SIZE" 128 (
  [ld 0 nodeid, st nodeid,
   .ite (.eq (v "nodeid") (n 0)) (seqs [set "err" (n 0), .ret]) .skip,
   .ite (.eq (v "nodeid") (.sym "FUSE_ROOT_ID" 1)) refuse .skip] ++
  attrS 40)

def attrOutS : Stmt := shape "FUSE_ATTR_OUT_SIZE" 104 (attrS 16)

def fh : Fld := ⟨"fh", 0, 8⟩

def openFlags : Fld := ⟨"open_flags", 8, 4⟩

def openS : Stmt := shape "FUSE_OPEN_OUT_SIZE" 16
  [ld 0 fh, st fh, ld 0 openFlags, st openFlags]

def initFlds : List Fld := [⟨"major", 0, 4⟩, ⟨"minor", 4, 4⟩, ⟨"max_write", 20, 4⟩]

def initS : Stmt := shape "FUSE_INIT_OUT_SIZE" 64 (
  initFlds.map (ld 0) ++
  [.ite (.and (.eq (v "major") (.sym "FUSE_KERNEL_VERSION" 7)) (.lt (.sym "FUSE_MINOR_MIN - 1" 22) (v "minor")))
     .skip refuse] ++
  initFlds.map st)

/-- struct fuse_kstatfs, but its padding and spare words. -/
def statfsFlds : List Fld := [
  ⟨"blocks", 0, 8⟩, ⟨"bfree", 8, 8⟩, ⟨"bavail", 16, 8⟩, ⟨"files", 24, 8⟩, ⟨"ffree", 32, 8⟩,
  ⟨"bsize", 40, 4⟩, ⟨"namelen", 44, 4⟩, ⟨"frsize", 48, 4⟩]

def statfsS : Stmt := shape "FUSE_STATFS_OUT_SIZE" 80 (statfsFlds.map (ld 0) ++ statfsFlds.map st)

def writeS : Stmt := shape "FUSE_WRITE_OUT_SIZE" 8 [
  ld 0 ⟨"size", 0, 4⟩,
  .ite (.lt (v "n") (v "size")) refuse .skip,
  .store (Ref.at "written" (v "written")) (v "size")]

/-- READ's reply: `len` bytes for `n` asked. -/
def readS : Stmt :=
  .ite (.lt (v "n") (v "len")) (set "err" (n 1)) (set "err" (n 0))

/-! ## The directory stream -/

def nameMax : Expr := .sym "NAME_MAX" 255
/-- struct fuse_dirent's fixed part: ino, off, namelen, type. -/
def direntHdr : Expr := .sym "FUSE_DIRENT_HDR" 24

/-- The record at `i`: its address. -/
def rec_ (k : Nat) : Expr := .add (v "p") (.add (v "i") (n k))

/-- What the walk leaves: the bytes packed, the directory position
after the last record packed, and whether a record did not fit. -/
def dirOuts : List Stmt := [
  .store (Ref.at "o_done" (v "o")) (v "done"),
  .store (Ref.at "o_pos" (v "o")) (v "pos"),
  .store (Ref.at "o_full" (v "o")) (v "full")]

def leave (e : Nat) : Stmt := seqs ([set "err" (n e)] ++ dirOuts ++ [.ret])

def packCall : String :=
  "r = dirent_pack(buf, done, n, ino, off, type, (const char *)p + i + FUSE_DIRENT_HDR, nl)"

/-- One record: its header inside what is left, a name of 1 to
NAME_MAX bytes, the padded record inside what is left, no '/' and
no NUL in the name; then packed, and the walk moves past it. -/
def dirBody : Stmt := seqs [
  .ite (.lt (.sub (v "len") (v "i")) direntHdr) (leave 1) .skip,
  .load "ino" (Ref.at "r64" (rec_ 0)),
  .load "off" (Ref.at "r64" (rec_ 8)),
  .load "nl" (Ref.at "r32" (rec_ 16)),
  .load "type" (Ref.at "r32" (rec_ 20)),
  .ite (.or (.eq (v "nl") (n 0)) (.lt nameMax (v "nl"))) (leave 1) .skip,
  set "pad" (.sub (.add (v "nl") (n 31)) (.mod (.add (v "nl") (n 31)) (n 8))),
  .ite (.lt (.sub (v "len") (v "i")) (v "pad")) (leave 1) .skip,
  set "j" (n 0),
  .«while» (.lt (v "j") (v "nl")) (seqs [
    .load "b" (Ref.at "r8" (.add (v "p") (.add (v "i") (.add (n 24) (v "j"))))),
    .ite (.or (.eq (v "b") (.sym "'/'" 47)) (.eq (v "b") (n 0))) (leave 1) .skip,
    set "j" (.add (v "j") (n 1))]),
  .call packCall (.load "r" (Ref.at "apack" (v "i"))),
  .ite (.eq (v "r") (n 0)) (seqs [set "full" (n 1), leave 0]) .skip,
  set "done" (.add (v "done") (v "r")),
  set "pos" (v "off"),
  set "i" (.add (v "i") (v "pad"))]

/-- `fuse_reply_dirents(p, len, buf, n, pos, o)`: the `len` bytes of
a READDIR reply at `p` packed into the `n` bytes at `buf` as
linux_dirent64 records; `pos` is the directory position the request
was made at. -/
def dirS : Stmt := .block (seqs ([
  set "done" (n 0), set "full" (n 0), set "i" (n 0),
  .«while» (.lt (v "i") (v "len")) dirBody,
  set "err" (n 0)] ++ dirOuts))

end Files.FuseReply
