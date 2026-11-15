-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Count
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/fd.lean

Descriptor tables (files/INVARIANTS.md, "Descriptors", "References";
PLAN.md, decision 16): the program, emitted as files/fd.c by
fd_gen.lean, and the invariant; the step theorem is fd_step.lean's
closers over fd_w1..9.lean's windows, and fd_inv.lean carries it to
the program with the adaptive lock's real bodies and states the
theorems.

A table is FD_MAX slots, each empty or a reference to an open file,
with a close-on-exec flag and a reserved mark each, under one adaptive
lock, and a count of the groups sharing it. The model's words: `slot`,
`cloex` and `resv` at `t * FD_MAX + i` (the table's fields in C),
`refs` per table, `fcnt` per file (vfs.c's `f->refs`), `tlive` per
table (the allocator's view: 1 while allocated), and the test's `box`.
Tables are 1..NT and files 1..NF in the test; FD_MAX is the C's 1024,
the RLIMIT_NOFILE prlimit64 reports (PLAN.md, grain c19: it was 128;
no proof evaluates over it, and the family's build time did not move).

Descriptors are reserved before they are installed, as Linux does
(get_unused_fd_flags, fd_install, put_unused_fd; PLAN.md, c13):
`reserve` takes a slot that names no file, `commit` puts a file in a
slot its caller reserved, `unreserve` gives such a slot back. A
reserved slot is represented by a word of its own beside the slot's,
the mark `resv`, 1 while reserved, with the slot's own word left NULL:
Linux's bit in open_fds with the fd array's entry NULL. That choice
leaves every reader of a slot as it was (lookup, close, the flag's
read and set, the copy, exec's close and the teardown see an empty
slot and say so: EBADF, or nothing to copy or close) and the count
theorems' statements as they were, since a reserved slot names no
file; a sentinel in the slot's own word would have made each of them
test for it. Two texts change: `install`'s scan passes over a marked
slot, and `dup2` onto a marked slot is EBUSY (Linux's do_dup2), since
the slot is another thread's until it is committed or given back.

The lock is the adaptive lock through its specification
(concurrency/adaptive_spec.lean, as frame.lean): `l` is the table, by a
ghost assignment, since the C names the lock by address. The calls the
module makes but does not emit are vfs.c's `file_get` and `file_put` (an
atomic increment of the count, a compare-and-swap decrement whose
exchange from one is the last; the release and the free that follow act
on nothing the module reads) and fd_alloc.c's `fdtable_new` and
`fdtable_free` (a table no one names, slots, flags and marks zero, lock
free, one share; the free of one whose slots are empty and whose last
share is gone). Those are their contracts, and the files that implement
them are trusted. The new table's count is a plain store, as the C's;
the free is an exchange, a draining instruction: `fdtable_free` takes
the kernel virtual area's lock before a page of the table leaves it,
so the closer's stores to the slots are in memory before another CPU
can be handed the storage (files/fd_tso.lean needs that, and only
that, of the allocator).

The test runs every operation on any number of CPUs: a CPU is a thread
of a group whose table is `tab`; it makes a table, copies one and offers
the copy in the box, offers a share of its own, takes one from the box
when it has none, leaves its table, installs a file it makes, looks one
up and drops it, closes, dups, reads and sets a flag, reserves a slot
(and perhaps a second while it holds the first) and of each in turn
commits a file it makes or gives the slot back, or runs exec's close;
the round's share and file to drop are put once, after these. So
tables are shared by any number of CPUs at once, copied while shared,
and closed by whichever put is last.

The round then ends with one of two operations in the shapes of the
call layer's texts, or neither (PLAN.md, grain c16; `roundTail`).
The thirteenth is sys_fcntl's shape, of which sys_dup's is one arm
(`opA`): a file looked up and held while a second call on the table
is made, an install of that file, or a read or a set of the
descriptor's flag in a second section of the lock, and the file put
unless a slot took it. The fourteenth is sys_pipe2's with its two
second halves (`opB`): two files made before any slot is reserved, a
slot and then a second, a record of the table, the slots and the
files kept in locals of their own and read back, then both slots
committed, or both given back and both files put; a reserve that
fails gives a first slot back and puts both. They are written as
those texts are, test for test, so that the calls' own statements
can be laid over them instruction by instruction
(files/calls_fd.lean); the conditions and the constants are spelled
as files/fcntl.lean and files/pipe2call.lean spell theirs. Nothing
of them is emitted: fd.c is the functions' text, which did not
change.

The invariant (`Inv`): each CPU's facts about its locals (`LocOK`) and
about the shared words it has a stake in (`GlobOK`: what the lock
holder read, the copy's new table empty above its scan, the closing
table emptied below its), at most one stake per table (`excl`: its
lock, a copy into it, its allocation, its teardown), and two counts:
a file's count is the slots naming it below the bound plus what the
CPUs hold (`heldF`, a list per CPU of what it names), a table's is
the shares held (`heldT`) and the one in the box. And the reserved
slots' clause, three fields: a slot's mark is the number of CPUs that
hold it reserved (`rcount`, over `heldR`, a list per CPU of the slots
it reserved and has neither committed nor given back), which is at
most one (`rone`), so a reserved slot is one CPU's and is not handed
out again; and a marked slot is empty (`rempty`), so it holds no
reference and no get sees a file in it. The lock holder's reads of a
mark are in `GlobOK` beside its reads of a slot.

No simulator of this family's invariant exists (files/ has pipe's,
vnode's and the joined count's), so the clause was not tried on
executions first: the step theorem was the first check, and it
refuted the first statement in three places, mended before anything
was claimed. The loop that finishes the test's slots needed to know,
at its head and at its back edge, that the second slot has moved to
`ra` or was never taken (`rbHead`, `rbEnd`), or a slot would be held
by nobody's name; the commit, whose mark goes before its file comes,
needed the slot's emptiness carried across the mark's store (`cmSZ`,
from `rempty` of the state before); and under x86-TSO the window in
which dup2 names its new slot had to stop at the EBUSY path's
release.

The two operations of grain c16 went the same way, their clauses
written from those of the functions' first copies (each body's
clauses hold of its new copy at the same offsets, so each clause's
range gained the copies') and met by the step theorem first. It
refuted one place: that the install hands on the file held (`fHf`:
`f` is `hf`) was stated to the store and not around the scan's back
edge, so the second turn of the scan had lost it. What the
fourteenth operation needed beyond
the copies is where its ways out meet (`jB`: an error, or both slots
held and the record of them true; a CPU holds a slot or a file there
exactly when its result is no error) and that a failed reserve's
answer is an error (`rvE`, `raE`, `rbE`), since the texts test
`ERR_FIRST` where the table's own test uses `FD_MAX`.

What is assumed beyond the model: nothing of memory ordering (the
proof here is under SC; files/fd_tso.lean carries it to x86-TSO by
the DRF theorem's footprint form: a slot is touched only under its
table's lock or by the one CPU with a stake in the table); no wrap of
a count (a decrement's exchange from v writes v - 1 only with v at
least the CPU's own reference, proved: the count is never decremented
from 0);
`choose` and the box model the callers (clone, exec, open, close and
the rest in calls.c and proc.c, trusted).
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Files.Fd
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Constants and words -/

/-- Tables are 1..NT in the test, files 1..NF. -/
def NT : Nat := 3
def NF : Nat := 3
/-- `FD_MAX`: descriptors per table, the C's value (files/fd.h). -/
def FDMAX : Nat := 1024

def fdMax : Expr := .sym "FD_MAX" FDMAX
def NONE : Expr := .sym "NULL" 0
def errEBADF : Expr := .sym "ERR(EBADF)" (2 ^ 64 - 9)
def errEINVAL : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)
def errEMFILE : Expr := .sym "ERR(EMFILE)" (2 ^ 64 - 24)
def errEBUSY : Expr := .sym "ERR(EBUSY)" (2 ^ 64 - 16)
def errEPERM : Expr := .sym "ERR(EPERM)" (2 ^ 64 - 1)
def errEFAULT : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)
def errENFILE : Expr := .sym "ERR(ENFILE)" (2 ^ 64 - 23)
/-- syscall.h's `IS_ERR(x)` and `!IS_ERR(x)`, as the call layer's
texts spell them (files/fdtab.lean's `isErr`, files/pipe2call.lean's
`okC`). -/
def isErr (x : String) : Cond := .lt (.sym "ERR_FIRST - 1" (2 ^ 64 - 4096)) (.var x)
def okC (x : String) : Cond := .lt (.var x) (.sym "ERR_FIRST" (2 ^ 64 - 4095))

/-- Slot `i` of table `t`, and its close-on-exec flag: one word each,
at `t * FD_MAX + i`. -/
def slotOf (t i : Expr) : Ref := Ref.at "slot" (.add (.mul t fdMax) i)
def clxOf (t i : Expr) : Ref := Ref.at "cloex" (.add (.mul t fdMax) i)
/-- Slot `i` of table `t` is reserved: 1 from fd_reserve to the commit
or the giving back, with the slot itself empty all the while. -/
def resvOf (t i : Expr) : Ref := Ref.at "resv" (.add (.mul t fdMax) i)
/-- A table's count of sharing groups. -/
def refsOf (t : Expr) : Ref := Ref.at "refs" t
/-- A file's count of references (vfs.c's `f->refs`). -/
def fcntOf (f : Expr) : Ref := Ref.at "fcnt" f
/-- The allocator's view of a table: 1 while it is allocated. -/
def tliveOf (t : Expr) : Ref := Ref.at "tlive" t
/-- The test's mailbox, through which a share passes between CPUs. -/
def boxRef : Ref := Ref.scalar "box"

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def v (x : String) : Expr := .var x

/-! ## The program -/

/-- Take table `t`'s lock: the lock is `t`'s, so the model's lock
index `l` is the table (a ghost assignment: the C names the lock by
its address). -/
def lockOn (t : String) (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (v t))) (.call s!"adaptive_acquire(&{t}->lock)" acq)
def unlockOn (t : String) (rel : Stmt) : Stmt := .call s!"adaptive_release(&{t}->lock)" rel

/-- An atomic decrement, as a compare-and-swap loop: `ov` is the value
the successful exchange replaced. -/
def decr (r : Ref) : Stmt := seqs [
  .load "ov" r,
  .cas "sn" r (v "ov") (.sub (v "ov") (.lit 1)),
  .«while» (.ne (v "sn") (v "ov"))
    (.seq (.assign "ov" (v "sn")) (.cas "sn" r (v "ov") (.sub (v "ov") (.lit 1))))]

/-- vfs.c's `file_get` and `file_put` on the count (their other effects,
the release and the free at zero, are on state the module does not
model). -/
def fileGet (x : String) : Stmt := .call s!"file_get({x})" (.fetchAdd "_" (fcntOf (v x)) (.lit 1))
def filePut (x : String) : Stmt := .call s!"file_put({x})" (decr (fcntOf (v x)))

/-- `nt = fdtable_new()`, the trusted allocator (files/fd_alloc.c): a
table not allocated, its slots and flags zero and its lock free, made
live with one share; or none. -/
def newBody : Stmt := seqs [
  .choose "nt" (.lit (NT + 1)),
  .ite (.ne (v "nt") (.lit 0))
    (seqs [.cas "ok" (tliveOf (v "nt")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0))
             (.store (refsOf (v "nt")) (.lit 1))
             (.assign "nt" (.lit 0))])
    .skip]

/-- `fdtable_copy(src)`: a new table holding the same files, each with
one more reference, and the same flags. -/
def copy (acq rel : Stmt) : Stmt := .block (seqs [
  .call "nt = fdtable_new()" newBody,
  .ite (.eq (v "nt") NONE) .ret .skip,
  lockOn "src" acq,
  .assign "i" (.lit 0),
  .«while» (.lt (v "i") fdMax) (seqs [
    .load "f" (slotOf (v "src") (v "i")),
    .ite (.ne (v "f") NONE)
      (.seq (fileGet "f") (.store (slotOf (v "nt") (v "i")) (v "f")))
      .skip,
    .load "e" (clxOf (v "src") (v "i")),
    .store (clxOf (v "nt") (v "i")) (v "e"),
    .assign "i" (.add (v "i") (.lit 1))]),
  unlockOn "src" rel])

/-- `fdtable_get(fdt)`: one more sharing group. -/
def get : Stmt := .fetchAdd "_" (refsOf (v "fdt")) (.lit 1)

/-- `fdtable_put(fdt)`: one fewer; the last closes every slot (with
no lock: nobody else can reach the table) and frees the table (the
allocator's free, an exchange: see the header). -/
def put : Stmt := .block (seqs [
  decr (refsOf (v "fdt")),
  .ite (.ne (v "ov") (.lit 1)) .ret .skip,
  .assign "i" (.lit 0),
  .«while» (.lt (v "i") fdMax) (seqs [
    .load "f" (slotOf (v "fdt") (v "i")),
    .ite (.ne (v "f") NONE)
      (.seq (.store (slotOf (v "fdt") (v "i")) NONE) (filePut "f"))
      .skip,
    .store (clxOf (v "fdt") (v "i")) (.lit 0),
    .assign "i" (.add (v "i") (.lit 1))]),
  .call "fdtable_free(fdt)" (.xchg "_" (tliveOf (v "fdt")) (.lit 0))])

/-- `fdtable_close_exec(fdt)`: close the slots marked close-on-exec,
one per section of the lock, each file put with no lock held (as
Linux's do_close_on_exec drops its lock between closes). -/
def closeExec (acq rel : Stmt) : Stmt := seqs [
  .assign "i" (.lit 0),
  .«while» (.lt (v "i") fdMax) (seqs [
    lockOn "fdt" acq,
    .assign "f" NONE,
    .«while» (.and (.lt (v "i") fdMax) (.eq (v "f") NONE)) (seqs [
      .load "s" (slotOf (v "fdt") (v "i")),
      .load "e" (clxOf (v "fdt") (v "i")),
      .ite (.and (.ne (v "s") NONE) (.ne (v "e") (.lit 0)))
        (seqs [.assign "f" (v "s"),
               .store (slotOf (v "fdt") (v "i")) NONE,
               .store (clxOf (v "fdt") (v "i")) (.lit 0)])
        .skip,
      .assign "i" (.add (v "i") (.lit 1))]),
    unlockOn "fdt" rel,
    .ite (.ne (v "f") NONE) (filePut "f") .skip])]

/-- `fd_install(fdt, f, cloexec, minfd)`: the lowest slot at or above
`minfd` that is empty and not reserved takes the caller's reference. -/
def install (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "r" errEMFILE,
  .ite (.lt (v "minfd") fdMax)
    (seqs [
      lockOn "fdt" acq,
      .assign "i" (v "minfd"),
      .«while» (.lt (v "i") fdMax) (seqs [
        .load "s" (slotOf (v "fdt") (v "i")),
        .load "rv" (resvOf (v "fdt") (v "i")),
        .ite (.and (.eq (v "s") NONE) (.eq (v "rv") (.lit 0)))
          (seqs [.store (slotOf (v "fdt") (v "i")) (v "f"),
                 .store (clxOf (v "fdt") (v "i")) (v "cloexec"),
                 unlockOn "fdt" rel,
                 .assign "r" (v "i"),
                 .ret])
          .skip,
        .assign "i" (.add (v "i") (.lit 1))]),
      unlockOn "fdt" rel])
    (.assign "r" errEINVAL)])

/-- `fd_reserve(fdt, minfd)`: the lowest slot at or above `minfd` that
is empty and not reserved is marked reserved, and is the caller's
until it commits a file to it or gives it back; the slot stays empty,
so the descriptor names no file meanwhile (Linux's
get_unused_fd_flags). -/
def reserve (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "r" errEMFILE,
  .ite (.lt (v "minfd") fdMax)
    (seqs [
      lockOn "fdt" acq,
      .assign "i" (v "minfd"),
      .«while» (.lt (v "i") fdMax) (seqs [
        .load "s" (slotOf (v "fdt") (v "i")),
        .load "rv" (resvOf (v "fdt") (v "i")),
        .ite (.and (.eq (v "s") NONE) (.eq (v "rv") (.lit 0)))
          (seqs [.store (resvOf (v "fdt") (v "i")) (.lit 1),
                 unlockOn "fdt" rel,
                 .assign "r" (v "i"),
                 .ret])
          .skip,
        .assign "i" (.add (v "i") (.lit 1))]),
      unlockOn "fdt" rel])
    (.assign "r" errEINVAL)])

/-- `fd_commit(fdt, fd, f, cloexec)`: the slot `fd`, which the caller
reserved, takes the caller's reference to `f` and is reserved no more
(Linux's fd_install). The mark goes first, so a marked slot is empty
at every instruction. -/
def commit (acq rel : Stmt) : Stmt := seqs [
  lockOn "fdt" acq,
  .store (resvOf (v "fdt") (v "fd")) (.lit 0),
  .store (slotOf (v "fdt") (v "fd")) (v "f"),
  .store (clxOf (v "fdt") (v "fd")) (v "cloexec"),
  unlockOn "fdt" rel]

/-- `fd_unreserve(fdt, fd)`: the slot `fd`, which the caller reserved,
is given back, empty as it was (Linux's put_unused_fd). -/
def unreserve (acq rel : Stmt) : Stmt := seqs [
  lockOn "fdt" acq,
  .store (resvOf (v "fdt") (v "fd")) (.lit 0),
  unlockOn "fdt" rel]

/-- `f = fd_lookup(fdt, fd)`: the file, with a reference for the caller. -/
def lookup (acq rel : Stmt) : Stmt := seqs [
  .assign "f" NONE,
  .ite (.lt (v "fd") fdMax)
    (seqs [lockOn "fdt" acq,
           .load "f" (slotOf (v "fdt") (v "fd")),
           .ite (.ne (v "f") NONE) (fileGet "f") .skip,
           unlockOn "fdt" rel])
    .skip]

/-- `fd_close(fdt, fd)`: empty the slot, then drop its reference. -/
def close (acq rel : Stmt) : Stmt := seqs [
  .assign "r" errEBADF,
  .ite (.lt (v "fd") fdMax)
    (seqs [lockOn "fdt" acq,
           .load "f" (slotOf (v "fdt") (v "fd")),
           .store (slotOf (v "fdt") (v "fd")) NONE,
           .store (clxOf (v "fdt") (v "fd")) (.lit 0),
           unlockOn "fdt" rel,
           .ite (.ne (v "f") NONE) (.seq (filePut "f") (.assign "r" (.lit 0))) .skip])
    .skip]

/-- `fd_dup2(fdt, oldfd, newfd, cloexec)`: `newfd` names `oldfd`'s
file; the new reference is taken before the old slot's is dropped. A
`newfd` that is reserved is another thread's until it is committed or
given back: EBUSY, as Linux's do_dup2. -/
def dup2 (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "r" errEBADF,
  .ite (.and (.lt (v "oldfd") fdMax) (.lt (v "newfd") fdMax))
    (seqs [lockOn "fdt" acq,
           .load "f" (slotOf (v "fdt") (v "oldfd")),
           .ite (.eq (v "f") NONE) (.seq (unlockOn "fdt" rel) .ret) .skip,
           .load "rv" (resvOf (v "fdt") (v "newfd")),
           .ite (.ne (v "rv") (.lit 0))
             (seqs [unlockOn "fdt" rel, .assign "r" errEBUSY, .ret])
             .skip,
           .load "of" (slotOf (v "fdt") (v "newfd")),
           .ite (.ne (v "of") (v "f"))
             (.seq (fileGet "f") (.store (slotOf (v "fdt") (v "newfd")) (v "f")))
             (.assign "of" NONE),
           .store (clxOf (v "fdt") (v "newfd")) (v "cloexec"),
           unlockOn "fdt" rel,
           .ite (.ne (v "of") NONE) (filePut "of") .skip,
           .assign "r" (v "newfd")])
    .skip])

/-- `fd_get_cloexec(fdt, fd)`. -/
def getCl (acq rel : Stmt) : Stmt := seqs [
  .assign "r" errEBADF,
  .ite (.lt (v "fd") fdMax)
    (seqs [lockOn "fdt" acq,
           .load "f" (slotOf (v "fdt") (v "fd")),
           .ite (.ne (v "f") NONE) (.load "r" (clxOf (v "fdt") (v "fd"))) .skip,
           unlockOn "fdt" rel])
    .skip]

/-- `fd_set_cloexec(fdt, fd, on)`. -/
def setCl (acq rel : Stmt) : Stmt := seqs [
  .assign "r" errEBADF,
  .ite (.lt (v "fd") fdMax)
    (seqs [lockOn "fdt" acq,
           .load "f" (slotOf (v "fdt") (v "fd")),
           .ite (.ne (v "f") NONE)
             (.seq (.store (clxOf (v "fdt") (v "fd")) (v "on")) (.assign "r" (.lit 0)))
             .skip,
           unlockOn "fdt" rel])
    .skip]

/-- fcntl's requests, as files/fcntl.lean spells them. -/
def fDupfd : Expr := .sym "F_DUPFD" 0
def fGetfd : Expr := .sym "F_GETFD" 1
def fSetfd : Expr := .sym "F_SETFD" 2
def fGetfl : Expr := .sym "F_GETFL" 3
def fSetfl : Expr := .sym "F_SETFL" 4
def fDupfdCloexec : Expr := .sym "F_DUPFD_CLOEXEC" 1030

/-- A request an O_PATH file refuses (files/fcntl.lean's `refused`). -/
def refusedA : Cond :=
  .and (.ne (v "rf") (.lit 0))
    (.and (.ne (v "cmd") fDupfd) (.and (.ne (v "cmd") fDupfdCloexec)
      (.and (.ne (v "cmd") fGetfd) (.and (.ne (v "cmd") fSetfd) (.ne (v "cmd") fGetfl)))))

/-- The test's thirteenth operation, in the shape of the calls that
hold a looked-up file across a second call on the table (sys_fcntl's
text, files/fcntl.lean; sys_dup's is its F_DUPFD arm): look a file
up; with it held (`hf`), by the request `cmd` and whether the file
refuses it (`rf`), install it, or read or set the descriptor's flag
in a second section of the table's lock, or neither; put it unless a
slot took it. The descriptor, the request, the flag and the lowest
slot are the caller's, chosen first. -/
def opA (acq rel : Stmt) : Stmt := seqs [
  .choose "fd" (.lit (FDMAX + 1)),
  .choose "cloexec" (.lit 2),
  .choose "minfd" (.lit (FDMAX + 1)),
  .choose "on" (.lit 2),
  .choose "cmd" (.lit 1031),
  .assign "fdt" (v "tab"),
  .ite (.eq (v "fdt") NONE) .skip
    (seqs [.call "f = fd_lookup(fdt, fd)" (lookup acq rel),
           .assign "hf" (v "f"),
           .ite (.eq (v "hf") NONE) .skip
             (seqs [.choose "rf" (.lit 2),
                    .ite refusedA (filePut "hf")
                      (.ite (.or (.eq (v "cmd") fDupfd) (.eq (v "cmd") fDupfdCloexec))
                        (seqs [.call "r = fd_install(fdt, f, cloexec, minfd)" (install acq rel),
                               .ite (isErr "r") (filePut "hf") .skip])
                        (seqs [.ite (.eq (v "cmd") fGetfd)
                                 (.call "r = fd_get_cloexec(fdt, fd)" (getCl acq rel))
                                 (.ite (.eq (v "cmd") fSetfd)
                                   (.call "r = fd_set_cloexec(fdt, fd, on)" (setCl acq rel))
                                   (.ite (.eq (v "cmd") fGetfl) .skip
                                     (.ite (.eq (v "cmd") fSetfl) .skip .skip))),
                               filePut "hf"]))])])]

/-- Two files made, each with one reference, or none: the model of
files/pipe_alloc.c's `pipe_create` (files/pipe.h: no error answers
two distinct files with one reference each, an error makes nothing).
`pr` is the result. -/
def makeTwo : Stmt := seqs [
  .choose "nf" (.lit NF),
  .assign "nf" (.add (v "nf") (.lit 1)),
  .cas "ok" (fcntOf (v "nf")) (.lit 0) (.lit 1),
  .ite (.eq (v "ok") (.lit 0))
    (seqs [.assign "fa" (v "nf"),
           .choose "nf" (.lit NF),
           .assign "nf" (.add (v "nf") (.lit 1)),
           .cas "ok" (fcntOf (v "nf")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0))
             (.seq (.assign "fb" (v "nf")) (.assign "pr" (.lit 0)))
             (.seq (filePut "fa") (.assign "pr" errENFILE))])
    (.assign "pr" errENFILE)]

/-- A reserve from slot 0 into `x`; a commit of `y` to the slot `x`;
the giving back of the slot `x`: the calls sys_pipe2 makes. -/
def rsvTo (x : String) (acq rel : Stmt) : Stmt :=
  seqs [.assign "minfd" (.lit 0), reserve acq rel, .assign x (v "r")]
def cmtOf (x y : String) (acq rel : Stmt) : Stmt :=
  seqs [.assign "fd" (v x), .assign "f" (v y), .choose "cloexec" (.lit 2), commit acq rel]
def unrOf (x : String) (acq rel : Stmt) : Stmt := .seq (.assign "fd" (v x)) (unreserve acq rel)

/-- pipe2_keep's record and pipe2_kept's reading of it back: the
table, the two slots and the two files, in locals of their own that
nothing else assigns (files/pipe2call.lean's `keepBody`, `keptBody`:
the thread's scratch area, between the call's two halves). -/
def keepB : Stmt := seqs [
  .assign "kT" (v "fdt"), .assign "kA" (v "ra"), .assign "kB" (v "rb"),
  .assign "kRd" (v "fa"), .assign "kWr" (v "fb")]
def keptB : Stmt := seqs [
  .assign "fdt" (v "kT"), .assign "ra" (v "kA"), .assign "rb" (v "kB"),
  .assign "fa" (v "kRd"), .assign "fb" (v "kWr")]

/-- After both files are made: a slot and then a second and the
record kept, or the files put (files/pipe2call.lean's `reserves`). -/
def reservesB (acq rel : Stmt) : Stmt :=
  .seq (.call "ra = fd_reserve(fdt, 0)" (rsvTo "ra" acq rel))
    (.ite (okC "ra")
      (.seq (.call "rb = fd_reserve(fdt, 0)" (rsvTo "rb" acq rel))
        (.ite (okC "rb")
          (.seq (.call "pipe2_keep(fdt, ra, rb, fa, fb)" keepB) (.assign "pr" (.lit 0)))
          (seqs [.call "fd_unreserve(fdt, ra)" (unrOf "ra" acq rel),
                 filePut "fa", filePut "fb", .assign "pr" (v "rb")])))
      (seqs [filePut "fa", filePut "fb", .assign "pr" (v "ra")]))

/-- The record read back; both slots given back and both files put. -/
def abortB (acq rel : Stmt) : Stmt := seqs [
  .call "pipe2_kept(&fdt, &ra, &rb, &fa, &fb)" keptB,
  .call "fd_unreserve(fdt, ra)" (unrOf "ra" acq rel),
  .call "fd_unreserve(fdt, rb)" (unrOf "rb" acq rel),
  filePut "fa", filePut "fb", .assign "pr" errEFAULT]

/-- The record read back; each file committed to its slot. -/
def commitB (acq rel : Stmt) : Stmt := seqs [
  .call "pipe2_kept(&fdt, &ra, &rb, &fa, &fb)" keptB,
  .call "fd_commit(fdt, ra, fa, cloexec)" (cmtOf "ra" "fa" acq rel),
  .call "fd_commit(fdt, rb, fb, cloexec)" (cmtOf "rb" "fb" acq rel)]

/-- The test's fourteenth operation, in sys_pipe2's shape
(files/pipe2call.lean's `make`, then by its result one of `commit`
and `abort`): two files made; a slot reserved and then a second;
both committed, or both given back and both files put; a reserve
that fails gives a first slot back and puts both. `pr` is the call's
result, 0 exactly when both slots are held for the second half,
which names them, the files and the table by the record the first
half kept. -/
def opB (acq rel : Stmt) : Stmt := seqs [
  .assign "fdt" (v "tab"),
  .ite (.eq (v "fdt") NONE) (.assign "pr" errEPERM)
    (seqs [.choose "fl" (.lit 2),
           .ite (.eq (v "fl") (.lit 0)) (.assign "pr" errEINVAL)
             (seqs [.call "pr = pipe_create(&fa, &fb)" makeTwo,
                    .ite (okC "pr") (reservesB acq rel) .skip])]),
  .ite (okC "pr")
    (seqs [.choose "go" (.lit 2),
           .ite (.ne (v "go") (.lit 0)) (abortB acq rel) (commitB acq rel)])
    .skip]

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

/-- The first part of a round of what every CPU in the proof runs,
forever (`test`, below, adds `roundTail`). A CPU is a thread of a
group whose table is `tab` (0: none). It makes a table, copies its
table and offers the copy in the box, offers a share of its table in
the box, takes a table from the box when it has none, leaves its
table, or operates on its table: installs a file it makes, looks one
up and drops it, closes, dups, reads and sets a flag, reserves a slot
(and perhaps a second while it holds the first) and of each in turn
commits a file it makes or gives the slot back, or runs exec's
close. A share or a file the CPU is done with is dropped once, at the
end of this part (`pt`, `pf`). -/
def roundHead (acq rel : Stmt) : Stmt :=
  seqs [
    .choose "op" (.lit 13),
    opChain 0 [
      -- 0: make a table
      .ite (.eq (v "tab") (.lit 0)) (.seq (.call "nt = fdtable_new()" newBody) (.assign "tab" (v "nt"))) .skip,
      -- 1: copy it, offering the copy
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "src" (v "tab"),
               .call "nt = fdtable_copy(src)" (copy acq rel),
               .ite (.ne (v "nt") (.lit 0))
                 (seqs [.cas "bx" boxRef (.lit 0) (v "nt"),
                        .ite (.ne (v "bx") (.lit 0)) (.assign "pt" (v "nt")) .skip])
                 .skip])
        .skip,
      -- 2: offer a share
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .call "fdtable_get(fdt)" get,
               .cas "bx" boxRef (.lit 0) (v "tab"),
               .ite (.ne (v "bx") (.lit 0)) (.assign "pt" (v "tab")) .skip])
        .skip,
      -- 3: take one
      .ite (.eq (v "tab") (.lit 0)) (.xchg "tab" boxRef (.lit 0)) .skip,
      -- 4: leave
      .ite (.ne (v "tab") (.lit 0)) (.seq (.assign "pt" (v "tab")) (.assign "tab" (.lit 0))) .skip,
      -- 5: make a file and install it
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.choose "nf" (.lit NF),
               .assign "nf" (.add (v "nf") (.lit 1)),
               .cas "ok" (fcntOf (v "nf")) (.lit 0) (.lit 1),
               .ite (.eq (v "ok") (.lit 0))
                 (seqs [.assign "fdt" (v "tab"),
                        .assign "f" (v "nf"),
                        .choose "cloexec" (.lit 2),
                        .choose "minfd" (.lit (FDMAX + 1)),
                        .call "r = fd_install(fdt, f, cloexec, minfd)" (install acq rel),
                        .ite (.lt (v "r") fdMax) .skip (.assign "pf" (v "f"))])
                 .skip])
        .skip,
      -- 6: look one up, and drop it
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "fd" (.lit (FDMAX + 1)),
               .call "f = fd_lookup(fdt, fd)" (lookup acq rel),
               .assign "pf" (v "f")])
        .skip,
      -- 7: close
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "fd" (.lit (FDMAX + 1)),
               .call "r = fd_close(fdt, fd)" (close acq rel)])
        .skip,
      -- 8: dup2
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "oldfd" (.lit (FDMAX + 1)),
               .choose "newfd" (.lit (FDMAX + 1)),
               .choose "cloexec" (.lit 2),
               .call "r = fd_dup2(fdt, oldfd, newfd, cloexec)" (dup2 acq rel)])
        .skip,
      -- 9: read a flag
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "fd" (.lit (FDMAX + 1)),
               .call "r = fd_get_cloexec(fdt, fd)" (getCl acq rel)])
        .skip,
      -- 10: set a flag
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "fd" (.lit (FDMAX + 1)),
               .choose "on" (.lit 2),
               .call "r = fd_set_cloexec(fdt, fd, on)" (setCl acq rel)])
        .skip,
      -- 11: reserve a slot, perhaps a second, and of each in turn
      -- commit a file made to it or give it back
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .assign "rb" fdMax,
               .choose "minfd" (.lit (FDMAX + 1)),
               .call "r = fd_reserve(fdt, minfd)" (reserve acq rel),
               .assign "ra" (v "r"),
               .ite (.lt (v "ra") fdMax)
                 (seqs [.choose "two" (.lit 2),
                        .ite (.ne (v "two") (.lit 0))
                          (seqs [.choose "minfd" (.lit (FDMAX + 1)),
                                 .call "r = fd_reserve(fdt, minfd)" (reserve acq rel),
                                 .assign "rb" (v "r")])
                          .skip,
                        .«while» (.lt (v "ra") fdMax) (seqs [
                          .assign "fd" (v "ra"),
                          .assign "f" NONE,
                          .choose "go" (.lit 2),
                          .ite (.ne (v "go") (.lit 0))
                            (seqs [.choose "nf" (.lit NF),
                                   .assign "nf" (.add (v "nf") (.lit 1)),
                                   .cas "ok" (fcntOf (v "nf")) (.lit 0) (.lit 1),
                                   .ite (.eq (v "ok") (.lit 0)) (.assign "f" (v "nf")) .skip])
                            .skip,
                          .ite (.ne (v "f") NONE)
                            (seqs [.choose "cloexec" (.lit 2),
                                   .call "fd_commit(fdt, fd, f, cloexec)" (commit acq rel)])
                            (.call "fd_unreserve(fdt, fd)" (unreserve acq rel)),
                          .assign "ra" (v "rb"),
                          .assign "rb" fdMax])])
                 .skip])
        .skip,
      -- 12: exec's close
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .call "fdtable_close_exec(fdt)" (closeExec acq rel)])
        .skip],
    -- the round's drops
    .ite (.ne (v "pt") (.lit 0))
      (seqs [.assign "fdt" (v "pt"), .call "fdtable_put(fdt)" put, .assign "pt" (.lit 0)])
      .skip,
    .ite (.ne (v "pf") (.lit 0))
      (seqs [.assign "f" (v "pf"), filePut "f", .assign "pf" (.lit 0)])
      .skip]

/-- The round's end: one of the two operations in the call layer's
shapes, or neither, by a second choice into `op` (13, 14, or any
other value). -/
def roundTail (acq rel : Stmt) : Stmt :=
  .seq (.choose "op" (.lit 16))
    (.ite (.eq (v "op") (.lit 13)) (opA acq rel)
      (.ite (.eq (v "op") (.lit 14)) (opB acq rel) .skip))

/-- What every CPU in the proof runs, forever: a round's first
thirteen operations and its drops (`roundHead`), then `roundTail`. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (.seq (roundHead acq rel) (roundTail acq rel)))

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0
/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0


set_option maxRecDepth 40000 in
/-- The abstract program as a literal. -/
def progAL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 806,   -- 2
      .choose "op" (.lit 13),   -- 3
      .br (.eq (.var "op") (.lit 0)) 17,   -- 4
      .br (.eq (.var "tab") (.lit 0)) 16,   -- 5
      .choose "nt" (.lit 4),   -- 6
      .br (.ne (.var "nt") (.lit 0)) 14,   -- 7
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 8
      .br (.eq (.var "ok") (.lit 0)) 12,   -- 9
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 10
      .jmp 13,   -- 11
      .assign "nt" (.lit 0),   -- 12
      .jmp 14,   -- 13
      .assign "tab" (.var "nt"),   -- 14
      .jmp 16,   -- 15
      .jmp 419,   -- 16
      .br (.eq (.var "op") (.lit 1)) 60,   -- 17
      .br (.ne (.var "tab") (.lit 0)) 59,   -- 18
      .assign "src" (.var "tab"),   -- 19
      .choose "nt" (.lit 4),   -- 20
      .br (.ne (.var "nt") (.lit 0)) 28,   -- 21
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 22
      .br (.eq (.var "ok") (.lit 0)) 26,   -- 23
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 24
      .jmp 27,   -- 25
      .assign "nt" (.lit 0),   -- 26
      .jmp 28,   -- 27
      .br (.eq (.var "nt") (.sym "NULL" 0)) 31,   -- 28
      .jmp 52,   -- 29
      .jmp 31,   -- 30
      .assign "l" (.var "src"),   -- 31
      .assign "me" .cpu,   -- 32
      .load "self" (Ref.at "current" (.var "me")),   -- 33
      .br .tt 40,   -- 34
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 35
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 39,   -- 36
      .jmp 40,   -- 37
      .jmp 39,   -- 38
      .jmp 34,   -- 39
      .assign "i" (.lit 0),   -- 40
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 51,   -- 41
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 42
      .br (.ne (.var "f") (.sym "NULL" 0)) 47,   -- 43
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 44
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 45
      .jmp 47,   -- 46
      .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 47
      .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "e"),   -- 48
      .assign "i" (.add (.var "i") (.lit 1)),   -- 49
      .jmp 41,   -- 50
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 51
      .br (.ne (.var "nt") (.lit 0)) 58,   -- 52
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 53
      .br (.ne (.var "bx") (.lit 0)) 57,   -- 54
      .assign "pt" (.var "nt"),   -- 55
      .jmp 57,   -- 56
      .jmp 58,   -- 57
      .jmp 59,   -- 58
      .jmp 419,   -- 59
      .br (.eq (.var "op") (.lit 2)) 70,   -- 60
      .br (.ne (.var "tab") (.lit 0)) 69,   -- 61
      .assign "fdt" (.var "tab"),   -- 62
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 63
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 64
      .br (.ne (.var "bx") (.lit 0)) 68,   -- 65
      .assign "pt" (.var "tab"),   -- 66
      .jmp 68,   -- 67
      .jmp 69,   -- 68
      .jmp 419,   -- 69
      .br (.eq (.var "op") (.lit 3)) 75,   -- 70
      .br (.eq (.var "tab") (.lit 0)) 74,   -- 71
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 72
      .jmp 74,   -- 73
      .jmp 419,   -- 74
      .br (.eq (.var "op") (.lit 4)) 81,   -- 75
      .br (.ne (.var "tab") (.lit 0)) 80,   -- 76
      .assign "pt" (.var "tab"),   -- 77
      .assign "tab" (.lit 0),   -- 78
      .jmp 80,   -- 79
      .jmp 419,   -- 80
      .br (.eq (.var "op") (.lit 5)) 124,   -- 81
      .br (.ne (.var "tab") (.lit 0)) 123,   -- 82
      .choose "nf" (.lit 3),   -- 83
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 84
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 85
      .br (.eq (.var "ok") (.lit 0)) 122,   -- 86
      .assign "fdt" (.var "tab"),   -- 87
      .assign "f" (.var "nf"),   -- 88
      .choose "cloexec" (.lit 2),   -- 89
      .choose "minfd" (.lit 1025),   -- 90
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 91
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 117,   -- 92
      .assign "l" (.var "fdt"),   -- 93
      .assign "me" .cpu,   -- 94
      .load "self" (Ref.at "current" (.var "me")),   -- 95
      .br .tt 102,   -- 96
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 97
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 101,   -- 98
      .jmp 102,   -- 99
      .jmp 101,   -- 100
      .jmp 96,   -- 101
      .assign "i" (.var "minfd"),   -- 102
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 115,   -- 103
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 104
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 105
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 113,   -- 106
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 107
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 108
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 109
      .assign "r" (.var "i"),   -- 110
      .jmp 118,   -- 111
      .jmp 113,   -- 112
      .assign "i" (.add (.var "i") (.lit 1)),   -- 113
      .jmp 103,   -- 114
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 115
      .jmp 118,   -- 116
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 117
      .br (.lt (.var "r") (.sym "FD_MAX" 1024)) 120,   -- 118
      .jmp 121,   -- 119
      .assign "pf" (.var "f"),   -- 120
      .jmp 122,   -- 121
      .jmp 123,   -- 122
      .jmp 419,   -- 123
      .br (.eq (.var "op") (.lit 6)) 148,   -- 124
      .br (.ne (.var "tab") (.lit 0)) 147,   -- 125
      .assign "fdt" (.var "tab"),   -- 126
      .choose "fd" (.lit 1025),   -- 127
      .assign "f" (.sym "NULL" 0),   -- 128
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 145,   -- 129
      .assign "l" (.var "fdt"),   -- 130
      .assign "me" .cpu,   -- 131
      .load "self" (Ref.at "current" (.var "me")),   -- 132
      .br .tt 139,   -- 133
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 134
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 138,   -- 135
      .jmp 139,   -- 136
      .jmp 138,   -- 137
      .jmp 133,   -- 138
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 139
      .br (.ne (.var "f") (.sym "NULL" 0)) 143,   -- 140
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 141
      .jmp 143,   -- 142
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 143
      .jmp 145,   -- 144
      .assign "pf" (.var "f"),   -- 145
      .jmp 147,   -- 146
      .jmp 419,   -- 147
      .br (.eq (.var "op") (.lit 7)) 179,   -- 148
      .br (.ne (.var "tab") (.lit 0)) 178,   -- 149
      .assign "fdt" (.var "tab"),   -- 150
      .choose "fd" (.lit 1025),   -- 151
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 152
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 177,   -- 153
      .assign "l" (.var "fdt"),   -- 154
      .assign "me" .cpu,   -- 155
      .load "self" (Ref.at "current" (.var "me")),   -- 156
      .br .tt 163,   -- 157
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 158
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 162,   -- 159
      .jmp 163,   -- 160
      .jmp 162,   -- 161
      .jmp 157,   -- 162
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 163
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 164
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 165
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 166
      .br (.ne (.var "f") (.sym "NULL" 0)) 176,   -- 167
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 168
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 169
      .br (.ne (.var "sn") (.var "ov")) 174,   -- 170
      .assign "ov" (.var "sn"),   -- 171
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 172
      .jmp 170,   -- 173
      .assign "r" (.lit 0),   -- 174
      .jmp 176,   -- 175
      .jmp 177,   -- 176
      .jmp 178,   -- 177
      .jmp 419,   -- 178
      .br (.eq (.var "op") (.lit 8)) 227,   -- 179
      .br (.ne (.var "tab") (.lit 0)) 226,   -- 180
      .assign "fdt" (.var "tab"),   -- 181
      .choose "oldfd" (.lit 1025),   -- 182
      .choose "newfd" (.lit 1025),   -- 183
      .choose "cloexec" (.lit 2),   -- 184
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 185
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 225,   -- 186
      .assign "l" (.var "fdt"),   -- 187
      .assign "me" .cpu,   -- 188
      .load "self" (Ref.at "current" (.var "me")),   -- 189
      .br .tt 196,   -- 190
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 191
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 195,   -- 192
      .jmp 196,   -- 193
      .jmp 195,   -- 194
      .jmp 190,   -- 195
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 196
      .br (.eq (.var "f") (.sym "NULL" 0)) 201,   -- 197
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 198
      .jmp 225,   -- 199
      .jmp 201,   -- 200
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 201
      .br (.ne (.var "rv") (.lit 0)) 207,   -- 202
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 203
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 204
      .jmp 225,   -- 205
      .jmp 207,   -- 206
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 207
      .br (.ne (.var "of") (.var "f")) 212,   -- 208
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 209
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 210
      .jmp 213,   -- 211
      .assign "of" (.sym "NULL" 0),   -- 212
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 213
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 214
      .br (.ne (.var "of") (.sym "NULL" 0)) 223,   -- 215
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 216
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 217
      .br (.ne (.var "sn") (.var "ov")) 222,   -- 218
      .assign "ov" (.var "sn"),   -- 219
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 220
      .jmp 218,   -- 221
      .jmp 223,   -- 222
      .assign "r" (.var "newfd"),   -- 223
      .jmp 225,   -- 224
      .jmp 226,   -- 225
      .jmp 419,   -- 226
      .br (.eq (.var "op") (.lit 9)) 250,   -- 227
      .br (.ne (.var "tab") (.lit 0)) 249,   -- 228
      .assign "fdt" (.var "tab"),   -- 229
      .choose "fd" (.lit 1025),   -- 230
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 231
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 248,   -- 232
      .assign "l" (.var "fdt"),   -- 233
      .assign "me" .cpu,   -- 234
      .load "self" (Ref.at "current" (.var "me")),   -- 235
      .br .tt 242,   -- 236
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 237
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 241,   -- 238
      .jmp 242,   -- 239
      .jmp 241,   -- 240
      .jmp 236,   -- 241
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 242
      .br (.ne (.var "f") (.sym "NULL" 0)) 246,   -- 243
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 244
      .jmp 246,   -- 245
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 246
      .jmp 248,   -- 247
      .jmp 249,   -- 248
      .jmp 419,   -- 249
      .br (.eq (.var "op") (.lit 10)) 275,   -- 250
      .br (.ne (.var "tab") (.lit 0)) 274,   -- 251
      .assign "fdt" (.var "tab"),   -- 252
      .choose "fd" (.lit 1025),   -- 253
      .choose "on" (.lit 2),   -- 254
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 255
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 273,   -- 256
      .assign "l" (.var "fdt"),   -- 257
      .assign "me" .cpu,   -- 258
      .load "self" (Ref.at "current" (.var "me")),   -- 259
      .br .tt 266,   -- 260
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 261
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 265,   -- 262
      .jmp 266,   -- 263
      .jmp 265,   -- 264
      .jmp 260,   -- 265
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 266
      .br (.ne (.var "f") (.sym "NULL" 0)) 271,   -- 267
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 268
      .assign "r" (.lit 0),   -- 269
      .jmp 271,   -- 270
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 271
      .jmp 273,   -- 272
      .jmp 274,   -- 273
      .jmp 419,   -- 274
      .br (.eq (.var "op") (.lit 11)) 384,   -- 275
      .br (.ne (.var "tab") (.lit 0)) 383,   -- 276
      .assign "fdt" (.var "tab"),   -- 277
      .assign "rb" (.sym "FD_MAX" 1024),   -- 278
      .choose "minfd" (.lit 1025),   -- 279
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 280
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 305,   -- 281
      .assign "l" (.var "fdt"),   -- 282
      .assign "me" .cpu,   -- 283
      .load "self" (Ref.at "current" (.var "me")),   -- 284
      .br .tt 291,   -- 285
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 286
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 290,   -- 287
      .jmp 291,   -- 288
      .jmp 290,   -- 289
      .jmp 285,   -- 290
      .assign "i" (.var "minfd"),   -- 291
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 303,   -- 292
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 293
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 294
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 301,   -- 295
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 296
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 297
      .assign "r" (.var "i"),   -- 298
      .jmp 306,   -- 299
      .jmp 301,   -- 300
      .assign "i" (.add (.var "i") (.lit 1)),   -- 301
      .jmp 292,   -- 302
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 303
      .jmp 306,   -- 304
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 305
      .assign "ra" (.var "r"),   -- 306
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 382,   -- 307
      .choose "two" (.lit 2),   -- 308
      .br (.ne (.var "two") (.lit 0)) 339,   -- 309
      .choose "minfd" (.lit 1025),   -- 310
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 311
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 336,   -- 312
      .assign "l" (.var "fdt"),   -- 313
      .assign "me" .cpu,   -- 314
      .load "self" (Ref.at "current" (.var "me")),   -- 315
      .br .tt 322,   -- 316
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 317
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 321,   -- 318
      .jmp 322,   -- 319
      .jmp 321,   -- 320
      .jmp 316,   -- 321
      .assign "i" (.var "minfd"),   -- 322
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 334,   -- 323
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 324
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 325
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 332,   -- 326
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 327
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 328
      .assign "r" (.var "i"),   -- 329
      .jmp 337,   -- 330
      .jmp 332,   -- 331
      .assign "i" (.add (.var "i") (.lit 1)),   -- 332
      .jmp 323,   -- 333
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 334
      .jmp 337,   -- 335
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 336
      .assign "rb" (.var "r"),   -- 337
      .jmp 339,   -- 338
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 381,   -- 339
      .assign "fd" (.var "ra"),   -- 340
      .assign "f" (.sym "NULL" 0),   -- 341
      .choose "go" (.lit 2),   -- 342
      .br (.ne (.var "go") (.lit 0)) 351,   -- 343
      .choose "nf" (.lit 3),   -- 344
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 345
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 346
      .br (.eq (.var "ok") (.lit 0)) 350,   -- 347
      .assign "f" (.var "nf"),   -- 348
      .jmp 350,   -- 349
      .jmp 351,   -- 350
      .br (.ne (.var "f") (.sym "NULL" 0)) 367,   -- 351
      .choose "cloexec" (.lit 2),   -- 352
      .assign "l" (.var "fdt"),   -- 353
      .assign "me" .cpu,   -- 354
      .load "self" (Ref.at "current" (.var "me")),   -- 355
      .br .tt 362,   -- 356
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 357
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 361,   -- 358
      .jmp 362,   -- 359
      .jmp 361,   -- 360
      .jmp 356,   -- 361
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 362
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 363
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 364
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 365
      .jmp 378,   -- 366
      .assign "l" (.var "fdt"),   -- 367
      .assign "me" .cpu,   -- 368
      .load "self" (Ref.at "current" (.var "me")),   -- 369
      .br .tt 376,   -- 370
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 371
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 375,   -- 372
      .jmp 376,   -- 373
      .jmp 375,   -- 374
      .jmp 370,   -- 375
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 376
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 377
      .assign "ra" (.var "rb"),   -- 378
      .assign "rb" (.sym "FD_MAX" 1024),   -- 379
      .jmp 339,   -- 380
      .jmp 382,   -- 381
      .jmp 383,   -- 382
      .jmp 419,   -- 383
      .br (.ne (.var "tab") (.lit 0)) 419,   -- 384
      .assign "fdt" (.var "tab"),   -- 385
      .assign "i" (.lit 0),   -- 386
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 418,   -- 387
      .assign "l" (.var "fdt"),   -- 388
      .assign "me" .cpu,   -- 389
      .load "self" (Ref.at "current" (.var "me")),   -- 390
      .br .tt 397,   -- 391
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 392
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 396,   -- 393
      .jmp 397,   -- 394
      .jmp 396,   -- 395
      .jmp 391,   -- 396
      .assign "f" (.sym "NULL" 0),   -- 397
      .br (.and (.lt (.var "i") (.sym "FD_MAX" 1024)) (.eq (.var "f") (.sym "NULL" 0))) 408,   -- 398
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 399
      .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 400
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 406,   -- 401
      .assign "f" (.var "s"),   -- 402
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 403
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 404
      .jmp 406,   -- 405
      .assign "i" (.add (.var "i") (.lit 1)),   -- 406
      .jmp 398,   -- 407
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 408
      .br (.ne (.var "f") (.sym "NULL" 0)) 417,   -- 409
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 410
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 411
      .br (.ne (.var "sn") (.var "ov")) 416,   -- 412
      .assign "ov" (.var "sn"),   -- 413
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 414
      .jmp 412,   -- 415
      .jmp 417,   -- 416
      .jmp 387,   -- 417
      .jmp 419,   -- 418
      .br (.ne (.var "pt") (.lit 0)) 448,   -- 419
      .assign "fdt" (.var "pt"),   -- 420
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 421
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 422
      .br (.ne (.var "sn") (.var "ov")) 427,   -- 423
      .assign "ov" (.var "sn"),   -- 424
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 425
      .jmp 423,   -- 426
      .br (.ne (.var "ov") (.lit 1)) 430,   -- 427
      .jmp 446,   -- 428
      .jmp 430,   -- 429
      .assign "i" (.lit 0),   -- 430
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 445,   -- 431
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 432
      .br (.ne (.var "f") (.sym "NULL" 0)) 442,   -- 433
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 434
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 435
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 436
      .br (.ne (.var "sn") (.var "ov")) 441,   -- 437
      .assign "ov" (.var "sn"),   -- 438
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 439
      .jmp 437,   -- 440
      .jmp 442,   -- 441
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 442
      .assign "i" (.add (.var "i") (.lit 1)),   -- 443
      .jmp 431,   -- 444
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 445
      .assign "pt" (.lit 0),   -- 446
      .jmp 448,   -- 447
      .br (.ne (.var "pf") (.lit 0)) 458,   -- 448
      .assign "f" (.var "pf"),   -- 449
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 450
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 451
      .br (.ne (.var "sn") (.var "ov")) 456,   -- 452
      .assign "ov" (.var "sn"),   -- 453
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 454
      .jmp 452,   -- 455
      .assign "pf" (.lit 0),   -- 456
      .jmp 458,   -- 457
      .choose "op" (.lit 16),   -- 458
      .br (.eq (.var "op") (.lit 13)) 584,   -- 459
      .choose "fd" (.lit 1025),   -- 460
      .choose "cloexec" (.lit 2),   -- 461
      .choose "minfd" (.lit 1025),   -- 462
      .choose "on" (.lit 2),   -- 463
      .choose "cmd" (.lit 1031),   -- 464
      .assign "fdt" (.var "tab"),   -- 465
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 468,   -- 466
      .jmp 583,   -- 467
      .assign "f" (.sym "NULL" 0),   -- 468
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 485,   -- 469
      .assign "l" (.var "fdt"),   -- 470
      .assign "me" .cpu,   -- 471
      .load "self" (Ref.at "current" (.var "me")),   -- 472
      .br .tt 479,   -- 473
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 474
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 478,   -- 475
      .jmp 479,   -- 476
      .jmp 478,   -- 477
      .jmp 473,   -- 478
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 479
      .br (.ne (.var "f") (.sym "NULL" 0)) 483,   -- 480
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 481
      .jmp 483,   -- 482
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 483
      .jmp 485,   -- 484
      .assign "hf" (.var "f"),   -- 485
      .br (.eq (.var "hf") (.sym "NULL" 0)) 488,   -- 486
      .jmp 583,   -- 487
      .choose "rf" (.lit 2),   -- 488
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 497,   -- 489
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 490
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 491
      .br (.ne (.var "sn") (.var "ov")) 496,   -- 492
      .assign "ov" (.var "sn"),   -- 493
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 494
      .jmp 492,   -- 495
      .jmp 583,   -- 496
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 534,   -- 497
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 498
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 524,   -- 499
      .assign "l" (.var "fdt"),   -- 500
      .assign "me" .cpu,   -- 501
      .load "self" (Ref.at "current" (.var "me")),   -- 502
      .br .tt 509,   -- 503
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 504
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 508,   -- 505
      .jmp 509,   -- 506
      .jmp 508,   -- 507
      .jmp 503,   -- 508
      .assign "i" (.var "minfd"),   -- 509
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 522,   -- 510
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 511
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 512
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 520,   -- 513
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 514
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 515
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 516
      .assign "r" (.var "i"),   -- 517
      .jmp 525,   -- 518
      .jmp 520,   -- 519
      .assign "i" (.add (.var "i") (.lit 1)),   -- 520
      .jmp 510,   -- 521
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 522
      .jmp 525,   -- 523
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 524
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "r")) 533,   -- 525
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 526
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 527
      .br (.ne (.var "sn") (.var "ov")) 532,   -- 528
      .assign "ov" (.var "sn"),   -- 529
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 530
      .jmp 528,   -- 531
      .jmp 533,   -- 532
      .jmp 583,   -- 533
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 553,   -- 534
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 535
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 552,   -- 536
      .assign "l" (.var "fdt"),   -- 537
      .assign "me" .cpu,   -- 538
      .load "self" (Ref.at "current" (.var "me")),   -- 539
      .br .tt 546,   -- 540
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 541
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 545,   -- 542
      .jmp 546,   -- 543
      .jmp 545,   -- 544
      .jmp 540,   -- 545
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 546
      .br (.ne (.var "f") (.sym "NULL" 0)) 550,   -- 547
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 548
      .jmp 550,   -- 549
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 550
      .jmp 552,   -- 551
      .jmp 577,   -- 552
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 573,   -- 553
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 554
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 572,   -- 555
      .assign "l" (.var "fdt"),   -- 556
      .assign "me" .cpu,   -- 557
      .load "self" (Ref.at "current" (.var "me")),   -- 558
      .br .tt 565,   -- 559
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 560
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 564,   -- 561
      .jmp 565,   -- 562
      .jmp 564,   -- 563
      .jmp 559,   -- 564
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 565
      .br (.ne (.var "f") (.sym "NULL" 0)) 570,   -- 566
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 567
      .assign "r" (.lit 0),   -- 568
      .jmp 570,   -- 569
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 570
      .jmp 572,   -- 571
      .jmp 577,   -- 572
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 575,   -- 573
      .jmp 577,   -- 574
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 577,   -- 575
      .jmp 577,   -- 576
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 577
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 578
      .br (.ne (.var "sn") (.var "ov")) 583,   -- 579
      .assign "ov" (.var "sn"),   -- 580
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 581
      .jmp 579,   -- 582
      .jmp 805,   -- 583
      .br (.eq (.var "op") (.lit 14)) 805,   -- 584
      .assign "fdt" (.var "tab"),   -- 585
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 589,   -- 586
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 587
      .jmp 720,   -- 588
      .choose "fl" (.lit 2),   -- 589
      .br (.eq (.var "fl") (.lit 0)) 593,   -- 590
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 591
      .jmp 720,   -- 592
      .choose "nf" (.lit 3),   -- 593
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 594
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 595
      .br (.eq (.var "ok") (.lit 0)) 613,   -- 596
      .assign "fa" (.var "nf"),   -- 597
      .choose "nf" (.lit 3),   -- 598
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 599
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 600
      .br (.eq (.var "ok") (.lit 0)) 605,   -- 601
      .assign "fb" (.var "nf"),   -- 602
      .assign "pr" (.lit 0),   -- 603
      .jmp 612,   -- 604
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 605
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 606
      .br (.ne (.var "sn") (.var "ov")) 611,   -- 607
      .assign "ov" (.var "sn"),   -- 608
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 609
      .jmp 607,   -- 610
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 611
      .jmp 614,   -- 612
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 613
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 720,   -- 614
      .assign "minfd" (.lit 0),   -- 615
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 616
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 641,   -- 617
      .assign "l" (.var "fdt"),   -- 618
      .assign "me" .cpu,   -- 619
      .load "self" (Ref.at "current" (.var "me")),   -- 620
      .br .tt 627,   -- 621
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 622
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 626,   -- 623
      .jmp 627,   -- 624
      .jmp 626,   -- 625
      .jmp 621,   -- 626
      .assign "i" (.var "minfd"),   -- 627
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 639,   -- 628
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 629
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 630
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 637,   -- 631
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 632
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 633
      .assign "r" (.var "i"),   -- 634
      .jmp 642,   -- 635
      .jmp 637,   -- 636
      .assign "i" (.add (.var "i") (.lit 1)),   -- 637
      .jmp 628,   -- 638
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 639
      .jmp 642,   -- 640
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 641
      .assign "ra" (.var "r"),   -- 642
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 706,   -- 643
      .assign "minfd" (.lit 0),   -- 644
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 645
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 670,   -- 646
      .assign "l" (.var "fdt"),   -- 647
      .assign "me" .cpu,   -- 648
      .load "self" (Ref.at "current" (.var "me")),   -- 649
      .br .tt 656,   -- 650
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 651
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 655,   -- 652
      .jmp 656,   -- 653
      .jmp 655,   -- 654
      .jmp 650,   -- 655
      .assign "i" (.var "minfd"),   -- 656
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 668,   -- 657
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 658
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 659
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 666,   -- 660
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 661
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 662
      .assign "r" (.var "i"),   -- 663
      .jmp 671,   -- 664
      .jmp 666,   -- 665
      .assign "i" (.add (.var "i") (.lit 1)),   -- 666
      .jmp 657,   -- 667
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 668
      .jmp 671,   -- 669
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 670
      .assign "rb" (.var "r"),   -- 671
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 680,   -- 672
      .assign "kT" (.var "fdt"),   -- 673
      .assign "kA" (.var "ra"),   -- 674
      .assign "kB" (.var "rb"),   -- 675
      .assign "kRd" (.var "fa"),   -- 676
      .assign "kWr" (.var "fb"),   -- 677
      .assign "pr" (.lit 0),   -- 678
      .jmp 705,   -- 679
      .assign "fd" (.var "ra"),   -- 680
      .assign "l" (.var "fdt"),   -- 681
      .assign "me" .cpu,   -- 682
      .load "self" (Ref.at "current" (.var "me")),   -- 683
      .br .tt 690,   -- 684
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 685
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 689,   -- 686
      .jmp 690,   -- 687
      .jmp 689,   -- 688
      .jmp 684,   -- 689
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 690
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 691
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 692
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 693
      .br (.ne (.var "sn") (.var "ov")) 698,   -- 694
      .assign "ov" (.var "sn"),   -- 695
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 696
      .jmp 694,   -- 697
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 698
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 699
      .br (.ne (.var "sn") (.var "ov")) 704,   -- 700
      .assign "ov" (.var "sn"),   -- 701
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 702
      .jmp 700,   -- 703
      .assign "pr" (.var "rb"),   -- 704
      .jmp 719,   -- 705
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 706
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 707
      .br (.ne (.var "sn") (.var "ov")) 712,   -- 708
      .assign "ov" (.var "sn"),   -- 709
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 710
      .jmp 708,   -- 711
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 712
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 713
      .br (.ne (.var "sn") (.var "ov")) 718,   -- 714
      .assign "ov" (.var "sn"),   -- 715
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 716
      .jmp 714,   -- 717
      .assign "pr" (.var "ra"),   -- 718
      .jmp 720,   -- 719
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 804,   -- 720
      .choose "go" (.lit 2),   -- 721
      .br (.ne (.var "go") (.lit 0)) 766,   -- 722
      .assign "fdt" (.var "kT"),   -- 723
      .assign "ra" (.var "kA"),   -- 724
      .assign "rb" (.var "kB"),   -- 725
      .assign "fa" (.var "kRd"),   -- 726
      .assign "fb" (.var "kWr"),   -- 727
      .assign "fd" (.var "ra"),   -- 728
      .assign "l" (.var "fdt"),   -- 729
      .assign "me" .cpu,   -- 730
      .load "self" (Ref.at "current" (.var "me")),   -- 731
      .br .tt 738,   -- 732
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 733
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 737,   -- 734
      .jmp 738,   -- 735
      .jmp 737,   -- 736
      .jmp 732,   -- 737
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 738
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 739
      .assign "fd" (.var "rb"),   -- 740
      .assign "l" (.var "fdt"),   -- 741
      .assign "me" .cpu,   -- 742
      .load "self" (Ref.at "current" (.var "me")),   -- 743
      .br .tt 750,   -- 744
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 745
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 749,   -- 746
      .jmp 750,   -- 747
      .jmp 749,   -- 748
      .jmp 744,   -- 749
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 750
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 751
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 752
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 753
      .br (.ne (.var "sn") (.var "ov")) 758,   -- 754
      .assign "ov" (.var "sn"),   -- 755
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 756
      .jmp 754,   -- 757
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 758
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 759
      .br (.ne (.var "sn") (.var "ov")) 764,   -- 760
      .assign "ov" (.var "sn"),   -- 761
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 762
      .jmp 760,   -- 763
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 764
      .jmp 803,   -- 765
      .assign "fdt" (.var "kT"),   -- 766
      .assign "ra" (.var "kA"),   -- 767
      .assign "rb" (.var "kB"),   -- 768
      .assign "fa" (.var "kRd"),   -- 769
      .assign "fb" (.var "kWr"),   -- 770
      .assign "fd" (.var "ra"),   -- 771
      .assign "f" (.var "fa"),   -- 772
      .choose "cloexec" (.lit 2),   -- 773
      .assign "l" (.var "fdt"),   -- 774
      .assign "me" .cpu,   -- 775
      .load "self" (Ref.at "current" (.var "me")),   -- 776
      .br .tt 783,   -- 777
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 778
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 782,   -- 779
      .jmp 783,   -- 780
      .jmp 782,   -- 781
      .jmp 777,   -- 782
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 783
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 784
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 785
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 786
      .assign "fd" (.var "rb"),   -- 787
      .assign "f" (.var "fb"),   -- 788
      .choose "cloexec" (.lit 2),   -- 789
      .assign "l" (.var "fdt"),   -- 790
      .assign "me" .cpu,   -- 791
      .load "self" (Ref.at "current" (.var "me")),   -- 792
      .br .tt 799,   -- 793
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 794
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 798,   -- 795
      .jmp 799,   -- 796
      .jmp 798,   -- 797
      .jmp 793,   -- 798
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 799
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 800
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 801
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 802
      .jmp 804,   -- 803
      .jmp 805,   -- 804
      .jmp 2   -- 805
    ] 

set_option maxRecDepth 40000 in
theorem progA_eq : progA = progAL := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread holds its table's lock (`l`): from a successful
exchange to the release, at each site of the twelve functions (copy,
install, lookup, close, dup2, the flag's read and set, exec's close,
the two reserves, the commit, the giving back), the copies in the
test's last two operations among them. -/
def hCp (c : Cpu) : Prop :=
  (c.pc = 36 ∧ c.l "old" = 0) ∨ c.pc = 37 ∨ (40 ≤ c.pc ∧ c.pc ≤ 51)
def hIn (c : Cpu) : Prop :=
  (c.pc = 98 ∧ c.l "old" = 0) ∨ c.pc = 99 ∨ (102 ≤ c.pc ∧ c.pc ≤ 109) ∨ (112 ≤ c.pc ∧ c.pc ≤ 115) ∨
    (c.pc = 505 ∧ c.l "old" = 0) ∨ c.pc = 506 ∨ (509 ≤ c.pc ∧ c.pc ≤ 516) ∨ (519 ≤ c.pc ∧ c.pc ≤ 522)
def hLu (c : Cpu) : Prop :=
  (c.pc = 135 ∧ c.l "old" = 0) ∨ c.pc = 136 ∨ (139 ≤ c.pc ∧ c.pc ≤ 143) ∨ (c.pc = 475 ∧ c.l "old" = 0) ∨
    c.pc = 476 ∨ (479 ≤ c.pc ∧ c.pc ≤ 483)
def hCl (c : Cpu) : Prop :=
  (c.pc = 159 ∧ c.l "old" = 0) ∨ c.pc = 160 ∨ (163 ≤ c.pc ∧ c.pc ≤ 166)
def hDp (c : Cpu) : Prop :=
  (c.pc = 192 ∧ c.l "old" = 0) ∨ c.pc = 193 ∨ (196 ≤ c.pc ∧ c.pc ≤ 198) ∨ (200 ≤ c.pc ∧ c.pc ≤ 203) ∨
  (206 ≤ c.pc ∧ c.pc ≤ 214)
def hGc (c : Cpu) : Prop :=
  (c.pc = 238 ∧ c.l "old" = 0) ∨ c.pc = 239 ∨ (242 ≤ c.pc ∧ c.pc ≤ 246) ∨ (c.pc = 542 ∧ c.l "old" = 0) ∨
    c.pc = 543 ∨ (546 ≤ c.pc ∧ c.pc ≤ 550)
def hSc (c : Cpu) : Prop :=
  (c.pc = 262 ∧ c.l "old" = 0) ∨ c.pc = 263 ∨ (266 ≤ c.pc ∧ c.pc ≤ 271) ∨ (c.pc = 561 ∧ c.l "old" = 0) ∨
    c.pc = 562 ∨ (565 ≤ c.pc ∧ c.pc ≤ 570)
def hCe (c : Cpu) : Prop :=
  (c.pc = 393 ∧ c.l "old" = 0) ∨ c.pc = 394 ∨ (397 ≤ c.pc ∧ c.pc ≤ 408)
def hR1 (c : Cpu) : Prop :=
  (c.pc = 287 ∧ c.l "old" = 0) ∨ c.pc = 288 ∨ (291 ≤ c.pc ∧ c.pc ≤ 297) ∨ (300 ≤ c.pc ∧ c.pc ≤ 303) ∨
    (c.pc = 623 ∧ c.l "old" = 0) ∨ c.pc = 624 ∨ (627 ≤ c.pc ∧ c.pc ≤ 633) ∨ (636 ≤ c.pc ∧ c.pc ≤ 639) ∨
    (c.pc = 652 ∧ c.l "old" = 0) ∨ c.pc = 653 ∨ (656 ≤ c.pc ∧ c.pc ≤ 662) ∨ (665 ≤ c.pc ∧ c.pc ≤ 668)
def hR2 (c : Cpu) : Prop :=
  (c.pc = 318 ∧ c.l "old" = 0) ∨ c.pc = 319 ∨ (322 ≤ c.pc ∧ c.pc ≤ 328) ∨ (331 ≤ c.pc ∧ c.pc ≤ 334)
def hCm (c : Cpu) : Prop :=
  (c.pc = 358 ∧ c.l "old" = 0) ∨ c.pc = 359 ∨ (362 ≤ c.pc ∧ c.pc ≤ 365) ∨ (c.pc = 779 ∧ c.l "old" = 0) ∨
    c.pc = 780 ∨ (783 ≤ c.pc ∧ c.pc ≤ 786) ∨ (c.pc = 795 ∧ c.l "old" = 0) ∨ c.pc = 796 ∨
    (799 ≤ c.pc ∧ c.pc ≤ 802)
def hUr (c : Cpu) : Prop :=
  (c.pc = 372 ∧ c.l "old" = 0) ∨ c.pc = 373 ∨ (376 ≤ c.pc ∧ c.pc ≤ 377) ∨ (c.pc = 686 ∧ c.l "old" = 0) ∨
    c.pc = 687 ∨ (690 ≤ c.pc ∧ c.pc ≤ 691) ∨ (c.pc = 734 ∧ c.l "old" = 0) ∨ c.pc = 735 ∨
    (738 ≤ c.pc ∧ c.pc ≤ 739) ∨ (c.pc = 746 ∧ c.l "old" = 0) ∨ c.pc = 747 ∨ (750 ≤ c.pc ∧ c.pc ≤ 751)
def holdsL (c : Cpu) : Prop :=
  hCp c ∨ hIn c ∨ hLu c ∨ hCl c ∨ hDp c ∨ hGc c ∨ hSc c ∨ hCe c ∨ hR1 c ∨ hR2 c ∨ hCm c ∨ hUr c

/-- The copy's new table `nt` is this CPU's alone: from the allocator's
count store to the release of the source. -/
def copyLive (c : Cpu) : Prop := (c.pc = 25 ∨ (27 ≤ c.pc ∧ c.pc ≤ 51)) ∧ c.l "nt" ≠ 0
/-- The allocator has claimed `nt`, its count not yet stored. -/
def allocWin (c : Cpu) : Prop := ((c.pc = 9 ∨ c.pc = 23) ∧ c.l "ok" = 0) ∨ c.pc = 10 ∨ c.pc = 24
/-- The last share of `fdt` is gone and this CPU is closing it: from
the successful exchange that took the count to zero to the free. -/
def tearing (c : Cpu) : Prop :=
  ((c.pc = 423 ∨ c.pc = 426) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 427 ∧ c.l "ov" = 1) ∨
  (430 ≤ c.pc ∧ c.pc ≤ 445)

/-- The tables whose slots this CPU may write, or whose words its
clauses read: the one whose lock it holds, the copy it is filling, the
one it is allocating, the one it is closing. At most one CPU has a
stake in a table (`Inv.excl`). -/
def stake (c : Cpu) (t : Nat) : Prop :=
  (holdsL c ∧ c.l "l" = t) ∨ (copyLive c ∧ c.l "nt" = t) ∨ (allocWin c ∧ c.l "nt" = t) ∨
  (tearing c ∧ c.l "fdt" = t)

/-- A file put at the compare-and-swap loop at `b` still holds its
reference: until the exchange succeeds. -/
def putHeld (c : Cpu) (b : Nat) : Prop :=
  c.pc = b ∨ c.pc = b + 1 ∨ c.pc = b + 3 ∨ c.pc = b + 4 ∨
  ((c.pc = b + 2 ∨ c.pc = b + 5) ∧ c.l "sn" ≠ c.l "ov")

/-- The round's drop of `pf` has happened. -/
def pfDropped (c : Cpu) : Prop := ((c.pc = 452 ∨ c.pc = 455) ∧ c.l "sn" = c.l "ov") ∨ c.pc = 456
/-- The round's drop of `pt` has happened. -/
def ptDropped (c : Cpu) : Prop := ((c.pc = 423 ∨ c.pc = 426) ∧ c.l "sn" = c.l "ov") ∨
    (427 ≤ c.pc ∧ c.pc ≤ 446)

instance (c : Cpu) (b : Nat) : Decidable (putHeld c b) := by unfold putHeld; infer_instance
instance (c : Cpu) : Decidable (pfDropped c) := by unfold pfDropped; infer_instance
instance (c : Cpu) : Decidable (ptDropped c) := by unfold ptDropped; infer_instance

/-! ## What a CPU holds

The references a CPU holds, as the list of what it names: a file made
and not yet installed, a file looked up, a file whose slot was emptied
and not yet put, the round's file to drop; the file the thirteenth
operation looked up, until a slot takes it or it is put (`hf`), and
the fourteenth's two, from their making to their commits or their
puts (`fa`, `fb`). A value 0 names nothing and counts toward no
file. -/

def heldF (c : Cpu) : List Nat :=
  (if (c.pc = 86 ∧ c.l "ok" = 0) ∨ c.pc = 87 ∨ c.pc = 88 ∨ (c.pc = 596 ∧ c.l "ok" = 0) ∨ c.pc = 597 ∨
      (c.pc = 601 ∧ c.l "ok" = 0) ∨ c.pc = 602 then [c.l "nf"] else []) ++
  (if (89 ≤ c.pc ∧ c.pc ≤ 107) ∨ (113 ≤ c.pc ∧ c.pc ≤ 117) ∨ (c.pc = 118 ∧ 1024 ≤ c.l "r") ∨ c.pc = 120
   then [c.l "f"] else []) ++
  (if (142 ≤ c.pc ∧ c.pc ≤ 145) ∨ (482 ≤ c.pc ∧ c.pc ≤ 485) then [c.l "f"] else []) ++
  (if (165 ≤ c.pc ∧ c.pc ≤ 167) ∨ putHeld c 168 then [c.l "f"] else []) ++
  (if c.pc = 210 ∨ c.pc = 45 then [c.l "f"] else []) ++
  (if c.pc = 211 ∨ (213 ≤ c.pc ∧ c.pc ≤ 215) ∨ putHeld c 216 then [c.l "of"] else []) ++
  (if c.pc = 398 ∨ (404 ≤ c.pc ∧ c.pc ≤ 409) ∨ putHeld c 410 then [c.l "f"] else []) ++
  (if putHeld c 435 then [c.l "f"] else []) ++
  (if (c.pc = 347 ∧ c.l "ok" = 0) ∨ c.pc = 348 then [c.l "nf"] else []) ++
  (if 349 ≤ c.pc ∧ c.pc ≤ 363 then [c.l "f"] else []) ++
  (if (486 ≤ c.pc ∧ c.pc ≤ 489) ∨ putHeld c 490 ∨ (497 ≤ c.pc ∧ c.pc ≤ 514) ∨ (520 ≤ c.pc ∧ c.pc ≤ 524) ∨
      (c.pc = 525 ∧ 18446744073709547520 < c.l "r") ∨ putHeld c 526 ∨ (534 ≤ c.pc ∧ c.pc ≤ 576) ∨
      putHeld c 577 then [c.l "hf"] else []) ++
  (if (598 ≤ c.pc ∧ c.pc ≤ 604) ∨ putHeld c 605 ∨ ((c.pc = 612 ∨ c.pc = 614 ∨ c.pc = 705 ∨ c.pc = 719 ∨
    c.pc = 720) ∧ c.l "pr" < 18446744073709547521) ∨
      (615 ≤ c.pc ∧ c.pc ≤ 691) ∨ putHeld c 692 ∨ putHeld c 706 ∨ (721 ≤ c.pc ∧ c.pc ≤ 751) ∨
        putHeld c 752 ∨
      (766 ≤ c.pc ∧ c.pc ≤ 784) then [c.l "fa"] else []) ++
  (if (603 ≤ c.pc ∧ c.pc ≤ 604) ∨ ((c.pc = 612 ∨ c.pc = 614 ∨ c.pc = 705 ∨ c.pc = 719 ∨
    c.pc = 720) ∧ c.l "pr" < 18446744073709547521) ∨
      (615 ≤ c.pc ∧ c.pc ≤ 697) ∨ putHeld c 698 ∨ (706 ≤ c.pc ∧ c.pc ≤ 711) ∨ putHeld c 712 ∨
      (721 ≤ c.pc ∧ c.pc ≤ 757) ∨ putHeld c 758 ∨ (766 ≤ c.pc ∧ c.pc ≤ 800) then [c.l "fb"] else []) ++
  (if pfDropped c then [] else [c.l "pf"])

/-- The shares of tables a CPU holds: its own, the round's to drop, a
table it has just made or copied, a share it has just taken to offer. -/
def heldT (c : Cpu) : List Nat :=
  (if c.pc = 78 then [] else [c.l "tab"]) ++
  (if ptDropped c then [] else [c.l "pt"]) ++
  (if c.pc = 11 ∨ c.pc = 13 ∨ c.pc = 14 then [c.l "nt"] else []) ++
  (if c.pc = 25 ∨ (27 ≤ c.pc ∧ c.pc ≤ 53) ∨ ((c.pc = 54 ∨
    c.pc = 55) ∧ c.l "bx" ≠ 0) then [c.l "nt"] else []) ++
  (if c.pc = 64 ∨ ((c.pc = 65 ∨ c.pc = 66) ∧ c.l "bx" ≠ 0) then [c.l "tab"] else [])

/-- The slots a CPU has reserved and neither committed nor given
back, as the list of their words (`fdt * FD_MAX + slot`): from the
reserve's store of the mark, through its result `r` and the test's
`ra` (the first) or `rb` (the second), to the store that takes the
mark away again, the commit's or the giving back's. The second moves
to `ra` when the first is done with. A result at or above FD_MAX is
an error and names no slot. The fourteenth operation's two are held
the same way, each to its own commit or giving back; where its ways
out meet they are held exactly when its result is no error. -/
def heldR (c : Cpu) : List Nat :=
  (if (297 ≤ c.pc ∧ c.pc ≤ 298) ∨ (633 ≤ c.pc ∧ c.pc ≤ 634) ∨ (662 ≤ c.pc ∧ c.pc ≤ 663)
   then [c.l "fdt" * 1024 + c.l "i"] else []) ++
  (if (c.pc = 299 ∨ c.pc = 306 ∨ c.pc = 635 ∨ c.pc = 642 ∨ c.pc = 664 ∨ c.pc = 671) ∧ c.l "r" < 1024
   then [c.l "fdt" * 1024 + c.l "r"] else []) ++
  (if ((307 ≤ c.pc ∧ c.pc ≤ 362) ∨ (367 ≤ c.pc ∧ c.pc ≤ 376) ∨ (379 ≤ c.pc ∧ c.pc ≤ 380) ∨
       (643 ≤ c.pc ∧ c.pc ≤ 690) ∨ ((c.pc = 705 ∨ c.pc = 719 ∨
         c.pc = 720) ∧ c.l "pr" < 18446744073709547521) ∨
       (721 ≤ c.pc ∧ c.pc ≤ 738) ∨ (766 ≤ c.pc ∧ c.pc ≤ 783)) ∧ c.l "ra" < 1024
   then [c.l "fdt" * 1024 + c.l "ra"] else []) ++
  (if 328 ≤ c.pc ∧ c.pc ≤ 329 then [c.l "fdt" * 1024 + c.l "i"] else []) ++
  (if (c.pc = 330 ∨ c.pc = 337) ∧ c.l "r" < 1024 then [c.l "fdt" * 1024 + c.l "r"] else []) ++
  (if ((338 ≤ c.pc ∧ c.pc ≤ 378) ∨ (672 ≤ c.pc ∧ c.pc ≤ 679) ∨
       ((c.pc = 705 ∨ c.pc = 719 ∨ c.pc = 720) ∧ c.l "pr" < 18446744073709547521) ∨
       (721 ≤ c.pc ∧ c.pc ≤ 750) ∨ (766 ≤ c.pc ∧ c.pc ≤ 799)) ∧ c.l "rb" < 1024
   then [c.l "fdt" * 1024 + c.l "rb"] else [])

/-! ## The invariant -/

/-- Slots are counted below this bound: every table is below NT + 1. -/
def SB : Nat := (NT + 1) * FDMAX

/-- The per-CPU facts about its own locals, by pc. -/
structure LocOK (c : Cpu) : Prop where
  pcMax : c.pc ≤ 805
  dead : c.pc ≠ 30 ∧ c.pc ≠ 38 ∧ c.pc ≠ 100 ∧ c.pc ≠ 112 ∧ c.pc ≠ 137 ∧ c.pc ≠ 161 ∧ c.pc ≠ 194 ∧
    c.pc ≠ 200 ∧ c.pc ≠ 240 ∧ c.pc ≠ 264 ∧ c.pc ≠ 395 ∧ c.pc ≠ 429 ∧ c.pc ≠ 206 ∧ c.pc ≠ 289 ∧
    c.pc ≠ 300 ∧ c.pc ≠ 320 ∧ c.pc ≠ 331 ∧ c.pc ≠ 360 ∧ c.pc ≠ 374 ∧ c.pc ≠ 477 ∧ c.pc ≠ 507 ∧ c.pc ≠ 519 ∧ c.pc ≠ 544 ∧ c.pc ≠ 563 ∧ c.pc ≠ 625 ∧ c.pc ≠ 636 ∧ c.pc ≠ 654 ∧ c.pc ≠ 665 ∧ c.pc ≠ 688 ∧ c.pc ≠ 736 ∧ c.pc ≠ 748 ∧ c.pc ≠ 781 ∧ c.pc ≠ 797
  bTab : c.l "tab" ≤ NT
  bPt : c.l "pt" ≤ NT
  bNt : c.l "nt" ≤ NT
  bFdt : c.l "fdt" ≤ NT
  bSrc : c.l "src" ≤ NT
  /-- The lock sites: `me` before the load of `self`, `self` through the loop. -/
  me : (c.pc = 33 ∨ c.pc = 95 ∨ c.pc = 132 ∨ c.pc = 156 ∨ c.pc = 189 ∨ c.pc = 235 ∨ c.pc = 259 ∨
    c.pc = 390 ∨ c.pc = 284 ∨ c.pc = 315 ∨ c.pc = 355 ∨ c.pc = 369 ∨ c.pc = 472 ∨ c.pc = 502 ∨ c.pc = 539 ∨
    c.pc = 558 ∨ c.pc = 620 ∨ c.pc = 649 ∨ c.pc = 683 ∨ c.pc = 731 ∨ c.pc = 743 ∨ c.pc = 776 ∨
    c.pc = 792) → c.l "me" = c.id
  self : ((34 ≤ c.pc ∧ c.pc ≤ 39) ∨ (96 ≤ c.pc ∧ c.pc ≤ 101) ∨ (133 ≤ c.pc ∧ c.pc ≤ 138) ∨
    (157 ≤ c.pc ∧ c.pc ≤ 162) ∨ (190 ≤ c.pc ∧ c.pc ≤ 195) ∨ (236 ≤ c.pc ∧ c.pc ≤ 241) ∨
    (260 ≤ c.pc ∧ c.pc ≤ 265) ∨ (391 ≤ c.pc ∧ c.pc ≤ 396) ∨ (285 ≤ c.pc ∧ c.pc ≤ 290) ∨
    (316 ≤ c.pc ∧ c.pc ≤ 321) ∨ (356 ≤ c.pc ∧ c.pc ≤ 361) ∨ (370 ≤ c.pc ∧ c.pc ≤ 375) ∨
    (473 ≤ c.pc ∧ c.pc ≤ 478) ∨ (503 ≤ c.pc ∧ c.pc ≤ 508) ∨ (540 ≤ c.pc ∧ c.pc ≤ 545) ∨
    (559 ≤ c.pc ∧ c.pc ≤ 564) ∨ (621 ≤ c.pc ∧ c.pc ≤ 626) ∨ (650 ≤ c.pc ∧ c.pc ≤ 655) ∨
    (684 ≤ c.pc ∧ c.pc ≤ 689) ∨ (732 ≤ c.pc ∧ c.pc ≤ 737) ∨ (744 ≤ c.pc ∧ c.pc ≤ 749) ∨
    (777 ≤ c.pc ∧ c.pc ≤ 782) ∨ (793 ≤ c.pc ∧ c.pc ≤ 798)) → c.l "self" = c.id + 1
  /-- The lock is the table's. -/
  lSrc : (32 ≤ c.pc ∧ c.pc ≤ 51) → c.l "l" = c.l "src"
  lIn : ((94 ≤ c.pc ∧ c.pc ≤ 115) ∨ (501 ≤ c.pc ∧ c.pc ≤ 522)) → c.l "l" = c.l "fdt"
  lLu : ((131 ≤ c.pc ∧ c.pc ≤ 143) ∨ (471 ≤ c.pc ∧ c.pc ≤ 483)) → c.l "l" = c.l "fdt"
  lCl : (155 ≤ c.pc ∧ c.pc ≤ 166) → c.l "l" = c.l "fdt"
  lDp : (188 ≤ c.pc ∧ c.pc ≤ 214) → c.l "l" = c.l "fdt"
  lGc : ((234 ≤ c.pc ∧ c.pc ≤ 246) ∨ (538 ≤ c.pc ∧ c.pc ≤ 550)) → c.l "l" = c.l "fdt"
  lSc : ((258 ≤ c.pc ∧ c.pc ≤ 271) ∨ (557 ≤ c.pc ∧ c.pc ≤ 570)) → c.l "l" = c.l "fdt"
  lCe : (389 ≤ c.pc ∧ c.pc ≤ 408) → c.l "l" = c.l "fdt"
  /-- The table an operation is on is the CPU's own, and is one. -/
  srcTab : (20 ≤ c.pc ∧ c.pc ≤ 51) → c.l "src" = c.l "tab"
  fdtSh : c.pc = 63 → c.l "fdt" = c.l "tab"
  fdtIn : ((88 ≤ c.pc ∧ c.pc ≤ 117) ∨ (468 ≤ c.pc ∧ c.pc ≤ 582)) → c.l "fdt" = c.l "tab"
  fdtLu : ((127 ≤ c.pc ∧ c.pc ≤ 145) ∨ c.pc = 466 ∨ (468 ≤ c.pc ∧ c.pc ≤ 582)) → c.l "fdt" = c.l "tab"
  fdtCl : (151 ≤ c.pc ∧ c.pc ≤ 177) → c.l "fdt" = c.l "tab"
  fdtDp : (182 ≤ c.pc ∧ c.pc ≤ 225) → c.l "fdt" = c.l "tab"
  fdtGc : ((230 ≤ c.pc ∧ c.pc ≤ 248) ∨ (468 ≤ c.pc ∧ c.pc ≤ 582)) → c.l "fdt" = c.l "tab"
  fdtSc : ((253 ≤ c.pc ∧ c.pc ≤ 273) ∨ (468 ≤ c.pc ∧ c.pc ≤ 582)) → c.l "fdt" = c.l "tab"
  fdtCe : (386 ≤ c.pc ∧ c.pc ≤ 418) → c.l "fdt" = c.l "tab"
  tabCp : (19 ≤ c.pc ∧ c.pc ≤ 58) → c.l "tab" ≠ 0
  tabSh : (62 ≤ c.pc ∧ c.pc ≤ 68) → c.l "tab" ≠ 0
  tabIn : ((83 ≤ c.pc ∧ c.pc ≤ 122) ∨ (468 ≤ c.pc ∧ c.pc ≤ 582)) → c.l "tab" ≠ 0
  tabLu : ((126 ≤ c.pc ∧ c.pc ≤ 146) ∨ (468 ≤ c.pc ∧ c.pc ≤ 582)) → c.l "tab" ≠ 0
  tabCl : (150 ≤ c.pc ∧ c.pc ≤ 177) → c.l "tab" ≠ 0
  tabDp : (181 ≤ c.pc ∧ c.pc ≤ 225) → c.l "tab" ≠ 0
  tabGc : ((229 ≤ c.pc ∧ c.pc ≤ 248) ∨ (468 ≤ c.pc ∧ c.pc ≤ 582)) → c.l "tab" ≠ 0
  tabSc : ((252 ≤ c.pc ∧ c.pc ≤ 273) ∨ (468 ≤ c.pc ∧ c.pc ≤ 582)) → c.l "tab" ≠ 0
  tabCe : (385 ≤ c.pc ∧ c.pc ≤ 418) → c.l "tab" ≠ 0
  tabZ : ((6 ≤ c.pc ∧ c.pc ≤ 14) ∨ c.pc = 72) → c.l "tab" = 0
  fdtPt : (421 ≤ c.pc ∧ c.pc ≤ 445) → c.l "fdt" = c.l "pt"
  ptNZ : (420 ≤ c.pc ∧ c.pc ≤ 446) → c.l "pt" ≠ 0
  /-- The round's drops are empty outside their windows. -/
  ptZ : (c.pc ≤ 55 ∨ (60 ≤ c.pc ∧ c.pc ≤ 66) ∨ (70 ≤ c.pc ∧ c.pc ≤ 77) ∨ (81 ≤ c.pc ∧ c.pc ≤ 418) ∨
    447 ≤ c.pc) → c.l "pt" = 0
  pfZ : (c.pc ≤ 120 ∨ (124 ≤ c.pc ∧ c.pc ≤ 145) ∨ (148 ≤ c.pc ∧ c.pc ≤ 418) ∨ 457 ≤ c.pc) → c.l "pf" = 0
  /-- A table being made or copied is one. -/
  ntNZ : ((8 ≤ c.pc ∧ c.pc ≤ 10) ∨ (22 ≤ c.pc ∧ c.pc ≤ 24) ∨ c.pc = 25 ∨ (31 ≤ c.pc ∧ c.pc ≤ 51)) →
    c.l "nt" ≠ 0
  /-- Indices in range. -/
  iCp1 : (41 ≤ c.pc ∧ c.pc ≤ 50) → c.l "i" ≤ 1024
  iCp2 : (42 ≤ c.pc ∧ c.pc ≤ 49) → c.l "i" < 1024
  minfdB : ((93 ≤ c.pc ∧ c.pc ≤ 102) ∨ (500 ≤ c.pc ∧ c.pc ≤ 509)) → c.l "minfd" < 1024
  iIn1 : ((103 ≤ c.pc ∧ c.pc ≤ 114) ∨ (510 ≤ c.pc ∧ c.pc ≤ 521)) → c.l "i" ≤ 1024
  iIn2 : ((104 ≤ c.pc ∧ c.pc ≤ 113) ∨ (511 ≤ c.pc ∧ c.pc ≤ 520)) → c.l "i" < 1024
  fdLu : ((130 ≤ c.pc ∧ c.pc ≤ 143) ∨ (470 ≤ c.pc ∧ c.pc ≤ 483)) → c.l "fd" < 1024
  fdCl : (154 ≤ c.pc ∧ c.pc ≤ 166) → c.l "fd" < 1024
  fdDp : (187 ≤ c.pc ∧ c.pc ≤ 214) → c.l "oldfd" < 1024 ∧ c.l "newfd" < 1024
  fdGc : ((233 ≤ c.pc ∧ c.pc ≤ 246) ∨ (537 ≤ c.pc ∧ c.pc ≤ 550)) → c.l "fd" < 1024
  fdSc : ((257 ≤ c.pc ∧ c.pc ≤ 271) ∨ (556 ≤ c.pc ∧ c.pc ≤ 570)) → c.l "fd" < 1024
  iCe1 : (387 ≤ c.pc ∧ c.pc ≤ 417) → c.l "i" ≤ 1024
  iCe2 : (399 ≤ c.pc ∧ c.pc ≤ 406) → c.l "i" < 1024
  iTd1 : (431 ≤ c.pc ∧ c.pc ≤ 444) → c.l "i" ≤ 1024
  iTd2 : (432 ≤ c.pc ∧ c.pc ≤ 443) → c.l "i" < 1024
  iTd3 : c.pc = 445 → c.l "i" = 1024
  /-- install's result. -/
  rIn : ((92 ≤ c.pc ∧ c.pc ≤ 109) ∨ (113 ≤ c.pc ∧ c.pc ≤ 116) ∨ (499 ≤ c.pc ∧ c.pc ≤ 516) ∨
    (520 ≤ c.pc ∧ c.pc ≤ 523)) → c.l "r" = 2 ^ 64 - 24
  rIn2 : (c.pc = 111 ∨ c.pc = 518 ∨ c.pc = 635 ∨ c.pc = 664) → c.l "r" < 1024
  /-- exec's close: nothing taken inside the scan, then the slot's file. -/
  fCe0 : (399 ≤ c.pc ∧ c.pc ≤ 402) → c.l "f" = 0
  fCeS : c.pc = 403 → c.l "f" = c.l "s"
  /-- The round's file drop puts `pf`. -/
  fPf : (450 ≤ c.pc ∧ c.pc ≤ 455) → c.l "f" = c.l "pf"
  /-- A file made is one of the test's. -/
  nfB : ((85 ≤ c.pc ∧ c.pc ≤ 88) ∨ (346 ≤ c.pc ∧ c.pc ≤ 348) ∨ (595 ≤ c.pc ∧ c.pc ≤ 597) ∨
    (600 ≤ c.pc ∧ c.pc ≤ 602)) → 1 ≤ c.l "nf" ∧ c.l "nf" ≤ NF
  nfC : (c.pc = 84 ∨ c.pc = 345 ∨ c.pc = 594 ∨ c.pc = 599) → c.l "nf" < NF
  /-- lookup's file before the range check. -/
  fLu0 : (c.pc = 129 ∨ c.pc = 469) → c.l "f" = 0
  /-- An offer the box refused. -/
  bxNZ : (c.pc = 55 ∨ c.pc = 66) → c.l "bx" ≠ 0
  /-- The reserving operation: the table, the locks, the indices. -/
  lR1 : ((283 ≤ c.pc ∧ c.pc ≤ 303) ∨ (619 ≤ c.pc ∧ c.pc ≤ 639) ∨
    (648 ≤ c.pc ∧ c.pc ≤ 668)) → c.l "l" = c.l "fdt"
  lR2 : (314 ≤ c.pc ∧ c.pc ≤ 334) → c.l "l" = c.l "fdt"
  lCm : ((354 ≤ c.pc ∧ c.pc ≤ 365) ∨ (775 ≤ c.pc ∧ c.pc ≤ 786) ∨
    (791 ≤ c.pc ∧ c.pc ≤ 802)) → c.l "l" = c.l "fdt"
  lUr : ((368 ≤ c.pc ∧ c.pc ≤ 377) ∨ (682 ≤ c.pc ∧ c.pc ≤ 691) ∨ (730 ≤ c.pc ∧ c.pc ≤ 739) ∨
    (742 ≤ c.pc ∧ c.pc ≤ 751)) → c.l "l" = c.l "fdt"
  fdtRs : ((278 ≤ c.pc ∧ c.pc ≤ 382) ∨ c.pc = 586 ∨ (589 ≤ c.pc ∧ c.pc ≤ 719) ∨
    (721 ≤ c.pc ∧ c.pc ≤ 803)) → c.l "fdt" = c.l "tab"
  tabRs : ((277 ≤ c.pc ∧ c.pc ≤ 382) ∨ (589 ≤ c.pc ∧ c.pc ≤ 719) ∨
    (721 ≤ c.pc ∧ c.pc ≤ 803)) → c.l "tab" ≠ 0
  minfdR1 : ((282 ≤ c.pc ∧ c.pc ≤ 291) ∨ (618 ≤ c.pc ∧ c.pc ≤ 627) ∨
    (647 ≤ c.pc ∧ c.pc ≤ 656)) → c.l "minfd" < 1024
  minfdR2 : (313 ≤ c.pc ∧ c.pc ≤ 322) → c.l "minfd" < 1024
  iR1a : ((292 ≤ c.pc ∧ c.pc ≤ 302) ∨ (628 ≤ c.pc ∧ c.pc ≤ 638) ∨ (657 ≤ c.pc ∧ c.pc ≤ 667)) → c.l "i" ≤ 1024
  iR1b : ((293 ≤ c.pc ∧ c.pc ≤ 301) ∨ (629 ≤ c.pc ∧ c.pc ≤ 637) ∨ (658 ≤ c.pc ∧ c.pc ≤ 666)) → c.l "i" < 1024
  iR2a : (323 ≤ c.pc ∧ c.pc ≤ 333) → c.l "i" ≤ 1024
  iR2b : (324 ≤ c.pc ∧ c.pc ≤ 332) → c.l "i" < 1024
  /-- A reserve's result: EMFILE until a slot is marked. -/
  rR1 : ((281 ≤ c.pc ∧ c.pc ≤ 297) ∨ (301 ≤ c.pc ∧ c.pc ≤ 304) ∨ (617 ≤ c.pc ∧ c.pc ≤ 633) ∨
    (637 ≤ c.pc ∧ c.pc ≤ 640) ∨ (646 ≤ c.pc ∧ c.pc ≤ 662) ∨
    (666 ≤ c.pc ∧ c.pc ≤ 669)) → c.l "r" = 2 ^ 64 - 24
  rR2 : ((312 ≤ c.pc ∧ c.pc ≤ 328) ∨ (332 ≤ c.pc ∧ c.pc ≤ 335)) → c.l "r" = 2 ^ 64 - 24
  /-- No second slot until the second reserve answers. -/
  rbNo : (279 ≤ c.pc ∧ c.pc ≤ 337) → c.l "rb" = 1024
  /-- The first slot is one while it is held, and is the one finished. -/
  raB : ((308 ≤ c.pc ∧ c.pc ≤ 338) ∨ (340 ≤ c.pc ∧ c.pc ≤ 378) ∨ (644 ≤ c.pc ∧ c.pc ≤ 704) ∨
    (721 ≤ c.pc ∧ c.pc ≤ 803)) → c.l "ra" < 1024
  fdRa : ((341 ≤ c.pc ∧ c.pc ≤ 378) ∨ (681 ≤ c.pc ∧ c.pc ≤ 691) ∨ (729 ≤ c.pc ∧ c.pc ≤ 739) ∨
    (772 ≤ c.pc ∧ c.pc ≤ 786)) → c.l "fd" = c.l "ra"
  /-- The second slot has moved to `ra`, or there was none, once the
  first is done with. -/
  rbHead : c.pc = 339 → (c.l "ra" < 1024 ∨ c.l "rb" = 1024)
  rbEnd : c.pc = 380 → c.l "rb" = 1024
  /-- No file until one is made. -/
  fRs0 : (342 ≤ c.pc ∧ c.pc ≤ 348) → c.l "f" = 0
  /-- The round's first choice, until its second. -/
  opB : (4 ≤ c.pc ∧ c.pc ≤ 458) → c.l "op" < 13
  /-- The thirteenth operation: no file looked up, or the file held
  is the one the install hands on. -/
  hfZ : c.pc = 487 → c.l "hf" = 0
  hfNZ : (488 ≤ c.pc ∧ c.pc ≤ 582) → c.l "hf" ≠ 0
  fHf : ((486 ≤ c.pc ∧ c.pc ≤ 489) ∨ (497 ≤ c.pc ∧ c.pc ≤ 521)) → c.l "f" = c.l "hf"
  /-- The fourteenth: a reserve answers a slot or an error; past a
  failed reserve its answer is an error, and so is the result of a
  call that keeps no slot; with result 0 both slots are kept. -/
  rvE : (c.pc = 642 ∨ c.pc = 671) → (c.l "r" < 1024 ∨ 18446744073709547521 ≤ c.l "r")
  raE : c.pc = 643 → (c.l "ra" < 1024 ∨ 18446744073709547521 ≤ c.l "ra")
  rbE : c.pc = 672 → (c.l "rb" < 1024 ∨ 18446744073709547521 ≤ c.l "rb")
  raErr : (706 ≤ c.pc ∧ c.pc ≤ 718) → 18446744073709547521 ≤ c.l "ra"
  rbErr : (680 ≤ c.pc ∧ c.pc ≤ 704) → 18446744073709547521 ≤ c.l "rb"
  prErr : (c.pc = 588 ∨ c.pc = 592) → 18446744073709547521 ≤ c.l "pr"
  pr0 : (c.pc = 604 ∨ c.pc = 679) → c.l "pr" = 0
  rbB : ((673 ≤ c.pc ∧ c.pc ≤ 679) ∨ (721 ≤ c.pc ∧ c.pc ≤ 803)) → c.l "rb" < 1024
  fdRb : ((741 ≤ c.pc ∧ c.pc ≤ 751) ∨ (788 ≤ c.pc ∧ c.pc ≤ 802)) → c.l "fd" = c.l "rb"
  fFa : (773 ≤ c.pc ∧ c.pc ≤ 784) → c.l "f" = c.l "fa"
  fFb : (789 ≤ c.pc ∧ c.pc ≤ 800) → c.l "f" = c.l "fb"
  /-- The two files made are files, while the operation has them. -/
  faNZ : ((598 ≤ c.pc ∧ c.pc ≤ 612) ∨ (615 ≤ c.pc ∧ c.pc ≤ 704) ∨ (706 ≤ c.pc ∧ c.pc ≤ 718) ∨
    (721 ≤ c.pc ∧ c.pc ≤ 803)) → 1 ≤ c.l "fa"
  fbNZ : ((603 ≤ c.pc ∧ c.pc ≤ 604) ∨ (615 ≤ c.pc ∧ c.pc ≤ 704) ∨ (706 ≤ c.pc ∧ c.pc ≤ 718) ∨
    (721 ≤ c.pc ∧ c.pc ≤ 803)) → 1 ≤ c.l "fb"
  mkB : (c.pc = 612 ∨ c.pc = 614) → (18446744073709547521 ≤ c.l "pr" ∨ (1 ≤ c.l "fa" ∧ 1 ≤ c.l "fb"))
  /-- The record names the table, the slots and the files, from its
  keeping on. -/
  kT : ((674 ≤ c.pc ∧ c.pc ≤ 679) ∨ (721 ≤ c.pc ∧ c.pc ≤ 803)) → c.l "kT" = c.l "fdt"
  kA : ((675 ≤ c.pc ∧ c.pc ≤ 679) ∨ (721 ≤ c.pc ∧ c.pc ≤ 803)) → c.l "kA" = c.l "ra"
  kB : ((676 ≤ c.pc ∧ c.pc ≤ 679) ∨ (721 ≤ c.pc ∧ c.pc ≤ 803)) → c.l "kB" = c.l "rb"
  kRd : ((677 ≤ c.pc ∧ c.pc ≤ 679) ∨ (721 ≤ c.pc ∧ c.pc ≤ 803)) → c.l "kRd" = c.l "fa"
  kWr : ((678 ≤ c.pc ∧ c.pc ≤ 679) ∨ (721 ≤ c.pc ∧ c.pc ≤ 803)) → c.l "kWr" = c.l "fb"
  /-- Where the ways out of the first half meet: an error, or both
  slots held in the CPU's own table and the record of them kept. -/
  jB : (c.pc = 705 ∨ c.pc = 719 ∨ c.pc = 720) →
    (18446744073709547521 ≤ c.l "pr" ∨
      (c.l "fdt" = c.l "tab" ∧ c.l "tab" ≠ 0 ∧ c.l "ra" < 1024 ∧ c.l "rb" < 1024 ∧
      c.l "kT" = c.l "fdt" ∧ c.l "kA" = c.l "ra" ∧ c.l "kB" = c.l "rb" ∧ c.l "kRd" = c.l "fa" ∧
      c.l "kWr" = c.l "fb" ∧ 1 ≤ c.l "fa" ∧ 1 ≤ c.l "fb"))

/-- The per-CPU facts about shared words: the CPU's `current`, the
lock it holds, and what a CPU with a stake in a table knows of it. -/
structure GlobOK (g : Store) (c : Cpu) : Prop where
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  holds : holdsL c → g "owner" (c.l "l") = c.id + 1
  /-- The copy's new table: one share, and empty above the scan. -/
  cpRefs : copyLive c → g "refs" (c.l "nt") = 1
  cpFresh0 : (c.pc = 25 ∨ (27 ≤ c.pc ∧ c.pc ≤ 40)) → c.l "nt" ≠ 0 →
    ∀ j, j < 1024 → g "slot" (c.l "nt" * 1024 + j) = 0
  cpFreshA : ((41 ≤ c.pc ∧ c.pc ≤ 45) ∨
    c.pc = 50) → ∀ j, c.l "i" ≤ j → j < 1024 → g "slot" (c.l "nt" * 1024 + j) = 0
  cpFreshB : (46 ≤ c.pc ∧ c.pc ≤ 49) → ∀ j, c.l "i" < j → j < 1024 → g "slot" (c.l "nt" * 1024 + j) = 0
  cpSrc : (43 ≤ c.pc ∧ c.pc ≤ 44) → g "slot" (c.l "src" * 1024 + c.l "i") = c.l "f"
  /-- A table being made: allocated, no share, empty. -/
  alT : allocWin c → g "tlive" (c.l "nt") = 1 ∧ g "refs" (c.l "nt") = 0 ∧
    ∀ j, j < 1024 → g "slot" (c.l "nt" * 1024 + j) = 0
  /-- What the lock holder read. -/
  inS : ((105 ≤ c.pc ∧ c.pc ≤ 106) ∨
    (512 ≤ c.pc ∧ c.pc ≤ 513)) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "s"
  inZ : (c.pc = 107 ∨ c.pc = 514) → g "slot" (c.l "fdt" * 1024 + c.l "i") = 0
  luF : ((140 ≤ c.pc ∧ c.pc ≤ 141) ∨
    (480 ≤ c.pc ∧ c.pc ≤ 481)) → g "slot" (c.l "fdt" * 1024 + c.l "fd") = c.l "f"
  clF : c.pc = 164 → g "slot" (c.l "fdt" * 1024 + c.l "fd") = c.l "f"
  dpF : (c.pc = 197 ∨ (201 ≤ c.pc ∧ c.pc ≤ 203) ∨ (207 ≤ c.pc ∧ c.pc ≤ 209)) →
    g "slot" (c.l "fdt" * 1024 + c.l "oldfd") = c.l "f"
  dpO : (208 ≤ c.pc ∧ c.pc ≤ 210) → g "slot" (c.l "fdt" * 1024 + c.l "newfd") = c.l "of"
  ceS : (400 ≤ c.pc ∧ c.pc ≤ 403) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "s"
  /-- The table being closed: no share, allocated, emptied below the scan. -/
  tdTop : tearing c → g "refs" (c.l "fdt") = 0 ∧ g "tlive" (c.l "fdt") = 1
  tdZero : (431 ≤ c.pc ∧ c.pc ≤ 445) → ∀ j, j < c.l "i" → g "slot" (c.l "fdt" * 1024 + j) = 0
  tdF : (433 ≤ c.pc ∧ c.pc ≤ 434) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "f"
  tdCur : (435 ≤ c.pc ∧ c.pc ≤ 443) → g "slot" (c.l "fdt" * 1024 + c.l "i") = 0
  /-- What the lock holder read of a mark, and the slot it may take:
  empty and not reserved. -/
  inRv : (c.pc = 106 ∨ c.pc = 513) → g "resv" (c.l "fdt" * 1024 + c.l "i") = c.l "rv"
  inRZ : (c.pc = 107 ∨ c.pc = 514) → g "resv" (c.l "fdt" * 1024 + c.l "i") = 0
  dpRv : c.pc = 202 → g "resv" (c.l "fdt" * 1024 + c.l "newfd") = c.l "rv"
  dpRZ : (207 ≤ c.pc ∧ c.pc ≤ 210) → g "resv" (c.l "fdt" * 1024 + c.l "newfd") = 0
  r1S : ((294 ≤ c.pc ∧ c.pc ≤ 295) ∨ (630 ≤ c.pc ∧ c.pc ≤ 631) ∨
    (659 ≤ c.pc ∧ c.pc ≤ 660)) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "s"
  r1Rv : (c.pc = 295 ∨ c.pc = 631 ∨ c.pc = 660) → g "resv" (c.l "fdt" * 1024 + c.l "i") = c.l "rv"
  r1SZ : (c.pc = 296 ∨ c.pc = 632 ∨ c.pc = 661) → g "slot" (c.l "fdt" * 1024 + c.l "i") = 0
  r1RZ : (c.pc = 296 ∨ c.pc = 632 ∨ c.pc = 661) → g "resv" (c.l "fdt" * 1024 + c.l "i") = 0
  r2S : (325 ≤ c.pc ∧ c.pc ≤ 326) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "s"
  r2Rv : c.pc = 326 → g "resv" (c.l "fdt" * 1024 + c.l "i") = c.l "rv"
  r2SZ : c.pc = 327 → g "slot" (c.l "fdt" * 1024 + c.l "i") = 0
  r2RZ : c.pc = 327 → g "resv" (c.l "fdt" * 1024 + c.l "i") = 0
  /-- The commit, its mark gone: the slot still empty, as it was
  while reserved. -/
  cmSZ : (c.pc = 363 ∨ c.pc = 784 ∨ c.pc = 800) → g "slot" (c.l "fdt" * 1024 + c.l "fd") = 0
  cmRZ : (c.pc = 363 ∨ c.pc = 784 ∨ c.pc = 800) → g "resv" (c.l "fdt" * 1024 + c.l "fd") = 0

/-- The shared words a CPU's `GlobOK` reads. -/
def readsAt (c : Cpu) (w : String) (i : Nat) : Prop :=
  (w = "current" ∧ 1 ≤ c.pc ∧ i = c.id) ∨
  (w = "owner" ∧ holdsL c ∧ i = c.l "l") ∨
  (w = "slot" ∧ ∃ t, stake c t ∧ t * 1024 ≤ i ∧ i < t * 1024 + 1024) ∨
  (w = "refs" ∧ ((copyLive c ∧ i = c.l "nt") ∨ (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt"))) ∨
  (w = "tlive" ∧ ((allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt"))) ∨
  (w = "resv" ∧ ∃ t, stake c t ∧ t * 1024 ≤ i ∧ i < t * 1024 + 1024)

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  loc : ∀ c, LocOK (s.cpu c)
  glob : ∀ c, GlobOK s.g (s.cpu c)
  /-- At most one CPU has a stake in a table. -/
  excl : ∀ c c' t, c ≠ c' → stake (s.cpu c) t → stake (s.cpu c') t → False
  /-- The open-file count: a file's count is the slots naming it and
  the references the CPUs hold. -/
  fcount : ∀ x, 1 ≤ x → s.g "fcnt" x = countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldF c).count x)
  /-- A table's count is the shares: in the box and held. -/
  tcount : ∀ t, 1 ≤ t → s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) + cpuSum s.cpu (fun c => (heldT c).count t)
  boxB : s.g "box" 0 ≤ NT
  tlive1 : ∀ t, s.g "tlive" t ≤ 1
  /-- A table not allocated has no share and empty slots. -/
  dead : ∀ t, 1 ≤ t → t ≤ NT → s.g "tlive" t = 0 →
    s.g "refs" t = 0 ∧ ∀ j, j < 1024 → s.g "slot" (t * 1024 + j) = 0
  /-- Reserved slots. A slot's mark is the number of CPUs that hold
  it reserved, and that is at most one: a reserved slot is one CPU's
  from the reserve to the commit or the giving back, and is not
  handed out again meanwhile. -/
  rcount : ∀ a, s.g "resv" a = cpuSum s.cpu (fun c => (heldR c).count a)
  rone : ∀ a, s.g "resv" a ≤ 1
  /-- A reserved slot is empty: it names no file, so it holds no
  reference (`fcount` counts none for it) and no lookup, close, copy
  or exec sees a file in it. -/
  rempty : ∀ a, s.g "resv" a ≠ 0 → s.g "slot" a = 0

theorem cpuSum_init_R (a : Nat) : cpuSum (init n).cpu (fun c => (heldR c).count a) = 0 :=
  cpuSum_eq_zero fun c => by simp [heldR, init]

theorem countBelow_zero (m x : Nat) (hx : 1 ≤ x) : countBelow (fun _ _ => 0) "slot" x m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [countBelow, ih]; have : (0 = x) = False := by simp; omega
                 simp [this]

theorem cpuSum_init_F (x : Nat) (hx : 1 ≤ x) : cpuSum (init n).cpu (fun c => (heldF c).count x) = 0 :=
  cpuSum_eq_zero fun c => by
    have h0 : (0 == x) = false := by simp; omega
    simp [heldF, init, pfDropped, putHeld, List.count_cons, h0]

theorem cpuSum_init_T (t : Nat) (ht : 1 ≤ t) : cpuSum (init n).cpu (fun c => (heldT c).count t) = 0 :=
  cpuSum_eq_zero fun c => by
    have h0 : (0 == t) = false := by simp; omega
    simp [heldT, init, ptDropped, List.count_cons, h0]

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  loc := fun c => by constructor <;> simp [init, NT, NF]
  glob := fun c => by
    constructor <;> simp [init, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive, allocWin, tearing]
  excl := fun c c' t _ h _ => by
    simp [stake, init, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, copyLive, allocWin, tearing] at h
  fcount := fun x hx => by
    simp only [init]; rw [countBelow_zero _ _ hx]
    have := cpuSum_init_F (n := n) x hx; simp only [init] at this; rw [this]
  tcount := fun t ht => by
    have h0 : (0 = t) = False := by simp; omega
    simp only [init, h0, ite_false, Nat.zero_add]
    have := cpuSum_init_T (n := n) t ht; simp only [init] at this; rw [this]
  boxB := by simp [init]
  tlive1 := fun _ => by simp [init]
  dead := fun _ _ _ _ => by simp [init]
  rcount := fun a => by
    have := cpuSum_init_R (n := n) a; simp only [init] at this ⊢; rw [this]
  rone := fun _ => by simp [init]
  rempty := fun _ _ => by simp [init]

/-! ## The frame: what another CPU's step leaves alone -/

theorem rd_slot {c : Cpu} {t j : Nat} (hs : stake c t) (hj : j < 1024) : readsAt c "slot" (t * 1024 + j) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, t, hs, by omega, by omega⟩))
theorem rd_resv {c : Cpu} {t j : Nat} (hs : stake c t) (hj : j < 1024) : readsAt c "resv" (t * 1024 + j) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, t, hs, by omega, by omega⟩))))

/-- A lock holder, by the site it holds at. -/
theorem hold_hCp {c : Cpu} (h : hCp c) : holdsL c := Or.inl h
theorem hold_hIn {c : Cpu} (h : hIn c) : holdsL c := Or.inr (Or.inl h)
theorem hold_hLu {c : Cpu} (h : hLu c) : holdsL c := Or.inr (Or.inr (Or.inl h))
theorem hold_hCl {c : Cpu} (h : hCl c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem hold_hDp {c : Cpu} (h : hDp c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem hold_hGc {c : Cpu} (h : hGc c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
theorem hold_hSc {c : Cpu} (h : hSc c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
theorem hold_hCe {c : Cpu} (h : hCe c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
theorem hold_hR1 {c : Cpu} (h : hR1 c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
theorem hold_hR2 {c : Cpu} (h : hR2 c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
theorem hold_hCm {c : Cpu} (h : hCm c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
theorem hold_hUr {c : Cpu} (h : hUr c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))))))

/-- A lock holder's stake in the table an operation names. -/
theorem stake_at {c : Cpu} {x : String} (hh : holdsL c) (e : c.l "l" = c.l x) : stake c (c.l x) :=
  e ▸ Or.inl ⟨hh, rfl⟩

theorem stake_hold {c : Cpu} (hh : holdsL c) : stake c (c.l "l") := Or.inl ⟨hh, rfl⟩
theorem stake_hold' {c : Cpu} {x : String} (hh : holdsL c) (e : c.l "l" = c.l x) : stake c (c.l x) :=
  e ▸ stake_hold hh
theorem stake_copy {c : Cpu} (hc : copyLive c) : stake c (c.l "nt") := Or.inr (Or.inl ⟨hc, rfl⟩)
theorem stake_alloc {c : Cpu} (hc : allocWin c) : stake c (c.l "nt") := Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩))
theorem stake_tear {c : Cpu} (hc : tearing c) : stake c (c.l "fdt") := Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩))

/-- A commit's slot is one. -/
theorem cm_fd {c : Cpu} (hl : LocOK c) (hp : c.pc = 363 ∨ c.pc = 784 ∨ c.pc = 800) : c.l "fd" < 1024 := by
  rcases hp with h | h | h
  · have := hl.fdRa (by omega); have := hl.raB (by omega); omega
  · have := hl.fdRa (by omega); have := hl.raB (by omega); omega
  · have := hl.fdRb (by omega); have := hl.rbB (by omega); omega

/-- `GlobOK` reads only the words `readsAt` names. -/
theorem GlobOK.frame {g g' : Store} {c : Cpu} (hl : LocOK c) (h : GlobOK g c)
    (hg : ∀ w i, readsAt c w i → g' w i = g w i) : GlobOK g' c where
  cur := fun hp => by rw [hg "current" _ (Or.inl ⟨rfl, hp, rfl⟩)]; exact h.cur hp
  holds := fun hh => by rw [hg "owner" _ (Or.inr (Or.inl ⟨rfl, hh, rfl⟩))]; exact h.holds hh
  cpRefs := fun hc => by
    rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨hc, rfl⟩⟩))))]; exact h.cpRefs hc
  cpFresh0 := fun hp hnz j hj => by
    have hc : copyLive c := ⟨by omega, hnz⟩
    rw [hg "slot" _ (rd_slot (stake_copy hc) hj)]; exact h.cpFresh0 hp hnz j hj
  cpFreshA := fun hp j h1 hj => by
    have hc : copyLive c := ⟨by omega, hl.ntNZ (by omega)⟩
    rw [hg "slot" _ (rd_slot (stake_copy hc) hj)]; exact h.cpFreshA hp j h1 hj
  cpFreshB := fun hp j h1 hj => by
    have hc : copyLive c := ⟨by omega, hl.ntNZ (by omega)⟩
    rw [hg "slot" _ (rd_slot (stake_copy hc) hj)]; exact h.cpFreshB hp j h1 hj
  cpSrc := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hCp (by unfold hCp; omega)) (hl.lSrc (by omega))) (hl.iCp2 (by omega)))]
    exact h.cpSrc hp
  alT := fun ha => by
    obtain ⟨h1, h2, h3⟩ := h.alT ha
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [hg "tlive" _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨ha, rfl⟩⟩)))))]; exact h1
    · rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨ha, rfl⟩)⟩))))]; exact h2
    · rw [hg "slot" _ (rd_slot (stake_alloc ha) hj)]; exact h3 j hj
  inS := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inS hp
  inZ := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inZ hp
  luF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hLu (by unfold hLu; omega)) (hl.lLu (by omega))) (hl.fdLu (by omega)))]
    exact h.luF hp
  clF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hCl (by unfold hCl; omega)) (hl.lCl (by omega))) (hl.fdCl (by omega)))]
    exact h.clF hp
  dpF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))) (hl.fdDp (by omega)).1)]
    exact h.dpF hp
  dpO := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))) (hl.fdDp (by omega)).2)]
    exact h.dpO hp
  ceS := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hCe (by unfold hCe; omega)) (hl.lCe (by omega))) (hl.iCe2 (by omega)))]
    exact h.ceS hp
  tdTop := fun ht => by
    obtain ⟨h1, h2⟩ := h.tdTop ht
    refine ⟨?_, ?_⟩
    · rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨ht, rfl⟩)⟩))))]; exact h1
    · rw [hg "tlive" _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨ht, rfl⟩⟩)))))]; exact h2
  tdZero := fun hp j hj => by
    have hi := if e : c.pc = 445 then Nat.le_of_eq (hl.iTd3 e) else hl.iTd1 (by omega)
    rw [hg "slot" _ (rd_slot (stake_tear (by unfold tearing; omega)) (by omega))]; exact h.tdZero hp j hj
  tdF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_tear (by unfold tearing; omega)) (hl.iTd2 (by omega)))]; exact h.tdF hp
  tdCur := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_tear (by unfold tearing; omega)) (hl.iTd2 (by omega)))]; exact h.tdCur hp
  inRv := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inRv hp
  inRZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inRZ hp
  dpRv := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))) (hl.fdDp (by omega)).2)]
    exact h.dpRv hp
  dpRZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))) (hl.fdDp (by omega)).2)]
    exact h.dpRZ hp
  r1S := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))) (hl.iR1b (by omega)))]
    exact h.r1S hp
  r1Rv := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))) (hl.iR1b (by omega)))]
    exact h.r1Rv hp
  r1SZ := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))) (hl.iR1b (by omega)))]
    exact h.r1SZ hp
  r1RZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))) (hl.iR1b (by omega)))]
    exact h.r1RZ hp
  r2S := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))) (hl.iR2b (by omega)))]
    exact h.r2S hp
  r2Rv := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))) (hl.iR2b (by omega)))]
    exact h.r2Rv hp
  r2SZ := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))) (hl.iR2b (by omega)))]
    exact h.r2SZ hp
  r2RZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))) (hl.iR2b (by omega)))]
    exact h.r2RZ hp
  cmSZ := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hCm (by unfold hCm; omega)) (hl.lCm (by omega))) (cm_fd hl hp))]
    exact h.cmSZ hp
  cmRZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hCm (by unfold hCm; omega)) (hl.lCm (by omega))) (cm_fd hl hp))]
    exact h.cmRZ hp

/-! ## A step, assembled -/

theorem ids_upd' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem Inv.id_ne {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- A step of CPU `k` to the record `c'` and the store `g'` keeps the
invariant when `k`'s own clauses hold after it, no other CPU's reads
moved, `k` took no stake another CPU has, the counts balance and the
table facts hold of `g'`. -/
theorem Inv.step_gen {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK g' c')
    (hframe : ∀ c, c ≠ k → ∀ w i, readsAt (s.cpu c) w i → g' w i = s.g w i)
    (hexcl : ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False)
    (hfc : ∀ x, 1 ≤ x → g' "fcnt" x + (heldF (s.cpu k)).count x + countBelow s.g "slot" x SB =
                        s.g "fcnt" x + (heldF c').count x + countBelow g' "slot" x SB)
    (htc : ∀ t, 1 ≤ t → g' "refs" t + (heldT (s.cpu k)).count t + (if s.g "box" 0 = t then 1 else 0) =
                        s.g "refs" t + (heldT c').count t + (if g' "box" 0 = t then 1 else 0))
    (hbox : g' "box" 0 ≤ NT) (htl : ∀ t, g' "tlive" t ≤ 1)
    (hdead : ∀ t, 1 ≤ t → t ≤ NT → g' "tlive" t = 0 →
      g' "refs" t = 0 ∧ ∀ j, j < 1024 → g' "slot" (t * 1024 + j) = 0)
    (hrc : ∀ a, g' "resv" a + (heldR (s.cpu k)).count a = s.g "resv" a + (heldR c').count a)
    (hr1 : ∀ a, g' "resv" a ≤ 1)
    (hre : ∀ a, g' "resv" a ≠ 0 → g' "slot" a = 0) :
    Inv { s with g := g', cpu := upd s.cpu k c' } where
  ids := ids_upd' h k c' hid
  loc := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hloc
    · simpa [upd_ne _ _ _ _ hck] using h.loc c
  glob := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hglob
    · simp only [upd_ne _ _ _ _ hck]; exact (h.glob c).frame (h.loc c) (hframe c hck)
  excl := fun c c₂ t hcc h1 h2 => by
    by_cases hc : c = k
    · subst hc; simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hcc)] at h1 h2
      exact hexcl c₂ t (Ne.symm hcc) h1 h2
    · by_cases hc2 : c₂ = k
      · subst hc2; simp only [upd_same, upd_ne _ _ _ _ hcc] at h1 h2
        exact hexcl c t hcc h2 h1
      · simp only [upd_ne _ _ _ _ hc, upd_ne _ _ _ _ hc2] at h1 h2
        exact h.excl c c₂ t hcc h1 h2
  fcount := fun x hx => by
    have e1 := h.fcount x hx
    have e2 := hfc x hx
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldF c).count x)
    simp only at e3 ⊢
    omega
  tcount := fun t ht => by
    have e1 := h.tcount t ht
    have e2 := htc t ht
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldT c).count t)
    simp only at e3 ⊢
    omega
  boxB := hbox
  tlive1 := htl
  dead := hdead
  rcount := fun a => by
    have e1 := h.rcount a
    have e2 := hrc a
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldR c).count a)
    simp only at e3 ⊢
    omega
  rone := hr1
  rempty := hre

/-- The same for a step that writes neither a mark nor a slot and
moves no reservation. -/
theorem Inv.step_nr {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK g' c')
    (hframe : ∀ c, c ≠ k → ∀ w i, readsAt (s.cpu c) w i → g' w i = s.g w i)
    (hexcl : ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False)
    (hfc : ∀ x, 1 ≤ x → g' "fcnt" x + (heldF (s.cpu k)).count x + countBelow s.g "slot" x SB =
                        s.g "fcnt" x + (heldF c').count x + countBelow g' "slot" x SB)
    (htc : ∀ t, 1 ≤ t → g' "refs" t + (heldT (s.cpu k)).count t + (if s.g "box" 0 = t then 1 else 0) =
                        s.g "refs" t + (heldT c').count t + (if g' "box" 0 = t then 1 else 0))
    (hbox : g' "box" 0 ≤ NT) (htl : ∀ t, g' "tlive" t ≤ 1)
    (hdead : ∀ t, 1 ≤ t → t ≤ NT → g' "tlive" t = 0 →
      g' "refs" t = 0 ∧ ∀ j, j < 1024 → g' "slot" (t * 1024 + j) = 0)
    (e1 : ∀ a, g' "resv" a = s.g "resv" a) (e2 : ∀ a, g' "slot" a = s.g "slot" a)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := g', cpu := upd s.cpu k c' } :=
  h.step_gen k c' g' hid hloc hglob hframe hexcl hfc htc hbox htl hdead
    (fun a => by rw [e1 a, hR a]) (fun a => by rw [e1 a]; exact h.rone a)
    (fun a ha => by rw [e1 a] at ha; rw [e2 a]; exact h.rempty a ha)

/-- A step that writes no shared word. -/
theorem Inv.step_local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK s.g c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } :=
  h.step_gen k c' s.g hid hloc hglob (fun _ _ _ _ _ => rfl)
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2)
    (fun x hx => by rw [hF x hx]) (fun t ht => by rw [hT t ht])
    h.boxB h.tlive1 h.dead (fun a => by rw [hR a]) h.rone h.rempty

/-! ## Shares and stakes -/

/-- A lock holder's lock is its own table's, which is one. -/
theorem share_hold {c : Cpu} (hl : LocOK c) (hh : holdsL c) :
    c.l "l" = c.l "tab" ∧ c.l "tab" ≠ 0 ∧ c.pc ≠ 78 := by
  unfold holdsL hCp hIn hLu hCl hDp hGc hSc hCe hR1 hR2 hCm hUr at hh
  rcases hh with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨(hl.lSrc (by omega)).trans (hl.srcTab (by omega)), hl.tabCp (by omega), by omega⟩
  · exact ⟨(hl.lIn (by omega)).trans (hl.fdtIn (by omega)), hl.tabIn (by omega), by omega⟩
  · exact ⟨(hl.lLu (by omega)).trans (hl.fdtLu (by omega)), hl.tabLu (by omega), by omega⟩
  · exact ⟨(hl.lCl (by omega)).trans (hl.fdtCl (by omega)), hl.tabCl (by omega), by omega⟩
  · exact ⟨(hl.lDp (by omega)).trans (hl.fdtDp (by omega)), hl.tabDp (by omega), by omega⟩
  · exact ⟨(hl.lGc (by omega)).trans (hl.fdtGc (by omega)), hl.tabGc (by omega), by omega⟩
  · exact ⟨(hl.lSc (by omega)).trans (hl.fdtSc (by omega)), hl.tabSc (by omega), by omega⟩
  · exact ⟨(hl.lCe (by omega)).trans (hl.fdtCe (by omega)), hl.tabCe (by omega), by omega⟩
  · exact ⟨(hl.lR1 (by omega)).trans (hl.fdtRs (by omega)), hl.tabRs (by omega), by omega⟩
  · exact ⟨(hl.lR2 (by omega)).trans (hl.fdtRs (by omega)), hl.tabRs (by omega), by omega⟩
  · exact ⟨(hl.lCm (by omega)).trans (hl.fdtRs (by omega)), hl.tabRs (by omega), by omega⟩
  · exact ⟨(hl.lUr (by omega)).trans (hl.fdtRs (by omega)), hl.tabRs (by omega), by omega⟩

theorem count_pos_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : 1 ≤ L.count a :=
  List.count_pos_iff.2 h

/-- A CPU holds a share of its own table, except at the one pc where
the share is being moved to the round's drop. -/
theorem count_tab {c : Cpu} (h78 : c.pc ≠ 78) : 1 ≤ (heldT c).count (c.l "tab") :=
  count_pos_of_mem (by simp [heldT, h78])

/-- The copy's new table is a share of its copier. -/
theorem count_copy {c : Cpu} (hc : copyLive c) : 1 ≤ (heldT c).count (c.l "nt") := by
  have h4 : c.pc = 25 ∨ (27 ≤ c.pc ∧ c.pc ≤ 53) ∨ ((c.pc = 54 ∨ c.pc = 55) ∧ c.l "bx" ≠ 0) := by
    unfold copyLive at hc; omega
  apply count_pos_of_mem
  simp [heldT, h4]

theorem Inv.refs_ge {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) (k : Fin n) :
    (heldT (s.cpu k)).count t ≤ s.g "refs" t := by
  have e := h.tcount t ht
  have := cpuSum_ge s.cpu (fun c => (heldT c).count t) k
  omega

theorem Inv.refs_ge2 {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) {j k : Fin n} (hjk : j ≠ k) :
    (heldT (s.cpu j)).count t + (heldT (s.cpu k)).count t ≤ s.g "refs" t := by
  have e := h.tcount t ht
  have := cpuSum_ge2 s.cpu (fun c => (heldT c).count t) hjk
  omega

theorem Inv.files_ge {s : Sys n} (h : Inv s) {x : Nat} (hx : 1 ≤ x) (k : Fin n) :
    (heldF (s.cpu k)).count x ≤ s.g "fcnt" x := by
  have e := h.fcount x hx
  have := cpuSum_ge s.cpu (fun c => (heldF c).count x) k
  omega

/-- A lock holder has a share of the table it locks. -/
theorem Inv.hold_share {s : Sys n} (h : Inv s) (c : Fin n) (hh : holdsL (s.cpu c)) :
    1 ≤ (s.cpu c).l "l" ∧ 1 ≤ (heldT (s.cpu c)).count ((s.cpu c).l "l") := by
  obtain ⟨e, hnz, h78⟩ := share_hold (h.loc c) hh
  rw [e]; exact ⟨by omega, count_tab h78⟩

/-- A table that one CPU shares is in no other CPU's copy, allocation
or teardown. -/
theorem Inv.shared_excl {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {t : Nat} (ht : 1 ≤ t)
    (hk : 1 ≤ (heldT (s.cpu k)).count t) :
    ¬ (copyLive (s.cpu c) ∧ (s.cpu c).l "nt" = t) ∧ ¬ (allocWin (s.cpu c) ∧ (s.cpu c).l "nt" = t) ∧
      ¬ (tearing (s.cpu c) ∧ (s.cpu c).l "fdt" = t) := by
  refine ⟨fun ⟨hc, e⟩ => ?_, fun ⟨hc, e⟩ => ?_, fun ⟨hc, e⟩ => ?_⟩
  · have h1 := (h.glob c).cpRefs hc; rw [e] at h1
    have h2 := count_copy hc; rw [e] at h2
    have h3 := h.refs_ge2 ht hck; omega
  · have h1 := ((h.glob c).alT hc).2.1; rw [e] at h1
    have := h.refs_ge ht k; omega
  · have h1 := ((h.glob c).tdTop hc).1; rw [e] at h1
    have := h.refs_ge ht k; omega

/-- A table that one CPU shares has no stake of another CPU's but its lock. -/
theorem Inv.shared_stake {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {t : Nat} (ht : 1 ≤ t)
    (hk : 1 ≤ (heldT (s.cpu k)).count t) (hs : stake (s.cpu c) t) :
    holdsL (s.cpu c) ∧ (s.cpu c).l "l" = t := by
  obtain ⟨h1, h2, h3⟩ := h.shared_excl hck ht hk
  rcases hs with hs | hs | hs | hs
  · exact hs
  · exact absurd hs h1
  · exact absurd hs h2
  · exact absurd hs h3

/-- A table with a share is allocated. -/
theorem Inv.live_of_share {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) (htn : t ≤ NT) (k : Fin n)
    (hk : 1 ≤ (heldT (s.cpu k)).count t) : s.g "tlive" t = 1 := by
  have := h.refs_ge ht k
  have h1 := h.tlive1 t
  by_cases e : s.g "tlive" t = 0
  · have := (h.dead t ht htn e).1; omega
  · omega

/-! ## Steps by the word they write -/

/-- A store no other CPU's clauses read leaves their clauses. -/
theorem frame_set {s : Sys n} {k : Fin n} {w : String} {i v : Nat} (hfr : ∀ c, c ≠ k → ¬ readsAt (s.cpu c) w i) :
    ∀ c, c ≠ k → ∀ w' i', readsAt (s.cpu c) w' i' → (s.g.set w i v) w' i' = s.g w' i' := by
  intro c hck w' i' hr
  simp only [Store.set_def]
  split
  · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact absurd hr (hfr c hck)
  · rfl

/-- A store to a word the counts and the table facts do not read
(the `current`, `state`, `owner` and flag words). -/
theorem Inv.step_irr {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (i v : Nat)
    (hw : w ≠ "fcnt" ∧ w ≠ "slot" ∧ w ≠ "refs" ∧ w ≠ "box" ∧ w ≠ "tlive" ∧ w ≠ "resv")
    (hfr : ∀ c, c ≠ k → ¬ readsAt (s.cpu c) w i)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set w i v) c')
    (hexcl : ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set w i v, cpu := upd s.cpu k c' } := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hw
  have hset : ∀ w' i', w' ≠ w → (s.g.set w i v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set hfr) hexcl (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (Ne.symm w6)) (fun a => hset _ _ (Ne.symm w2)) hR
  · rw [hset _ _ (Ne.symm w1), countBelow_set_other _ _ _ w2, hF x hx]
  · rw [hset _ _ (Ne.symm w3), hset _ _ (Ne.symm w4), hT t ht]
  · rw [hset _ _ (Ne.symm w4)]; exact h.boxB
  · intro t; rw [hset _ _ (Ne.symm w5)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (Ne.symm w5)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (Ne.symm w3)]; exact e1, fun j hj => by rw [hset _ _ (Ne.symm w2)]; exact e2 j hj⟩

/-- A store to a file's count: the counts move as the CPU's references do. -/
theorem Inv.step_fcnt {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y v : Nat)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (if x = y then v else s.g "fcnt" x) + (heldF (s.cpu k)).count x =
                        s.g "fcnt" x + (heldF c').count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "fcnt" y v, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "fcnt" → (s.g.set "fcnt" y v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
  · have e := hF x hx
    rw [countBelow_set_other s.g "slot" "fcnt" (by decide)]
    simp only [Store.set_def, true_and]
    omega
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

theorem rd_owner {c : Cpu} {i : Nat} (hr : readsAt c "owner" i) : holdsL c ∧ i = c.l "l" := by
  simp [readsAt] at hr; exact hr

theorem rd_refs {c : Cpu} {i : Nat} (hr : readsAt c "refs" i) :
    (copyLive c ∧ i = c.l "nt") ∨ (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt") := by
  simp [readsAt] at hr; exact hr

theorem rd_tlive {c : Cpu} {i : Nat} (hr : readsAt c "tlive" i) :
    (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt") := by
  simp [readsAt] at hr; exact hr

/-- A table a CPU has a stake in is one, and allocated. -/
theorem Inv.stake_live {s : Sys n} (h : Inv s) (k : Fin n) {t : Nat} (hs : stake (s.cpu k) t) :
    1 ≤ t ∧ t ≤ NT ∧ s.g "tlive" t = 1 := by
  have hl := h.loc k
  rcases hs with ⟨hh, e⟩ | ⟨hc, e⟩ | ⟨ha, e⟩ | ⟨ht, e⟩
  · obtain ⟨e1, hnz, h78⟩ := share_hold hl hh
    have h1 : 1 ≤ t := by rw [← e, e1]; omega
    have h2 : t ≤ NT := by rw [← e, e1]; exact hl.bTab
    refine ⟨h1, h2, h.live_of_share h1 h2 k ?_⟩
    rw [← e, e1]; exact count_tab h78
  · have h1 : 1 ≤ t := by rw [← e]; have := hc.2; omega
    have h2 : t ≤ NT := by rw [← e]; exact hl.bNt
    refine ⟨h1, h2, h.live_of_share h1 h2 k ?_⟩
    rw [← e]; exact count_copy hc
  · have hnz := hl.ntNZ (by unfold allocWin at ha; omega)
    refine ⟨by rw [← e]; omega, by rw [← e]; exact hl.bNt, ?_⟩
    rw [← e]; exact ((h.glob k).alT ha).1
  · have hp : 421 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 445 := by unfold tearing at ht; omega
    have e1 := hl.fdtPt hp
    have hnz := hl.ptNZ (by omega)
    refine ⟨by rw [← e, e1]; omega, by rw [← e]; exact hl.bFdt, ?_⟩
    rw [← e]; exact ((h.glob k).tdTop ht).2
/-- A store to a slot of a table the CPU has the stake in, below the
bound: the count moves by the old and the new file, against the CPU's
references. -/
theorem Inv.step_slot {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t j v : Nat)
    (hj : j < 1024) (hst : stake (s.cpu k) t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "slot" (t * 1024 + j) v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x + (if v = x then 1 else 0) =
                        (heldF (s.cpu k)).count x + (if s.g "slot" (t * 1024 + j) = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a)
    (hv : v ≠ 0 → s.g "resv" (t * 1024 + j) = 0) :
    Inv { s with g := s.g.set "slot" (t * 1024 + j) v, cpu := upd s.cpu k c' } := by
  obtain ⟨-, htn, hlive⟩ := h.stake_live k hst
  have hset : ∀ w' i', w' ≠ "slot" → (s.g.set "slot" (t * 1024 + j) v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => by rw [hset _ _ (by decide), hR a]) (fun a => by rw [hset _ _ (by decide)]; exact h.rone a)
    (fun a ha => ?_)
  · rcases hr with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, t', ht', h1, h2⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩
    · simp at he
    · simp at he
    · have e : t' = t := by omega
      subst e
      exact h.excl k c t' (Ne.symm hck) hst ht'
    · simp at he
    · simp at he
    · simp at he
  · have e := hF x hx
    have e2 := countBelow_set s.g "slot" x (t * 1024 + j) v SB (by simp only [SB, FDMAX, NT] at htn ⊢; omega)
    rw [hset _ _ (by decide)]
    omega
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t' h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t' h1 h2 h3
    refine ⟨by rw [hset _ _ (by decide)]; exact e1, fun j' hj' => ?_⟩
    have hne : t' ≠ t := fun e => by rw [e, hlive] at h3; omega
    simp only [Store.set_def, true_and]
    split
    · omega
    · exact e2 j' hj'
  · rw [hset _ _ (by decide)] at ha
    simp only [Store.set_def, true_and]
    split
    · rename_i e; rw [e] at ha
      exact Classical.byContradiction fun hv' => ha (hv hv')
    · exact h.rempty a ha

/-- Where a CPU holds a slot reserved, the table is its own, and one. -/
theorem rs_tab {c : Cpu} (hl : LocOK c)
    (hp : (278 ≤ c.pc ∧ c.pc ≤ 382) ∨ (589 ≤ c.pc ∧ c.pc ≤ 719) ∨ (721 ≤ c.pc ∧ c.pc ≤ 803) ∨
      ((c.pc = 705 ∨ c.pc = 719 ∨ c.pc = 720) ∧ c.l "pr" < 18446744073709547521)) :
    c.l "fdt" = c.l "tab" ∧ c.l "tab" ≠ 0 := by
  rcases hp with h | h | h | ⟨h, hpr⟩
  · exact ⟨hl.fdtRs (by omega), hl.tabRs (by omega)⟩
  · exact ⟨hl.fdtRs (by omega), hl.tabRs (by omega)⟩
  · exact ⟨hl.fdtRs (by omega), hl.tabRs (by omega)⟩
  · have := hl.jB h; omega

/-- A reservation is of a slot of the CPU's own table. -/
theorem heldR_tab {c : Cpu} (hl : LocOK c) {a : Nat} (hm : a ∈ heldR c) :
    ∃ j, j < 1024 ∧ a = c.l "tab" * 1024 + j ∧ c.l "tab" ≠ 0 ∧ c.pc ≠ 78 := by
  unfold heldR at hm
  simp only [List.mem_append, or_assoc] at hm
  rcases hm with hm | hm | hm | hm | hm | hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hl.iR1b (by omega), by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hc.2, by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hc.2, by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hl.iR2b (by omega), by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hc.2, by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hc.2, by rw [hm, e1], e2, by omega⟩
    · simp at hm

/-- Who holds a slot of a table reserved holds a share of the table. -/
theorem Inv.resv_share {s : Sys n} (h : Inv s) (c : Fin n) {t j : Nat} (hj : j < 1024)
    (hc : 1 ≤ (heldR (s.cpu c)).count (t * 1024 + j)) :
    1 ≤ t ∧ 1 ≤ (heldT (s.cpu c)).count t := by
  obtain ⟨j', hj', e, hnz, h78⟩ := heldR_tab (h.loc c) (List.count_pos_iff.1 hc)
  have et : t = (s.cpu c).l "tab" := by omega
  rw [et]
  exact ⟨by omega, count_tab h78⟩

/-- The test's first slot is held from its reserve to the store that
takes its mark away. -/
theorem held_ra {c : Cpu}
    (hp : (307 ≤ c.pc ∧ c.pc ≤ 362) ∨ (367 ≤ c.pc ∧ c.pc ≤ 376) ∨ (643 ≤ c.pc ∧ c.pc ≤ 690) ∨
      (721 ≤ c.pc ∧ c.pc ≤ 738) ∨ (766 ≤ c.pc ∧ c.pc ≤ 783))
    (hra : c.l "ra" < 1024) (e : c.l "fd" = c.l "ra") :
    1 ≤ (heldR c).count (c.l "fdt" * 1024 + c.l "fd") := by
  have h3 : ((307 ≤ c.pc ∧ c.pc ≤ 362) ∨ (367 ≤ c.pc ∧ c.pc ≤ 376) ∨ (379 ≤ c.pc ∧ c.pc ≤ 380) ∨
       (643 ≤ c.pc ∧ c.pc ≤ 690) ∨ ((c.pc = 705 ∨ c.pc = 719 ∨
         c.pc = 720) ∧ c.l "pr" < 18446744073709547521) ∨
       (721 ≤ c.pc ∧ c.pc ≤ 738) ∨ (766 ≤ c.pc ∧ c.pc ≤ 783)) ∧
      c.l "ra" < 1024 := ⟨by omega, hra⟩
  apply count_pos_of_mem
  simp [heldR, h3, e]

/-- The fourteenth operation's second slot likewise. -/
theorem held_rb {c : Cpu} (hp : (721 ≤ c.pc ∧ c.pc ≤ 750) ∨ (766 ≤ c.pc ∧ c.pc ≤ 799))
    (hrb : c.l "rb" < 1024) (e : c.l "fd" = c.l "rb") :
    1 ≤ (heldR c).count (c.l "fdt" * 1024 + c.l "fd") := by
  have h3 : ((338 ≤ c.pc ∧ c.pc ≤ 378) ∨ (672 ≤ c.pc ∧ c.pc ≤ 679) ∨
       ((c.pc = 705 ∨ c.pc = 719 ∨ c.pc = 720) ∧ c.l "pr" < 18446744073709547521) ∨
       (721 ≤ c.pc ∧ c.pc ≤ 750) ∨ (766 ≤ c.pc ∧ c.pc ≤ 799)) ∧
      c.l "rb" < 1024 := ⟨by omega, hrb⟩
  apply count_pos_of_mem
  simp [heldR, h3, e]

/-- A slot a CPU holds reserved is marked. -/
theorem Inv.resv_own {s : Sys n} (h : Inv s) (k : Fin n) {a : Nat} (hc : 1 ≤ (heldR (s.cpu k)).count a) :
    s.g "resv" a = 1 := by
  have e := h.rcount a
  have := cpuSum_ge s.cpu (fun c => (heldR c).count a) k
  have := h.rone a
  omega

/-- A table no other CPU shares has no slot reserved but this CPU's. -/
theorem Inv.resv_none {s : Sys n} (h : Inv s) (k : Fin n) {t j : Nat} (hj : j < 1024)
    (hk : (heldR (s.cpu k)).count (t * 1024 + j) = 0)
    (ho : ∀ c, c ≠ k → (heldT (s.cpu c)).count t = 0) : s.g "resv" (t * 1024 + j) = 0 := by
  rw [h.rcount]
  refine cpuSum_eq_zero fun c => ?_
  show (heldR (s.cpu c)).count (t * 1024 + j) = 0
  by_cases hck : c = k
  · rw [hck]; exact hk
  · have h0 := ho c hck
    apply Classical.byContradiction
    intro hne
    have := (h.resv_share c (t := t) hj (by omega)).2
    omega

/-- The copy's new table has no slot reserved: nobody else shares it. -/
theorem Inv.copy_resv {s : Sys n} (h : Inv s) (k : Fin n) (hc : copyLive (s.cpu k)) {j : Nat} (hj : j < 1024)
    (hk : heldR (s.cpu k) = []) : s.g "resv" ((s.cpu k).l "nt" * 1024 + j) = 0 := by
  have h1 : 1 ≤ (s.cpu k).l "nt" := by have := hc.2; omega
  refine h.resv_none k hj (by rw [hk]; rfl) (fun c hck => ?_)
  have r1 := (h.glob k).cpRefs hc
  have c1 := count_copy hc
  have := h.refs_ge2 h1 hck
  omega

/-- A store to a mark of a table the CPU has the stake in: `o` is the
mark before, `v` after; the CPU's reservations move with it, and a
mark set is of an empty slot. -/
theorem Inv.step_resv {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t j v o : Nat)
    (hj : j < 1024) (hst : stake (s.cpu k) t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "resv" (t * 1024 + j) v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hold : s.g "resv" (t * 1024 + j) = o) (hv1 : v ≤ 1)
    (hvz : v ≠ 0 → s.g "slot" (t * 1024 + j) = 0)
    (hR : ∀ a, (heldR c').count a + (if a = t * 1024 + j then o else 0) =
               (heldR (s.cpu k)).count a + (if a = t * 1024 + j then v else 0)) :
    Inv { s with g := s.g.set "resv" (t * 1024 + j) v, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "resv" → (s.g.set "resv" (t * 1024 + j) v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => ?_) (fun a => ?_) (fun a ha => ?_)
  · rcases hr with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, t', ht', h1, h2⟩
    · simp at he
    · simp at he
    · simp at he
    · simp at he
    · simp at he
    · have e : t' = t := by omega
      subst e
      exact h.excl k c t' (Ne.symm hck) hst ht'
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t' h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t' h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
  · have e := hR a
    simp only [Store.set_def, true_and]
    split
    · rename_i ea; subst ea; simp only [ite_true] at e; omega
    · rename_i ea; simp only [ea, ite_false] at e; omega
  · simp only [Store.set_def, true_and]
    split
    · exact hv1
    · exact h.rone a
  · rw [hset _ _ (by decide)]
    simp only [Store.set_def, true_and] at ha
    split at ha
    · rename_i ea; rw [ea]; exact hvz ha
    · exact h.rempty a ha

/-- No other CPU's clauses read a word: a store to it, or to an
irrelevant one, leaves theirs. -/
theorem Inv.excl_mono {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t) :
    ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False :=
  fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2

/-- A box exchange that succeeds: the share moves from the CPU to the box. -/
theorem Inv.step_box {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (X : Nat) (hX : X ≤ NT)
    (hb : s.g "box" 0 = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "box" 0 X) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t + (if X = t then 1 else 0) = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "box" 0 X, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "box" → (s.g.set "box" 0 X) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e := hT t ht
    rw [hset _ _ (by decide)]
    simp only [Store.set_def, and_self, ite_true, hb]
    have : (0 = t) = False := by simp; omega
    simp only [this, ite_false]; omega
  · simp only [Store.set_def, and_self, ite_true]; exact hX
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- The take: the box's share becomes the CPU's table. -/
theorem Inv.step_take {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "box" 0 0) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t + (if s.g "box" 0 = t then 1 else 0))
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "box" 0 0, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "box" → (s.g.set "box" 0 0) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e := hT t ht
    rw [hset _ _ (by decide)]
    simp only [Store.set_def, and_self, ite_true]
    have : (0 = t) = False := by simp; omega
    simp only [this, ite_false]; omega
  · simp only [Store.set_def, and_self, ite_true]; omega
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- fdtable_get: one more share of a table the CPU shares. -/
theorem Inv.step_get {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (h1 : 1 ≤ t0) (hb : t0 ≤ NT) (hsh : 1 ≤ (heldT (s.cpu k)).count t0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "refs" t0 (s.g "refs" t0 + 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t + (if t = t0 then 1 else 0))
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "refs" t0 (s.g "refs" t0 + 1), cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 (s.g "refs" t0 + 1)) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
  · obtain ⟨n1, n2, n3⟩ := h.shared_excl hck h1 hsh
    rcases rd_refs hr with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩
    · exact n1 ⟨a, e.symm⟩
    · exact n2 ⟨a, e.symm⟩
    · exact n3 ⟨a, e.symm⟩
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e := hT t ht
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false]
    split
    · rename_i ht0; subst ht0; simp only [ite_true] at e; omega
    · rename_i ht0; simp only [ht0, ite_false] at e; omega
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h2 h3 h4
    rw [hset _ _ (by decide)] at h4
    have hne : t ≠ t0 := fun e => by rw [e, h.live_of_share h1 hb k hsh] at h4; omega
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    refine ⟨?_, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

/-- fdtable_put's exchange that succeeds: one share fewer; the last
makes the CPU the table's closer. -/
theorem Inv.step_tput {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 ov : Nat)
    (e : s.g "refs" t0 = ov) (h1 : 1 ≤ t0) (hb : t0 ≤ NT) (hsh : 1 ≤ (heldT (s.cpu k)).count t0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "refs" t0 (ov - 1)) c')
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t ∨ (ov = 1 ∧ t = t0))
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t + (if t = t0 then 1 else 0) = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "refs" t0 (ov - 1), cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 (ov - 1)) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hge := h.refs_ge h1 k
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
  · obtain ⟨n1, n2, n3⟩ := h.shared_excl hck h1 hsh
    rcases rd_refs hr with ⟨a, e'⟩ | ⟨a, e'⟩ | ⟨a, e'⟩
    · exact n1 ⟨a, e'.symm⟩
    · exact n2 ⟨a, e'.symm⟩
    · exact n3 ⟨a, e'.symm⟩
  · rcases hnew t h2 with h4 | ⟨h4, rfl⟩
    · exact h.excl k c t (Ne.symm hck) h4 h3
    · obtain ⟨hh, e2⟩ := h.shared_stake hck h1 hsh h3
      obtain ⟨-, hc⟩ := h.hold_share c hh
      rw [e2] at hc
      have := h.refs_ge2 h1 hck; omega
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e2 := hT t ht
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false]
    split
    · rename_i ht0; subst ht0; simp only [ite_true] at e2; omega
    · rename_i ht0; simp only [ht0, ite_false] at e2; omega
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h2 h3 h4
    rw [hset _ _ (by decide)] at h4
    have hne : t ≠ t0 := fun e' => by rw [e', h.live_of_share h1 hb k hsh] at h4; omega
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    refine ⟨?_, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

/-- The allocator's claim of a table not allocated. -/
theorem Inv.step_tlive {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (e : s.g "tlive" t0 = 0) (h1 : 1 ≤ t0) (hb : t0 ≤ NT)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "tlive" t0 1) c')
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t ∨ t = t0)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "tlive" t0 1, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "tlive" → (s.g.set "tlive" t0 1) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  obtain ⟨d1, d2⟩ := h.dead t0 h1 hb e
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
  · rcases rd_tlive hr with ⟨a, e'⟩ | ⟨a, e'⟩
    · have := ((h.glob c).alT a).1; rw [← e', e] at this; omega
    · have := ((h.glob c).tdTop a).2; rw [← e', e] at this; omega
  · rcases hnew t h2 with h4 | rfl
    · exact h.excl k c t (Ne.symm hck) h4 h3
    · rcases h3 with ⟨hh, e2⟩ | ⟨a, e2⟩ | ⟨a, e2⟩ | ⟨a, e2⟩
      · obtain ⟨-, hc⟩ := h.hold_share c hh
        rw [e2] at hc
        have := h.refs_ge h1 c; omega
      · have := (h.glob c).cpRefs a; rw [e2, d1] at this; omega
      · have := ((h.glob c).alT a).1; rw [e2, e] at this; omega
      · have := ((h.glob c).tdTop a).2; rw [e2, e] at this; omega
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; simp only [Store.set_def, true_and]; split <;> (try exact h.tlive1 t); omega
  · intro t h2 h3 h4
    have hne : t ≠ t0 := fun e' => by subst e'; simp [Store.set_def] at h4
    simp only [Store.set_def, true_and, hne, ite_false] at h4
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- The allocator's count store: the claimed table gets its share. -/
theorem Inv.step_refs1 {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (ha : allocWin (s.cpu k)) (et : (s.cpu k).l "nt" = t0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "refs" t0 1) c')
    (hnew : ∀ t, stake c' t → t = t0)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t + (if t = t0 then 1 else 0))
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "refs" t0 1, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 1) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hst : stake (s.cpu k) t0 := et ▸ stake_alloc ha
  obtain ⟨a1, a2, -⟩ := (h.glob k).alT ha
  rw [et] at a1 a2
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
  · rcases rd_refs hr with ⟨a, e'⟩ | ⟨a, e'⟩ | ⟨a, e'⟩
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_copy a)
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_alloc a)
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_tear a)
  · rw [hnew t h2] at h3; exact h.excl k c t0 (Ne.symm hck) hst h3
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e2 := hT t ht
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false]
    split
    · rename_i ht0; subst ht0; simp only [ite_true] at e2; omega
    · rename_i ht0; simp only [ht0, ite_false] at e2; omega
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h2 h3 h4
    rw [hset _ _ (by decide)] at h4
    have hne : t ≠ t0 := fun e' => by rw [e', a1] at h4; omega
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    refine ⟨?_, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

/-- The free of a table its closer has emptied. -/
theorem Inv.step_free {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (ht : tearing (s.cpu k)) (et : (s.cpu k).l "fdt" = t0)
    (hz : ∀ j, j < 1024 → s.g "slot" (t0 * 1024 + j) = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "tlive" t0 0) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "tlive" t0 0, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "tlive" → (s.g.set "tlive" t0 0) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hst : stake (s.cpu k) t0 := et ▸ stake_tear ht
  have r0 := ((h.glob k).tdTop ht).1
  rw [et] at r0
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
  · rcases rd_tlive hr with ⟨a, e'⟩ | ⟨a, e'⟩
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_alloc a)
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_tear a)
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; simp only [Store.set_def, true_and]; split <;> (try exact h.tlive1 t); omega
  · intro t h2 h3 h4
    by_cases hne : t = t0
    · subst hne
      exact ⟨by rw [hset _ _ (by decide)]; exact r0, fun j hj => by rw [hset _ _ (by decide)]; exact hz j hj⟩
    · simp only [Store.set_def, true_and, hne, ite_false] at h4
      obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
      exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- A file made: the allocator's claim of a file with no references. -/
theorem Inv.fresh_file {s : Sys n} (h : Inv s) {x : Nat} (hx : 1 ≤ x) (e : s.g "fcnt" x = 0) (k : Fin n) :
    (heldF (s.cpu k)).count x = 0 := by
  have := h.files_ge hx k; omega

/-- The acquire's exchange that succeeds: the new stake is the lock of
a table the CPU shares, which no other CPU has a stake in but by its
lock, which is free. -/
theorem Inv.acq_excl {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (e : s.g "owner" ((s.cpu k).l "l") = 0)
    (hsh : 1 ≤ (s.cpu k).l "l" ∧ 1 ≤ (heldT (s.cpu k)).count ((s.cpu k).l "l"))
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t ∨ t = (s.cpu k).l "l") :
    ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False := by
  intro c t hck h1 h2
  rcases hnew t h1 with h3 | e3
  · exact h.excl k c t (Ne.symm hck) h3 h2
  · subst e3
    obtain ⟨hh, e4⟩ := h.shared_stake hck hsh.1 hsh.2 h2
    have := (h.glob c).holds hh; rw [e4, e] at this; omega

/-- file_get: one more reference, which the CPU now holds. -/
theorem Inv.step_fget {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y (s.g "fcnt" y + 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hD : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x + (if y = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "fcnt" y (s.g "fcnt" y + 1), cpu := upd s.cpu k c' } :=
  h.step_fcnt k c' y _ hid hloc hglob hstake (fun x hx => by
    rw [hD x hx]
    by_cases e : x = y
    · subst e; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [e, e', ite_false]; omega) hT hR

/-- file_put's exchange that succeeds: one fewer, a reference the CPU held. -/
theorem Inv.step_fput {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y ov : Nat)
    (e : s.g "fcnt" y = ov)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y (ov - 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hD : ∀ x, 1 ≤ x → (heldF c').count x + (if y = x then 1 else 0) = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "fcnt" y (ov - 1), cpu := upd s.cpu k c' } :=
  h.step_fcnt k c' y _ hid hloc hglob hstake (fun x hx => by
    have d := hD x hx
    by_cases ex : x = y
    · subst ex
      have := h.files_ge hx k
      simp only [ite_true] at d ⊢; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false] at d ⊢; omega) hT hR

/-- The test's file made: a file with no references gets one, the CPU's. -/
theorem Inv.step_falloc {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (e : s.g "fcnt" y = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y 1) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hD : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x + (if y = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "fcnt" y 1, cpu := upd s.cpu k c' } :=
  h.step_fcnt k c' y _ hid hloc hglob hstake (fun x hx => by
    rw [hD x hx]
    by_cases ex : x = y
    · subst ex; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false]; omega) hT hR

end Files.Fd
