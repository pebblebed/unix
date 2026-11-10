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
closers over fd_w1..3.lean's windows, and fd_inv.lean carries it to
the program with the adaptive lock's real bodies and states the
theorems.

A table is FD_MAX slots, each empty or a reference to an open file,
with a close-on-exec flag each, under one adaptive lock, and a count
of the groups sharing it. The model's words: `slot` and `cloex` at
`t * FD_MAX + i` (the table's fields in C), `refs` per table, `fcnt`
per file (vfs.c's `f->refs`), `tlive` per table (the allocator's view:
1 while allocated), and the test's `box`. Tables are 1..NT and files
1..NF in the test; FD_MAX is the C's 128.

The lock is the adaptive lock through its specification
(concurrency/adaptive_spec.lean, as frame.lean): `l` is the table, by a
ghost assignment, since the C names the lock by address. The calls the
module makes but does not emit are vfs.c's `file_get` and `file_put`
(an atomic increment of the count, a compare-and-swap decrement whose
exchange from one is the last; the release and the free that follow
act on nothing the module reads) and fd_alloc.c's `fdtable_new` and
`fdtable_free` (a table no one names, slots and flags zero, lock free,
one share; the free of one whose slots are empty and whose last share
is gone). Those are their contracts, and the files that implement them
are trusted. The new table's count is a plain store, as the C's; the
free is an exchange, a draining instruction: `kfree` takes the slab's
lock before it gives the memory back, so the closer's stores to the
slots are in memory before another CPU can be handed the table
(files/fd_tso.lean needs that, and only that, of the allocator).

The test runs every operation on any number of CPUs: a CPU is a thread
of a group whose table is `tab`; it makes a table, copies one and
offers the copy in the box, offers a share of its own, takes one from
the box when it has none, leaves its table, installs a file it makes,
looks one up and drops it, closes, dups, reads and sets a flag, or runs
exec's close; the round's share and file to drop are put once at its
end. So tables are shared by any number of CPUs at once, copied while
shared, and closed by whichever put is last.

The invariant (`Inv`): each CPU's facts about its locals (`LocOK`) and
about the shared words it has a stake in (`GlobOK`: what the lock
holder read, the copy's new table empty above its scan, the closing
table emptied below its), at most one stake per table (`excl`: its
lock, a copy into it, its allocation, its teardown), and two counts:
a file's count is the slots naming it below the bound plus what the
CPUs hold (`heldF`, a list per CPU of what it names), a table's is
the shares held (`heldT`) and the one in the box.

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
def FDMAX : Nat := 128

def fdMax : Expr := .sym "FD_MAX" FDMAX
def NONE : Expr := .sym "NULL" 0
def errEBADF : Expr := .sym "ERR(EBADF)" (2 ^ 64 - 9)
def errEINVAL : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)
def errEMFILE : Expr := .sym "ERR(EMFILE)" (2 ^ 64 - 24)

/-- Slot `i` of table `t`, and its close-on-exec flag: one word each,
at `t * FD_MAX + i`. -/
def slotOf (t i : Expr) : Ref := Ref.at "slot" (.add (.mul t fdMax) i)
def clxOf (t i : Expr) : Ref := Ref.at "cloex" (.add (.mul t fdMax) i)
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

/-- `fd_install(fdt, f, cloexec, minfd)`: the lowest free slot at or
above `minfd` takes the caller's reference. -/
def install (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "r" errEMFILE,
  .ite (.lt (v "minfd") fdMax)
    (seqs [
      lockOn "fdt" acq,
      .assign "i" (v "minfd"),
      .«while» (.lt (v "i") fdMax) (seqs [
        .load "s" (slotOf (v "fdt") (v "i")),
        .ite (.eq (v "s") NONE)
          (seqs [.store (slotOf (v "fdt") (v "i")) (v "f"),
                 .store (clxOf (v "fdt") (v "i")) (v "cloexec"),
                 unlockOn "fdt" rel,
                 .assign "r" (v "i"),
                 .ret])
          .skip,
        .assign "i" (.add (v "i") (.lit 1))]),
      unlockOn "fdt" rel])
    (.assign "r" errEINVAL)])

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
file; the new reference is taken before the old slot's is dropped. -/
def dup2 (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "r" errEBADF,
  .ite (.and (.lt (v "oldfd") fdMax) (.lt (v "newfd") fdMax))
    (seqs [lockOn "fdt" acq,
           .load "f" (slotOf (v "fdt") (v "oldfd")),
           .ite (.eq (v "f") NONE) (.seq (unlockOn "fdt" rel) .ret) .skip,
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

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

/-- What every CPU in the proof runs, forever. A CPU is a thread of a
group whose table is `tab` (0: none). It makes a table, copies its
table and offers the copy in the box, offers a share of its table in
the box, takes a table from the box when it has none, leaves its
table, or operates on its table: installs a file it makes, looks one
up and drops it, closes, dups, reads and sets a flag, or runs exec's
close. A share or a file the CPU is done with is dropped once, at the
end of the round (`pt`, `pf`). -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (seqs [
    .choose "op" (.lit 12),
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
      -- 11: exec's close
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
      .skip]))

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0
/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0


set_option maxRecDepth 16000 in
/-- The abstract program as a literal. -/
def progAL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 343,   -- 2
      .choose "op" (.lit 12),   -- 3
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
      .jmp 303,   -- 16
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
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 51,   -- 41
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 42
      .br (.ne (.var "f") (.sym "NULL" 0)) 47,   -- 43
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 44
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 45
      .jmp 47,   -- 46
      .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 47
      .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "e"),   -- 48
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
      .jmp 303,   -- 59
      .br (.eq (.var "op") (.lit 2)) 70,   -- 60
      .br (.ne (.var "tab") (.lit 0)) 69,   -- 61
      .assign "fdt" (.var "tab"),   -- 62
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 63
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 64
      .br (.ne (.var "bx") (.lit 0)) 68,   -- 65
      .assign "pt" (.var "tab"),   -- 66
      .jmp 68,   -- 67
      .jmp 69,   -- 68
      .jmp 303,   -- 69
      .br (.eq (.var "op") (.lit 3)) 75,   -- 70
      .br (.eq (.var "tab") (.lit 0)) 74,   -- 71
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 72
      .jmp 74,   -- 73
      .jmp 303,   -- 74
      .br (.eq (.var "op") (.lit 4)) 81,   -- 75
      .br (.ne (.var "tab") (.lit 0)) 80,   -- 76
      .assign "pt" (.var "tab"),   -- 77
      .assign "tab" (.lit 0),   -- 78
      .jmp 80,   -- 79
      .jmp 303,   -- 80
      .br (.eq (.var "op") (.lit 5)) 123,   -- 81
      .br (.ne (.var "tab") (.lit 0)) 122,   -- 82
      .choose "nf" (.lit 3),   -- 83
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 84
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 85
      .br (.eq (.var "ok") (.lit 0)) 121,   -- 86
      .assign "fdt" (.var "tab"),   -- 87
      .assign "f" (.var "nf"),   -- 88
      .choose "cloexec" (.lit 2),   -- 89
      .choose "minfd" (.lit 129),   -- 90
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 91
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 116,   -- 92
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
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 114,   -- 103
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 104
      .br (.eq (.var "s") (.sym "NULL" 0)) 112,   -- 105
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 106
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 107
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 108
      .assign "r" (.var "i"),   -- 109
      .jmp 117,   -- 110
      .jmp 112,   -- 111
      .assign "i" (.add (.var "i") (.lit 1)),   -- 112
      .jmp 103,   -- 113
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 114
      .jmp 117,   -- 115
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 116
      .br (.lt (.var "r") (.sym "FD_MAX" 128)) 119,   -- 117
      .jmp 120,   -- 118
      .assign "pf" (.var "f"),   -- 119
      .jmp 121,   -- 120
      .jmp 122,   -- 121
      .jmp 303,   -- 122
      .br (.eq (.var "op") (.lit 6)) 147,   -- 123
      .br (.ne (.var "tab") (.lit 0)) 146,   -- 124
      .assign "fdt" (.var "tab"),   -- 125
      .choose "fd" (.lit 129),   -- 126
      .assign "f" (.sym "NULL" 0),   -- 127
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 144,   -- 128
      .assign "l" (.var "fdt"),   -- 129
      .assign "me" .cpu,   -- 130
      .load "self" (Ref.at "current" (.var "me")),   -- 131
      .br .tt 138,   -- 132
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 133
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 137,   -- 134
      .jmp 138,   -- 135
      .jmp 137,   -- 136
      .jmp 132,   -- 137
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 138
      .br (.ne (.var "f") (.sym "NULL" 0)) 142,   -- 139
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 140
      .jmp 142,   -- 141
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 142
      .jmp 144,   -- 143
      .assign "pf" (.var "f"),   -- 144
      .jmp 146,   -- 145
      .jmp 303,   -- 146
      .br (.eq (.var "op") (.lit 7)) 178,   -- 147
      .br (.ne (.var "tab") (.lit 0)) 177,   -- 148
      .assign "fdt" (.var "tab"),   -- 149
      .choose "fd" (.lit 129),   -- 150
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 151
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 176,   -- 152
      .assign "l" (.var "fdt"),   -- 153
      .assign "me" .cpu,   -- 154
      .load "self" (Ref.at "current" (.var "me")),   -- 155
      .br .tt 162,   -- 156
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 157
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 161,   -- 158
      .jmp 162,   -- 159
      .jmp 161,   -- 160
      .jmp 156,   -- 161
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 162
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.sym "NULL" 0),   -- 163
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 164
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 165
      .br (.ne (.var "f") (.sym "NULL" 0)) 175,   -- 166
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 167
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 168
      .br (.ne (.var "sn") (.var "ov")) 173,   -- 169
      .assign "ov" (.var "sn"),   -- 170
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 171
      .jmp 169,   -- 172
      .assign "r" (.lit 0),   -- 173
      .jmp 175,   -- 174
      .jmp 176,   -- 175
      .jmp 177,   -- 176
      .jmp 303,   -- 177
      .br (.eq (.var "op") (.lit 8)) 220,   -- 178
      .br (.ne (.var "tab") (.lit 0)) 219,   -- 179
      .assign "fdt" (.var "tab"),   -- 180
      .choose "oldfd" (.lit 129),   -- 181
      .choose "newfd" (.lit 129),   -- 182
      .choose "cloexec" (.lit 2),   -- 183
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 184
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 218,   -- 185
      .assign "l" (.var "fdt"),   -- 186
      .assign "me" .cpu,   -- 187
      .load "self" (Ref.at "current" (.var "me")),   -- 188
      .br .tt 195,   -- 189
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 190
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 194,   -- 191
      .jmp 195,   -- 192
      .jmp 194,   -- 193
      .jmp 189,   -- 194
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 195
      .br (.eq (.var "f") (.sym "NULL" 0)) 200,   -- 196
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 197
      .jmp 218,   -- 198
      .jmp 200,   -- 199
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 200
      .br (.ne (.var "of") (.var "f")) 205,   -- 201
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 202
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 203
      .jmp 206,   -- 204
      .assign "of" (.sym "NULL" 0),   -- 205
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 206
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 207
      .br (.ne (.var "of") (.sym "NULL" 0)) 216,   -- 208
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 209
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 210
      .br (.ne (.var "sn") (.var "ov")) 215,   -- 211
      .assign "ov" (.var "sn"),   -- 212
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 213
      .jmp 211,   -- 214
      .jmp 216,   -- 215
      .assign "r" (.var "newfd"),   -- 216
      .jmp 218,   -- 217
      .jmp 219,   -- 218
      .jmp 303,   -- 219
      .br (.eq (.var "op") (.lit 9)) 243,   -- 220
      .br (.ne (.var "tab") (.lit 0)) 242,   -- 221
      .assign "fdt" (.var "tab"),   -- 222
      .choose "fd" (.lit 129),   -- 223
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 224
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 241,   -- 225
      .assign "l" (.var "fdt"),   -- 226
      .assign "me" .cpu,   -- 227
      .load "self" (Ref.at "current" (.var "me")),   -- 228
      .br .tt 235,   -- 229
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 230
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 234,   -- 231
      .jmp 235,   -- 232
      .jmp 234,   -- 233
      .jmp 229,   -- 234
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 235
      .br (.ne (.var "f") (.sym "NULL" 0)) 239,   -- 236
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 237
      .jmp 239,   -- 238
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 239
      .jmp 241,   -- 240
      .jmp 242,   -- 241
      .jmp 303,   -- 242
      .br (.eq (.var "op") (.lit 10)) 268,   -- 243
      .br (.ne (.var "tab") (.lit 0)) 267,   -- 244
      .assign "fdt" (.var "tab"),   -- 245
      .choose "fd" (.lit 129),   -- 246
      .choose "on" (.lit 2),   -- 247
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 248
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 266,   -- 249
      .assign "l" (.var "fdt"),   -- 250
      .assign "me" .cpu,   -- 251
      .load "self" (Ref.at "current" (.var "me")),   -- 252
      .br .tt 259,   -- 253
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 254
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 258,   -- 255
      .jmp 259,   -- 256
      .jmp 258,   -- 257
      .jmp 253,   -- 258
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 259
      .br (.ne (.var "f") (.sym "NULL" 0)) 264,   -- 260
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 261
      .assign "r" (.lit 0),   -- 262
      .jmp 264,   -- 263
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 264
      .jmp 266,   -- 265
      .jmp 267,   -- 266
      .jmp 303,   -- 267
      .br (.ne (.var "tab") (.lit 0)) 303,   -- 268
      .assign "fdt" (.var "tab"),   -- 269
      .assign "i" (.lit 0),   -- 270
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 302,   -- 271
      .assign "l" (.var "fdt"),   -- 272
      .assign "me" .cpu,   -- 273
      .load "self" (Ref.at "current" (.var "me")),   -- 274
      .br .tt 281,   -- 275
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 276
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 280,   -- 277
      .jmp 281,   -- 278
      .jmp 280,   -- 279
      .jmp 275,   -- 280
      .assign "f" (.sym "NULL" 0),   -- 281
      .br (.and (.lt (.var "i") (.sym "FD_MAX" 128)) (.eq (.var "f") (.sym "NULL" 0))) 292,   -- 282
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 283
      .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 284
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 290,   -- 285
      .assign "f" (.var "s"),   -- 286
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 287
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 288
      .jmp 290,   -- 289
      .assign "i" (.add (.var "i") (.lit 1)),   -- 290
      .jmp 282,   -- 291
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 292
      .br (.ne (.var "f") (.sym "NULL" 0)) 301,   -- 293
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 294
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 295
      .br (.ne (.var "sn") (.var "ov")) 300,   -- 296
      .assign "ov" (.var "sn"),   -- 297
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 298
      .jmp 296,   -- 299
      .jmp 301,   -- 300
      .jmp 271,   -- 301
      .jmp 303,   -- 302
      .br (.ne (.var "pt") (.lit 0)) 332,   -- 303
      .assign "fdt" (.var "pt"),   -- 304
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 305
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 306
      .br (.ne (.var "sn") (.var "ov")) 311,   -- 307
      .assign "ov" (.var "sn"),   -- 308
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 309
      .jmp 307,   -- 310
      .br (.ne (.var "ov") (.lit 1)) 314,   -- 311
      .jmp 330,   -- 312
      .jmp 314,   -- 313
      .assign "i" (.lit 0),   -- 314
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 329,   -- 315
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 316
      .br (.ne (.var "f") (.sym "NULL" 0)) 326,   -- 317
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 318
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 319
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 320
      .br (.ne (.var "sn") (.var "ov")) 325,   -- 321
      .assign "ov" (.var "sn"),   -- 322
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 323
      .jmp 321,   -- 324
      .jmp 326,   -- 325
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 326
      .assign "i" (.add (.var "i") (.lit 1)),   -- 327
      .jmp 315,   -- 328
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 329
      .assign "pt" (.lit 0),   -- 330
      .jmp 332,   -- 331
      .br (.ne (.var "pf") (.lit 0)) 342,   -- 332
      .assign "f" (.var "pf"),   -- 333
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 334
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 335
      .br (.ne (.var "sn") (.var "ov")) 340,   -- 336
      .assign "ov" (.var "sn"),   -- 337
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 338
      .jmp 336,   -- 339
      .assign "pf" (.lit 0),   -- 340
      .jmp 342,   -- 341
      .jmp 2   -- 342
    ] 

set_option maxRecDepth 16000 in
theorem progA_eq : progA = progAL := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread holds its table's lock (`l`): from a successful
exchange to the release, at each of the eight sites (copy, install,
lookup, close, dup2, the flag's read and set, exec's close). -/
def hCp (c : Cpu) : Prop := (c.pc = 36 ∧ c.l "old" = 0) ∨ c.pc = 37 ∨ (40 ≤ c.pc ∧ c.pc ≤ 51)
def hIn (c : Cpu) : Prop :=
  (c.pc = 98 ∧ c.l "old" = 0) ∨ c.pc = 99 ∨ (102 ≤ c.pc ∧ c.pc ≤ 108) ∨ (111 ≤ c.pc ∧ c.pc ≤ 114)
def hLu (c : Cpu) : Prop := (c.pc = 134 ∧ c.l "old" = 0) ∨ c.pc = 135 ∨ (138 ≤ c.pc ∧ c.pc ≤ 142)
def hCl (c : Cpu) : Prop := (c.pc = 158 ∧ c.l "old" = 0) ∨ c.pc = 159 ∨ (162 ≤ c.pc ∧ c.pc ≤ 165)
def hDp (c : Cpu) : Prop :=
  (c.pc = 191 ∧ c.l "old" = 0) ∨ c.pc = 192 ∨ (195 ≤ c.pc ∧ c.pc ≤ 197) ∨ (199 ≤ c.pc ∧ c.pc ≤ 207)
def hGc (c : Cpu) : Prop := (c.pc = 231 ∧ c.l "old" = 0) ∨ c.pc = 232 ∨ (235 ≤ c.pc ∧ c.pc ≤ 239)
def hSc (c : Cpu) : Prop := (c.pc = 255 ∧ c.l "old" = 0) ∨ c.pc = 256 ∨ (259 ≤ c.pc ∧ c.pc ≤ 264)
def hCe (c : Cpu) : Prop := (c.pc = 277 ∧ c.l "old" = 0) ∨ c.pc = 278 ∨ (281 ≤ c.pc ∧ c.pc ≤ 292)
def holdsL (c : Cpu) : Prop := hCp c ∨ hIn c ∨ hLu c ∨ hCl c ∨ hDp c ∨ hGc c ∨ hSc c ∨ hCe c

/-- The copy's new table `nt` is this CPU's alone: from the allocator's
count store to the release of the source. -/
def copyLive (c : Cpu) : Prop := (c.pc = 25 ∨ (27 ≤ c.pc ∧ c.pc ≤ 51)) ∧ c.l "nt" ≠ 0
/-- The allocator has claimed `nt`, its count not yet stored. -/
def allocWin (c : Cpu) : Prop := ((c.pc = 9 ∨ c.pc = 23) ∧ c.l "ok" = 0) ∨ c.pc = 10 ∨ c.pc = 24
/-- The last share of `fdt` is gone and this CPU is closing it: from
the successful exchange that took the count to zero to the free. -/
def tearing (c : Cpu) : Prop :=
  ((c.pc = 307 ∨ c.pc = 310) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 311 ∧ c.l "ov" = 1) ∨
  (314 ≤ c.pc ∧ c.pc ≤ 329)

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
def pfDropped (c : Cpu) : Prop := ((c.pc = 336 ∨ c.pc = 339) ∧ c.l "sn" = c.l "ov") ∨ c.pc = 340
/-- The round's drop of `pt` has happened. -/
def ptDropped (c : Cpu) : Prop := ((c.pc = 307 ∨ c.pc = 310) ∧ c.l "sn" = c.l "ov") ∨ (311 ≤ c.pc ∧ c.pc ≤ 330)

instance (c : Cpu) (b : Nat) : Decidable (putHeld c b) := by unfold putHeld; infer_instance
instance (c : Cpu) : Decidable (pfDropped c) := by unfold pfDropped; infer_instance
instance (c : Cpu) : Decidable (ptDropped c) := by unfold ptDropped; infer_instance

/-! ## What a CPU holds

The references a CPU holds, as the list of what it names: a file made
and not yet installed, a file looked up, a file whose slot was emptied
and not yet put, the round's file to drop. A value 0 names nothing and
counts toward no file. -/

def heldF (c : Cpu) : List Nat :=
  (if (c.pc = 86 ∧ c.l "ok" = 0) ∨ c.pc = 87 ∨ c.pc = 88 then [c.l "nf"] else []) ++
  (if (89 ≤ c.pc ∧ c.pc ≤ 106) ∨ (112 ≤ c.pc ∧ c.pc ≤ 116) ∨ (c.pc = 117 ∧ 128 ≤ c.l "r") ∨ c.pc = 119
   then [c.l "f"] else []) ++
  (if 141 ≤ c.pc ∧ c.pc ≤ 144 then [c.l "f"] else []) ++
  (if (164 ≤ c.pc ∧ c.pc ≤ 166) ∨ putHeld c 167 then [c.l "f"] else []) ++
  (if c.pc = 203 ∨ c.pc = 45 then [c.l "f"] else []) ++
  (if c.pc = 204 ∨ (206 ≤ c.pc ∧ c.pc ≤ 208) ∨ putHeld c 209 then [c.l "of"] else []) ++
  (if c.pc = 282 ∨ (288 ≤ c.pc ∧ c.pc ≤ 293) ∨ putHeld c 294 then [c.l "f"] else []) ++
  (if putHeld c 319 then [c.l "f"] else []) ++
  (if pfDropped c then [] else [c.l "pf"])

/-- The shares of tables a CPU holds: its own, the round's to drop, a
table it has just made or copied, a share it has just taken to offer. -/
def heldT (c : Cpu) : List Nat :=
  (if c.pc = 78 then [] else [c.l "tab"]) ++
  (if ptDropped c then [] else [c.l "pt"]) ++
  (if c.pc = 11 ∨ c.pc = 13 ∨ c.pc = 14 then [c.l "nt"] else []) ++
  (if c.pc = 25 ∨ (27 ≤ c.pc ∧ c.pc ≤ 53) ∨ ((c.pc = 54 ∨ c.pc = 55) ∧ c.l "bx" ≠ 0) then [c.l "nt"] else []) ++
  (if c.pc = 64 ∨ ((c.pc = 65 ∨ c.pc = 66) ∧ c.l "bx" ≠ 0) then [c.l "tab"] else [])

/-! ## The invariant -/

/-- Slots are counted below this bound: every table is below NT + 1. -/
def SB : Nat := (NT + 1) * FDMAX

/-- The per-CPU facts about its own locals, by pc. -/
structure LocOK (c : Cpu) : Prop where
  pcMax : c.pc ≤ 342
  dead : c.pc ≠ 30 ∧ c.pc ≠ 38 ∧ c.pc ≠ 100 ∧ c.pc ≠ 111 ∧ c.pc ≠ 136 ∧ c.pc ≠ 160 ∧ c.pc ≠ 193 ∧
    c.pc ≠ 199 ∧ c.pc ≠ 233 ∧ c.pc ≠ 257 ∧ c.pc ≠ 279 ∧ c.pc ≠ 313
  bTab : c.l "tab" ≤ NT
  bPt : c.l "pt" ≤ NT
  bNt : c.l "nt" ≤ NT
  bFdt : c.l "fdt" ≤ NT
  bSrc : c.l "src" ≤ NT
  /-- The lock sites: `me` before the load of `self`, `self` through the loop. -/
  me : (c.pc = 33 ∨ c.pc = 95 ∨ c.pc = 131 ∨ c.pc = 155 ∨ c.pc = 188 ∨ c.pc = 228 ∨ c.pc = 252 ∨
    c.pc = 274) → c.l "me" = c.id
  self : ((34 ≤ c.pc ∧ c.pc ≤ 39) ∨ (96 ≤ c.pc ∧ c.pc ≤ 101) ∨ (132 ≤ c.pc ∧ c.pc ≤ 137) ∨
    (156 ≤ c.pc ∧ c.pc ≤ 161) ∨ (189 ≤ c.pc ∧ c.pc ≤ 194) ∨ (229 ≤ c.pc ∧ c.pc ≤ 234) ∨
    (253 ≤ c.pc ∧ c.pc ≤ 258) ∨ (275 ≤ c.pc ∧ c.pc ≤ 280)) → c.l "self" = c.id + 1
  /-- The lock is the table's. -/
  lSrc : (32 ≤ c.pc ∧ c.pc ≤ 51) → c.l "l" = c.l "src"
  lIn : (94 ≤ c.pc ∧ c.pc ≤ 114) → c.l "l" = c.l "fdt"
  lLu : (130 ≤ c.pc ∧ c.pc ≤ 142) → c.l "l" = c.l "fdt"
  lCl : (154 ≤ c.pc ∧ c.pc ≤ 165) → c.l "l" = c.l "fdt"
  lDp : (187 ≤ c.pc ∧ c.pc ≤ 207) → c.l "l" = c.l "fdt"
  lGc : (227 ≤ c.pc ∧ c.pc ≤ 239) → c.l "l" = c.l "fdt"
  lSc : (251 ≤ c.pc ∧ c.pc ≤ 264) → c.l "l" = c.l "fdt"
  lCe : (273 ≤ c.pc ∧ c.pc ≤ 292) → c.l "l" = c.l "fdt"
  /-- The table an operation is on is the CPU's own, and is one. -/
  srcTab : (20 ≤ c.pc ∧ c.pc ≤ 51) → c.l "src" = c.l "tab"
  fdtSh : c.pc = 63 → c.l "fdt" = c.l "tab"
  fdtIn : (88 ≤ c.pc ∧ c.pc ≤ 116) → c.l "fdt" = c.l "tab"
  fdtLu : (126 ≤ c.pc ∧ c.pc ≤ 144) → c.l "fdt" = c.l "tab"
  fdtCl : (150 ≤ c.pc ∧ c.pc ≤ 176) → c.l "fdt" = c.l "tab"
  fdtDp : (181 ≤ c.pc ∧ c.pc ≤ 218) → c.l "fdt" = c.l "tab"
  fdtGc : (223 ≤ c.pc ∧ c.pc ≤ 241) → c.l "fdt" = c.l "tab"
  fdtSc : (246 ≤ c.pc ∧ c.pc ≤ 266) → c.l "fdt" = c.l "tab"
  fdtCe : (270 ≤ c.pc ∧ c.pc ≤ 302) → c.l "fdt" = c.l "tab"
  tabCp : (19 ≤ c.pc ∧ c.pc ≤ 58) → c.l "tab" ≠ 0
  tabSh : (62 ≤ c.pc ∧ c.pc ≤ 68) → c.l "tab" ≠ 0
  tabIn : (83 ≤ c.pc ∧ c.pc ≤ 121) → c.l "tab" ≠ 0
  tabLu : (125 ≤ c.pc ∧ c.pc ≤ 145) → c.l "tab" ≠ 0
  tabCl : (149 ≤ c.pc ∧ c.pc ≤ 176) → c.l "tab" ≠ 0
  tabDp : (180 ≤ c.pc ∧ c.pc ≤ 218) → c.l "tab" ≠ 0
  tabGc : (222 ≤ c.pc ∧ c.pc ≤ 241) → c.l "tab" ≠ 0
  tabSc : (245 ≤ c.pc ∧ c.pc ≤ 266) → c.l "tab" ≠ 0
  tabCe : (269 ≤ c.pc ∧ c.pc ≤ 302) → c.l "tab" ≠ 0
  tabZ : ((6 ≤ c.pc ∧ c.pc ≤ 14) ∨ c.pc = 72) → c.l "tab" = 0
  fdtPt : (305 ≤ c.pc ∧ c.pc ≤ 329) → c.l "fdt" = c.l "pt"
  ptNZ : (304 ≤ c.pc ∧ c.pc ≤ 330) → c.l "pt" ≠ 0
  /-- The round's drops are empty outside their windows. -/
  ptZ : (c.pc ≤ 55 ∨ (60 ≤ c.pc ∧ c.pc ≤ 66) ∨ (70 ≤ c.pc ∧ c.pc ≤ 77) ∨ (81 ≤ c.pc ∧ c.pc ≤ 302) ∨
    331 ≤ c.pc) → c.l "pt" = 0
  pfZ : (c.pc ≤ 119 ∨ (123 ≤ c.pc ∧ c.pc ≤ 144) ∨ (147 ≤ c.pc ∧ c.pc ≤ 302) ∨ 341 ≤ c.pc) → c.l "pf" = 0
  /-- A table being made or copied is one. -/
  ntNZ : ((8 ≤ c.pc ∧ c.pc ≤ 10) ∨ (22 ≤ c.pc ∧ c.pc ≤ 24) ∨ c.pc = 25 ∨ (31 ≤ c.pc ∧ c.pc ≤ 51)) →
    c.l "nt" ≠ 0
  /-- Indices in range. -/
  iCp1 : (41 ≤ c.pc ∧ c.pc ≤ 50) → c.l "i" ≤ 128
  iCp2 : (42 ≤ c.pc ∧ c.pc ≤ 49) → c.l "i" < 128
  minfdB : (93 ≤ c.pc ∧ c.pc ≤ 102) → c.l "minfd" < 128
  iIn1 : (103 ≤ c.pc ∧ c.pc ≤ 113) → c.l "i" ≤ 128
  iIn2 : (104 ≤ c.pc ∧ c.pc ≤ 112) → c.l "i" < 128
  fdLu : (129 ≤ c.pc ∧ c.pc ≤ 142) → c.l "fd" < 128
  fdCl : (153 ≤ c.pc ∧ c.pc ≤ 165) → c.l "fd" < 128
  fdDp : (186 ≤ c.pc ∧ c.pc ≤ 207) → c.l "oldfd" < 128 ∧ c.l "newfd" < 128
  fdGc : (226 ≤ c.pc ∧ c.pc ≤ 239) → c.l "fd" < 128
  fdSc : (250 ≤ c.pc ∧ c.pc ≤ 264) → c.l "fd" < 128
  iCe1 : (271 ≤ c.pc ∧ c.pc ≤ 301) → c.l "i" ≤ 128
  iCe2 : (283 ≤ c.pc ∧ c.pc ≤ 290) → c.l "i" < 128
  iTd1 : (315 ≤ c.pc ∧ c.pc ≤ 328) → c.l "i" ≤ 128
  iTd2 : (316 ≤ c.pc ∧ c.pc ≤ 327) → c.l "i" < 128
  iTd3 : c.pc = 329 → c.l "i" = 128
  /-- install's result. -/
  rIn : ((92 ≤ c.pc ∧ c.pc ≤ 108) ∨ (112 ≤ c.pc ∧ c.pc ≤ 115)) → c.l "r" = 2 ^ 64 - 24
  rIn2 : c.pc = 110 → c.l "r" < 128
  /-- exec's close: nothing taken inside the scan, then the slot's file. -/
  fCe0 : (283 ≤ c.pc ∧ c.pc ≤ 286) → c.l "f" = 0
  fCeS : c.pc = 287 → c.l "f" = c.l "s"
  /-- The round's file drop puts `pf`. -/
  fPf : (334 ≤ c.pc ∧ c.pc ≤ 339) → c.l "f" = c.l "pf"
  /-- A file made is one of the test's. -/
  nfB : (85 ≤ c.pc ∧ c.pc ≤ 88) → 1 ≤ c.l "nf" ∧ c.l "nf" ≤ NF
  nfC : c.pc = 84 → c.l "nf" < NF
  /-- lookup's file before the range check. -/
  fLu0 : c.pc = 128 → c.l "f" = 0
  /-- An offer the box refused. -/
  bxNZ : (c.pc = 55 ∨ c.pc = 66) → c.l "bx" ≠ 0

/-- The per-CPU facts about shared words: the CPU's `current`, the
lock it holds, and what a CPU with a stake in a table knows of it. -/
structure GlobOK (g : Store) (c : Cpu) : Prop where
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  holds : holdsL c → g "owner" (c.l "l") = c.id + 1
  /-- The copy's new table: one share, and empty above the scan. -/
  cpRefs : copyLive c → g "refs" (c.l "nt") = 1
  cpFresh0 : (c.pc = 25 ∨ (27 ≤ c.pc ∧ c.pc ≤ 40)) → c.l "nt" ≠ 0 →
    ∀ j, j < 128 → g "slot" (c.l "nt" * 128 + j) = 0
  cpFreshA : ((41 ≤ c.pc ∧ c.pc ≤ 45) ∨ c.pc = 50) → ∀ j, c.l "i" ≤ j → j < 128 → g "slot" (c.l "nt" * 128 + j) = 0
  cpFreshB : (46 ≤ c.pc ∧ c.pc ≤ 49) → ∀ j, c.l "i" < j → j < 128 → g "slot" (c.l "nt" * 128 + j) = 0
  cpSrc : (43 ≤ c.pc ∧ c.pc ≤ 44) → g "slot" (c.l "src" * 128 + c.l "i") = c.l "f"
  /-- A table being made: allocated, no share, empty. -/
  alT : allocWin c → g "tlive" (c.l "nt") = 1 ∧ g "refs" (c.l "nt") = 0 ∧
    ∀ j, j < 128 → g "slot" (c.l "nt" * 128 + j) = 0
  /-- What the lock holder read. -/
  inS : c.pc = 105 → g "slot" (c.l "fdt" * 128 + c.l "i") = c.l "s"
  inZ : c.pc = 106 → g "slot" (c.l "fdt" * 128 + c.l "i") = 0
  luF : (139 ≤ c.pc ∧ c.pc ≤ 140) → g "slot" (c.l "fdt" * 128 + c.l "fd") = c.l "f"
  clF : c.pc = 163 → g "slot" (c.l "fdt" * 128 + c.l "fd") = c.l "f"
  dpF : (c.pc = 196 ∨ (200 ≤ c.pc ∧ c.pc ≤ 202)) → g "slot" (c.l "fdt" * 128 + c.l "oldfd") = c.l "f"
  dpO : (201 ≤ c.pc ∧ c.pc ≤ 203) → g "slot" (c.l "fdt" * 128 + c.l "newfd") = c.l "of"
  ceS : (284 ≤ c.pc ∧ c.pc ≤ 287) → g "slot" (c.l "fdt" * 128 + c.l "i") = c.l "s"
  /-- The table being closed: no share, allocated, emptied below the scan. -/
  tdTop : tearing c → g "refs" (c.l "fdt") = 0 ∧ g "tlive" (c.l "fdt") = 1
  tdZero : (315 ≤ c.pc ∧ c.pc ≤ 329) → ∀ j, j < c.l "i" → g "slot" (c.l "fdt" * 128 + j) = 0
  tdF : (317 ≤ c.pc ∧ c.pc ≤ 318) → g "slot" (c.l "fdt" * 128 + c.l "i") = c.l "f"
  tdCur : (319 ≤ c.pc ∧ c.pc ≤ 327) → g "slot" (c.l "fdt" * 128 + c.l "i") = 0

/-- The shared words a CPU's `GlobOK` reads. -/
def readsAt (c : Cpu) (w : String) (i : Nat) : Prop :=
  (w = "current" ∧ 1 ≤ c.pc ∧ i = c.id) ∨
  (w = "owner" ∧ holdsL c ∧ i = c.l "l") ∨
  (w = "slot" ∧ ∃ t, stake c t ∧ t * 128 ≤ i ∧ i < t * 128 + 128) ∨
  (w = "refs" ∧ ((copyLive c ∧ i = c.l "nt") ∨ (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt"))) ∨
  (w = "tlive" ∧ ((allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt")))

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
    s.g "refs" t = 0 ∧ ∀ j, j < 128 → s.g "slot" (t * 128 + j) = 0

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
    constructor <;> simp [init, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, copyLive, allocWin, tearing]
  excl := fun c c' t _ h _ => by
    simp [stake, init, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, copyLive, allocWin, tearing] at h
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

/-! ## The frame: what another CPU's step leaves alone -/

theorem rd_slot {c : Cpu} {t j : Nat} (hs : stake c t) (hj : j < 128) : readsAt c "slot" (t * 128 + j) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, t, hs, by omega, by omega⟩))

theorem stake_hold {c : Cpu} (hh : holdsL c) : stake c (c.l "l") := Or.inl ⟨hh, rfl⟩
theorem stake_hold' {c : Cpu} {x : String} (hh : holdsL c) (e : c.l "l" = c.l x) : stake c (c.l x) :=
  e ▸ stake_hold hh
theorem stake_copy {c : Cpu} (hc : copyLive c) : stake c (c.l "nt") := Or.inr (Or.inl ⟨hc, rfl⟩)
theorem stake_alloc {c : Cpu} (hc : allocWin c) : stake c (c.l "nt") := Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩))
theorem stake_tear {c : Cpu} (hc : tearing c) : stake c (c.l "fdt") := Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩))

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
    rw [hg "slot" _ (rd_slot (stake_hold' (by rcases (show c.pc = 43 ∨ c.pc = 44 by omega) with e | e <;> simp [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, e]) (hl.lSrc (by omega))) (hl.iCp2 (by omega)))]
    exact h.cpSrc hp
  alT := fun ha => by
    obtain ⟨h1, h2, h3⟩ := h.alT ha
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [hg "tlive" _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨ha, rfl⟩⟩))))]; exact h1
    · rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨ha, rfl⟩)⟩))))]; exact h2
    · rw [hg "slot" _ (rd_slot (stake_alloc ha) hj)]; exact h3 j hj
  inS := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (by rcases (show c.pc = 105 by omega) with e <;> simp [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, e]) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inS hp
  inZ := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (by rcases (show c.pc = 106 by omega) with e <;> simp [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, e]) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inZ hp
  luF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (by rcases (show c.pc = 139 ∨ c.pc = 140 by omega) with e | e <;> simp [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, e]) (hl.lLu (by omega))) (hl.fdLu (by omega)))]
    exact h.luF hp
  clF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (by rcases (show c.pc = 163 by omega) with e <;> simp [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, e]) (hl.lCl (by omega))) (hl.fdCl (by omega)))]
    exact h.clF hp
  dpF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (by rcases (show c.pc = 196 ∨ c.pc = 200 ∨ c.pc = 201 ∨ c.pc = 202 by omega) with e | e | e | e <;> simp [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, e]) (hl.lDp (by omega))) (hl.fdDp (by omega)).1)]
    exact h.dpF hp
  dpO := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (by rcases (show c.pc = 201 ∨ c.pc = 202 ∨ c.pc = 203 by omega) with e | e | e <;> simp [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, e]) (hl.lDp (by omega))) (hl.fdDp (by omega)).2)]
    exact h.dpO hp
  ceS := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (by rcases (show c.pc = 284 ∨ c.pc = 285 ∨ c.pc = 286 ∨ c.pc = 287 by omega) with e | e | e | e <;> simp [holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, e]) (hl.lCe (by omega))) (hl.iCe2 (by omega)))]
    exact h.ceS hp
  tdTop := fun ht => by
    obtain ⟨h1, h2⟩ := h.tdTop ht
    refine ⟨?_, ?_⟩
    · rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨ht, rfl⟩)⟩))))]; exact h1
    · rw [hg "tlive" _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨ht, rfl⟩⟩))))]; exact h2
  tdZero := fun hp j hj => by
    have hi := if e : c.pc = 329 then Nat.le_of_eq (hl.iTd3 e) else hl.iTd1 (by omega)
    rw [hg "slot" _ (rd_slot (stake_tear (by unfold tearing; omega)) (by omega))]; exact h.tdZero hp j hj
  tdF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_tear (by unfold tearing; omega)) (hl.iTd2 (by omega)))]; exact h.tdF hp
  tdCur := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_tear (by unfold tearing; omega)) (hl.iTd2 (by omega)))]; exact h.tdCur hp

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
      g' "refs" t = 0 ∧ ∀ j, j < 128 → g' "slot" (t * 128 + j) = 0) :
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

/-- A step that writes no shared word. -/
theorem Inv.step_local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK s.g c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } :=
  h.step_gen k c' s.g hid hloc hglob (fun _ _ _ _ _ => rfl)
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2)
    (fun x hx => by rw [hF x hx]) (fun t ht => by rw [hT t ht])
    h.boxB h.tlive1 h.dead

/-! ## Shares and stakes -/

/-- A lock holder's lock is its own table's, which is one. -/
theorem share_hold {c : Cpu} (hl : LocOK c) (hh : holdsL c) :
    c.l "l" = c.l "tab" ∧ c.l "tab" ≠ 0 ∧ c.pc ≠ 78 := by
  unfold holdsL hCp hIn hLu hCl hDp hGc hSc hCe at hh
  rcases hh with h | h | h | h | h | h | h | h
  · exact ⟨(hl.lSrc (by omega)).trans (hl.srcTab (by omega)), hl.tabCp (by omega), by omega⟩
  · exact ⟨(hl.lIn (by omega)).trans (hl.fdtIn (by omega)), hl.tabIn (by omega), by omega⟩
  · exact ⟨(hl.lLu (by omega)).trans (hl.fdtLu (by omega)), hl.tabLu (by omega), by omega⟩
  · exact ⟨(hl.lCl (by omega)).trans (hl.fdtCl (by omega)), hl.tabCl (by omega), by omega⟩
  · exact ⟨(hl.lDp (by omega)).trans (hl.fdtDp (by omega)), hl.tabDp (by omega), by omega⟩
  · exact ⟨(hl.lGc (by omega)).trans (hl.fdtGc (by omega)), hl.tabGc (by omega), by omega⟩
  · exact ⟨(hl.lSc (by omega)).trans (hl.fdtSc (by omega)), hl.tabSc (by omega), by omega⟩
  · exact ⟨(hl.lCe (by omega)).trans (hl.fdtCe (by omega)), hl.tabCe (by omega), by omega⟩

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
    (hw : w ≠ "fcnt" ∧ w ≠ "slot" ∧ w ≠ "refs" ∧ w ≠ "box" ∧ w ≠ "tlive")
    (hfr : ∀ c, c ≠ k → ¬ readsAt (s.cpu c) w i)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set w i v) c')
    (hexcl : ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set w i v, cpu := upd s.cpu k c' } := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have hset : ∀ w' i', w' ≠ w → (s.g.set w i v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set hfr) hexcl (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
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
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set "fcnt" y v, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "fcnt" → (s.g.set "fcnt" y v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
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
  · have hp : 305 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 329 := by unfold tearing at ht; omega
    have e1 := hl.fdtPt hp
    have hnz := hl.ptNZ (by omega)
    refine ⟨by rw [← e, e1]; omega, by rw [← e]; exact hl.bFdt, ?_⟩
    rw [← e]; exact ((h.glob k).tdTop ht).2
/-- A store to a slot of a table the CPU has the stake in, below the
bound: the count moves by the old and the new file, against the CPU's
references. -/
theorem Inv.step_slot {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t j v : Nat)
    (hj : j < 128) (hst : stake (s.cpu k) t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "slot" (t * 128 + j) v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x + (if v = x then 1 else 0) =
                        (heldF (s.cpu k)).count x + (if s.g "slot" (t * 128 + j) = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set "slot" (t * 128 + j) v, cpu := upd s.cpu k c' } := by
  obtain ⟨-, htn, hlive⟩ := h.stake_live k hst
  have hset : ∀ w' i', w' ≠ "slot" → (s.g.set "slot" (t * 128 + j) v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
  · rcases hr with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, t', ht', h1, h2⟩ | ⟨he, -⟩ | ⟨he, -⟩
    · simp at he
    · simp at he
    · have e : t' = t := by omega
      subst e
      exact h.excl k c t' (Ne.symm hck) hst ht'
    · simp at he
    · simp at he
  · have e := hF x hx
    have e2 := countBelow_set s.g "slot" x (t * 128 + j) v SB (by simp only [SB, FDMAX, NT] at htn ⊢; omega)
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
    (hT : ∀ t, 1 ≤ t → (heldT c').count t + (if X = t then 1 else 0) = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set "box" 0 X, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "box" → (s.g.set "box" 0 X) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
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
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t + (if s.g "box" 0 = t then 1 else 0)) :
    Inv { s with g := s.g.set "box" 0 0, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "box" → (s.g.set "box" 0 0) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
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
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t + (if t = t0 then 1 else 0)) :
    Inv { s with g := s.g.set "refs" t0 (s.g "refs" t0 + 1), cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 (s.g "refs" t0 + 1)) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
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
    (hT : ∀ t, 1 ≤ t → (heldT c').count t + (if t = t0 then 1 else 0) = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set "refs" t0 (ov - 1), cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 (ov - 1)) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hge := h.refs_ge h1 k
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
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
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set "tlive" t0 1, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "tlive" → (s.g.set "tlive" t0 1) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  obtain ⟨d1, d2⟩ := h.dead t0 h1 hb e
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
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
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t + (if t = t0 then 1 else 0)) :
    Inv { s with g := s.g.set "refs" t0 1, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 1) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hst : stake (s.cpu k) t0 := et ▸ stake_alloc ha
  obtain ⟨a1, a2, -⟩ := (h.glob k).alT ha
  rw [et] at a1 a2
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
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
    (hz : ∀ j, j < 128 → s.g "slot" (t0 * 128 + j) = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "tlive" t0 0) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set "tlive" t0 0, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "tlive" → (s.g.set "tlive" t0 0) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hst : stake (s.cpu k) t0 := et ▸ stake_tear ht
  have r0 := ((h.glob k).tdTop ht).1
  rw [et] at r0
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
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
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set "fcnt" y (s.g "fcnt" y + 1), cpu := upd s.cpu k c' } :=
  h.step_fcnt k c' y _ hid hloc hglob hstake (fun x hx => by
    rw [hD x hx]
    by_cases e : x = y
    · subst e; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [e, e', ite_false]; omega) hT

/-- file_put's exchange that succeeds: one fewer, a reference the CPU held. -/
theorem Inv.step_fput {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y ov : Nat)
    (e : s.g "fcnt" y = ov)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y (ov - 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hD : ∀ x, 1 ≤ x → (heldF c').count x + (if y = x then 1 else 0) = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set "fcnt" y (ov - 1), cpu := upd s.cpu k c' } :=
  h.step_fcnt k c' y _ hid hloc hglob hstake (fun x hx => by
    have d := hD x hx
    by_cases ex : x = y
    · subst ex
      have := h.files_ge hx k
      simp only [ite_true] at d ⊢; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false] at d ⊢; omega) hT

/-- The test's file made: a file with no references gets one, the CPU's. -/
theorem Inv.step_falloc {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (e : s.g "fcnt" y = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y 1) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hD : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x + (if y = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t) :
    Inv { s with g := s.g.set "fcnt" y 1, cpu := upd s.cpu k c' } :=
  h.step_fcnt k c' y _ hid hloc hglob hstake (fun x hx => by
    rw [hD x hx]
    by_cases ex : x = y
    · subst ex; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false]; omega) hT

end Files.Fd
