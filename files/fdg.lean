-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Count
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/fdg.lean

A descriptor table that grows on demand (PLAN.md, c26; the owner's
ruling (5) of 2026-11-15): the program of a table of one fixed size
(the first family, files/fd.lean, which fd.c was emitted from before
c26b; deleted, PLAN.md, x-delete-fd-lean) with the table's slots
moved out of the table into a storage the table names, and its
invariant with the table's size and storage as state. files/fd.c is
printed from this module's operations by files/fd_gen.lean.

The table. `struct fdtable` keeps its lock and its count of sharing
groups and gains a size (`cap`, the C's `size`) and the address of its
storage (`stor`, `slots`); a storage is an array of slots, each a
file, a close-on-exec flag and a reserved mark (`pslot`, `pclx`,
`prsv` at `x * FD_MAX + i` for the storage `x`; the C's `x[i].file`
and its two bytes). A table is made with a storage of FD_SMALL slots,
64, the reference kernel's first size and one slab object, and grows
once, to FD_MAX, 1024, what RLIMIT_NOFILE reports: two sizes, one
growth, never a shrink.

The growth (`grow`, the C's `fd_grow`) is made inside a section of
the table's own lock by the three operations that can need a slot at
or beyond the size: `install` and `reserve`, when their scan reaches
the size below FD_MAX, and `dup2`, when its new descriptor is at or
beyond the size. It takes a storage of FD_MAX slots from the
allocator, copies every slot, flag and mark below the old size,
publishes the new storage, then the new size, and frees the old
storage. No reader can hold the old one: every operation loads the
storage and the size after it has the lock (`enter`) and keeps
neither past its release, and the last put's teardown, which takes no
lock, runs when no other share is left. A growth that finds no
storage changes nothing and answers ERR(ENOMEM), as the reference
kernel's expand_files does. `fdtable_copy` makes its new table inside
the source's section, at the size the source has there.

Two programs from one text. Every function takes `p`: with `p` true a
slot is its storage's word, which is the C (`progP` over the lock's
specification, `progC` over its real bodies); with `p` false it is
the table's own word, `slot`, `cloex` and `resv` at `t * FD_MAX + i`
as in the fixed table, and the program (`progA`) is the one the count
invariant is over. The two have the same instructions at the same
places but for those words; what `progA` keeps of the storages is
their bookkeeping (which table has which, who holds one, the
allocator's zeroing, the growth's copy), instruction for instruction
as the C makes it. files/fdg_sim.py runs both side by side and checks
after every step that the tables' words of the first are the second's
storages seen through each table's `stor` and `cap`: the relation the
simulation between the two is to prove.

The invariant (`Inv`) is the fixed table's (the two counts, a stake
in a table, the reserved slots) and, new here: what a section has loaded
is the table's storage and size (`slF`, `capF`); an index used is
below the size (`iLtN` and its like); slots and marks from the size
up are empty (`capZ`); a table with a share has a size and a storage
(`tinit`); a storage in a CPU's hand (`sown`: from the allocator,
replaced by a growth, or of a table being freed) is in no other hand
and is no table's (`sexcl`, `spriv`), no two tables have one storage
(`sinj`), a table's storage is out (`storL`); the allocator's zeroing
and the growth's copy by their scans (`zAll` to `zDone`, `cAll`,
`cHi`).

What is proved here: the two listings (`progA_eq`, `progP_eq`) and
the invariant of the initial state (`inv_init`). The invariant has
been run on executions (files/fdg_sim.py: every clause, the storages'
exclusion, the relation between the two programs, and fifteen changes
to the growth that each must fail) and its step theorem is owed, with
everything that follows it (PLAN.md, c26, "What is left").

The model's allocators are files/fd_alloc.c's contracts, trusted as
for the fixed table: a table no one names, live with one share, and a
storage no one names, every word of it zero (the zeroing written out,
`storeNew`); a free is an exchange, a draining instruction.
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat}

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
def errENOMEM : Expr := .sym "ERR(ENOMEM)" (2 ^ 64 - 12)
/-- Storages are 1..NS in the test. -/
def NS : Nat := 4
/-- `FD_SMALL`: the slots of the storage a table is made with
(files/fd.h); a table grows once, to FD_MAX. -/
def FDSMALL : Nat := 64
def fdSmall : Expr := .sym "FD_SMALL" FDSMALL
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
/-- A table's storage (`fdt->slots`; 0: none) and the number of its
slots (`fdt->size`: FD_SMALL, or FD_MAX once grown). -/
def storOf (t : Expr) : Ref := Ref.at "stor" t
def capOf (t : Expr) : Ref := Ref.at "cap" t
/-- The storage allocator's view of a storage: 1 while it is out. -/
def sliveOf (x : Expr) : Ref := Ref.at "slive" x
/-- Slot `i` of the storage `x`, its flag and its mark: the fields of
`x[i]` in C, one word each at `x * FD_MAX + i`. -/
def pslotOf (x i : Expr) : Ref := Ref.at "pslot" (.add (.mul x fdMax) i)
def pclxOf (x i : Expr) : Ref := Ref.at "pclx" (.add (.mul x fdMax) i)
def prsvOf (x i : Expr) : Ref := Ref.at "prsv" (.add (.mul x fdMax) i)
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

/-- Slot `i` of the table `t`, whose storage the CPU has loaded into
`sl`, with its flag and its mark. In the program the C is (`p`) it is
the storage's word, `sl[i]`'s field; in the program the count
invariant is over it is the table's own word, the storage's word seen
through the table (files/fd_view.lean carries the one to the other). -/
def slotAt (p : Bool) (t sl : String) (i : Expr) : Ref := if p then pslotOf (v sl) i else slotOf (v t) i
def clxAt (p : Bool) (t sl : String) (i : Expr) : Ref := if p then pclxOf (v sl) i else clxOf (v t) i
def resvAt (p : Bool) (t sl : String) (i : Expr) : Ref := if p then prsvOf (v sl) i else resvOf (v t) i

/-! ## The program -/

/-- Take table `t`'s lock: the lock is `t`'s, so the model's lock
index `l` is the table (a ghost assignment: the C names the lock by
its address). -/
def lockOn (t : String) (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (v t))) (.call s!"adaptive_acquire(&{t}->lock)" acq)
def unlockOn (t : String) (rel : Stmt) : Stmt := .call s!"adaptive_release(&{t}->lock)" rel
/-- Enter a section of table `t`'s lock: its storage and its size are
read afresh in every section, and a storage's address is kept in no
local past the release (so a growth, which holds the lock, may free
the storage it replaced as soon as it has published the new one). -/
def enter (t : String) (acq : Stmt) : Stmt :=
  seqs [lockOn t acq, .load "sl" (storOf (v t)), .load "n" (capOf (v t))]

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

/-- A storage from the trusted allocator (files/fd_alloc.c): one not
out, made so, every slot, flag and mark of it zero; or none. The
zeroing is the allocator's, written out so that the proof has it. -/
def storeNew : Stmt := seqs [
  .choose "ns" (.lit (NS + 1)),
  .ite (.ne (v "ns") (.lit 0))
    (seqs [.cas "sk" (sliveOf (v "ns")) (.lit 0) (.lit 1),
           .ite (.eq (v "sk") (.lit 0))
             (seqs [.assign "j" (.lit 0),
                    .«while» (.lt (v "j") fdMax) (seqs [
                      .store (pslotOf (v "ns") (v "j")) (.lit 0),
                      .store (pclxOf (v "ns") (v "j")) (.lit 0),
                      .store (prsvOf (v "ns") (v "j")) (.lit 0),
                      .assign "j" (.add (v "j") (.lit 1))])])
             (.assign "ns" (.lit 0))])
    .skip]

/-- `nt = fdtable_new()` and `nt = fdtable_new_big()`, the trusted
allocator (files/fd_alloc.c): a storage of `size` slots, then a table
not allocated, its lock free, made live with that size, that storage
and one share; or none, the storage given back. -/
def newBody (size : Expr) : Stmt := seqs [
  .assign "nt" (.lit 0),
  storeNew,
  .ite (.ne (v "ns") (.lit 0))
    (seqs [.choose "nt" (.lit (NT + 1)),
           .ite (.ne (v "nt") (.lit 0))
             (seqs [.cas "ok" (tliveOf (v "nt")) (.lit 0) (.lit 1),
                    .ite (.eq (v "ok") (.lit 0))
                      (seqs [.store (capOf (v "nt")) size,
                             .store (storOf (v "nt")) (v "ns"),
                             .store (refsOf (v "nt")) (.lit 1)])
                      (.assign "nt" (.lit 0))])
             .skip,
           .ite (.eq (v "nt") (.lit 0)) (.xchg "_" (sliveOf (v "ns")) (.lit 0)) .skip])
    .skip]

/-- `gr = fd_grow(fdt)`: the one growth of a table, from FD_SMALL slots
to FD_MAX, by a caller that holds the table's lock and has found its
size FD_SMALL. A storage of FD_MAX slots is taken; every slot, flag
and mark is copied to it; it is published as the table's storage and
the size follows; the old storage is freed, which no other CPU can be
reading, since every reader loads the storage inside a section of
this lock. 1, or 0 with nothing changed when there is no storage to
be had. -/
def grow (p : Bool) : Stmt := seqs [
  .assign "gr" (.lit 0),
  .call "ns = fdslots_new(FD_MAX)" storeNew,
  .ite (.ne (v "ns") NONE)
    (seqs [.load "os" (storOf (v "fdt")),
           .assign "j" (.lit 0),
           .«while» (.lt (v "j") fdSmall) (seqs [
             .load "gf" (slotAt p "fdt" "os" (v "j")),
             .store (pslotOf (v "ns") (v "j")) (v "gf"),
             .load "ge" (clxAt p "fdt" "os" (v "j")),
             .store (pclxOf (v "ns") (v "j")) (v "ge"),
             .load "gv" (resvAt p "fdt" "os" (v "j")),
             .store (prsvOf (v "ns") (v "j")) (v "gv"),
             .assign "j" (.add (v "j") (.lit 1))]),
           .store (storOf (v "fdt")) (v "ns"),
           .store (capOf (v "fdt")) fdMax,
           .call "fdslots_free(os, FD_SMALL)" (.xchg "_" (sliveOf (v "os")) (.lit 0)),
           .assign "gr" (.lit 1)])
    .skip]

/-- A caller of `fd_grow` inside its section: no storage is ENOMEM,
the lock released; else the new storage and size are the section's. -/
def growOr (p : Bool) (rel : Stmt) : Stmt := seqs [
  .call "gr = fd_grow(fdt)" (grow p),
  .ite (.eq (v "gr") (.lit 0))
    (seqs [unlockOn "fdt" rel, .assign "r" errENOMEM, .ret])
    .skip,
  .load "sl" (storOf (v "fdt")),
  .assign "n" fdMax]

/-- `fdtable_copy(src)`: a new table holding the same files, each with
one more reference, and the same flags. The new table is made inside
the section, of the size the source has there: the source cannot grow
while its lock is held, so every slot copied has its place. -/
def copy (p : Bool) (acq rel : Stmt) : Stmt := .block (seqs [
  enter "src" acq,
  .ite (.lt fdSmall (v "n"))
    (.call "nt = fdtable_new_big()" (newBody fdMax))
    (.call "nt = fdtable_new()" (newBody fdSmall)),
  .ite (.eq (v "nt") NONE) (.seq (unlockOn "src" rel) .ret) .skip,
  .load "nsl" (storOf (v "nt")),
  .assign "i" (.lit 0),
  .«while» (.lt (v "i") (v "n")) (seqs [
    .load "f" (slotAt p "src" "sl" (v "i")),
    .ite (.ne (v "f") NONE)
      (.seq (fileGet "f") (.store (slotAt p "nt" "nsl" (v "i")) (v "f")))
      .skip,
    .load "e" (clxAt p "src" "sl" (v "i")),
    .store (clxAt p "nt" "nsl" (v "i")) (v "e"),
    .assign "i" (.add (v "i") (.lit 1))]),
  unlockOn "src" rel])

/-- `fdtable_get(fdt)`: one more sharing group. -/
def get : Stmt := .fetchAdd "_" (refsOf (v "fdt")) (.lit 1)

/-- A slot drop has the same count effect as filePut and also
releases this table's POSIX locks on the file's vnode. -/
def closePut (x : String) : Stmt :=
  .call s!"file_close_put(fdt, {x})" (decr (fcntOf (v x)))

/-- `fdtable_put(fdt)`: one fewer; the last closes every slot (with
no lock: nobody else can reach the table) and frees the table (the
allocator's free: the storage and then the table, each an exchange:
see the header). -/
def put (p : Bool) : Stmt := .block (seqs [
  decr (refsOf (v "fdt")),
  .ite (.ne (v "ov") (.lit 1)) .ret .skip,
  .load "sl" (storOf (v "fdt")),
  .load "n" (capOf (v "fdt")),
  .assign "i" (.lit 0),
  .«while» (.lt (v "i") (v "n")) (seqs [
    .load "f" (slotAt p "fdt" "sl" (v "i")),
    .ite (.ne (v "f") NONE)
      (.seq (.store (slotAt p "fdt" "sl" (v "i")) NONE) (closePut "f"))
      .skip,
    .store (clxAt p "fdt" "sl" (v "i")) (.lit 0),
    .assign "i" (.add (v "i") (.lit 1))]),
  .call "fdtable_free(fdt)" (seqs [
    .store (storOf (v "fdt")) (.lit 0),
    .xchg "_" (sliveOf (v "sl")) (.lit 0),
    .xchg "_" (tliveOf (v "fdt")) (.lit 0)])])

/-- `fdtable_close_exec(fdt)`: close the slots marked close-on-exec,
one per section of the lock, each file put with no lock held (as
Linux's do_close_on_exec drops its lock between closes). -/
def closeExec (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  .assign "i" (.lit 0),
  .«while» (.lt (v "i") fdMax) (seqs [
    enter "fdt" acq,
    .assign "f" NONE,
    .«while» (.and (.lt (v "i") (v "n")) (.eq (v "f") NONE)) (seqs [
      .load "s" (slotAt p "fdt" "sl" (v "i")),
      .load "e" (clxAt p "fdt" "sl" (v "i")),
      .ite (.and (.ne (v "s") NONE) (.ne (v "e") (.lit 0)))
        (seqs [.assign "f" (v "s"),
               .store (slotAt p "fdt" "sl" (v "i")) NONE,
               .store (clxAt p "fdt" "sl" (v "i")) (.lit 0)])
        .skip,
      .assign "i" (.add (v "i") (.lit 1))]),
    .ite (.lt (v "i") (v "n")) .skip (.assign "i" fdMax),
    unlockOn "fdt" rel,
    .ite (.ne (v "f") NONE) (closePut "f") .skip])]

/-- `fd_install(fdt, f, cloexec, minfd)`: the lowest slot at or above
`minfd` that is empty and not reserved takes the caller's reference. -/
def install (p : Bool) (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "r" errEMFILE,
  .ite (.lt (v "minfd") fdMax)
    (seqs [
      enter "fdt" acq,
      .assign "i" (v "minfd"),
      .«while» (.lt (v "i") fdMax)
        (.ite (.lt (v "i") (v "n"))
          (seqs [
            .load "s" (slotAt p "fdt" "sl" (v "i")),
            .load "rv" (resvAt p "fdt" "sl" (v "i")),
            .ite (.and (.eq (v "s") NONE) (.eq (v "rv") (.lit 0)))
              (seqs [.store (slotAt p "fdt" "sl" (v "i")) (v "f"),
                     .store (clxAt p "fdt" "sl" (v "i")) (v "cloexec"),
                     unlockOn "fdt" rel,
                     .assign "r" (v "i"),
                     .ret])
              .skip,
            .assign "i" (.add (v "i") (.lit 1))])
          (growOr p rel)),
      unlockOn "fdt" rel])
    (.assign "r" errEINVAL)])

/-- `fd_reserve(fdt, minfd)`: the lowest slot at or above `minfd` that
is empty and not reserved is marked reserved, and is the caller's
until it commits a file to it or gives it back; the slot stays empty,
so the descriptor names no file meanwhile (Linux's
get_unused_fd_flags). -/
def reserve (p : Bool) (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "r" errEMFILE,
  .ite (.lt (v "minfd") fdMax)
    (seqs [
      enter "fdt" acq,
      .assign "i" (v "minfd"),
      .«while» (.lt (v "i") fdMax)
        (.ite (.lt (v "i") (v "n"))
          (seqs [
            .load "s" (slotAt p "fdt" "sl" (v "i")),
            .load "rv" (resvAt p "fdt" "sl" (v "i")),
            .ite (.and (.eq (v "s") NONE) (.eq (v "rv") (.lit 0)))
              (seqs [.store (resvAt p "fdt" "sl" (v "i")) (.lit 1),
                     unlockOn "fdt" rel,
                     .assign "r" (v "i"),
                     .ret])
              .skip,
            .assign "i" (.add (v "i") (.lit 1))])
          (growOr p rel)),
      unlockOn "fdt" rel])
    (.assign "r" errEINVAL)])

/-- `fd_commit(fdt, fd, f, cloexec)`: the slot `fd`, which the caller
reserved, takes the caller's reference to `f` and is reserved no more
(Linux's fd_install). The mark goes first, so a marked slot is empty
at every instruction. -/
def commit (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  lockOn "fdt" acq,
  .load "sl" (storOf (v "fdt")),
  .store (resvAt p "fdt" "sl" (v "fd")) (.lit 0),
  .store (slotAt p "fdt" "sl" (v "fd")) (v "f"),
  .store (clxAt p "fdt" "sl" (v "fd")) (v "cloexec"),
  unlockOn "fdt" rel]

/-- `fd_unreserve(fdt, fd)`: the slot `fd`, which the caller reserved,
is given back, empty as it was (Linux's put_unused_fd). -/
def unreserve (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  lockOn "fdt" acq,
  .load "sl" (storOf (v "fdt")),
  .store (resvAt p "fdt" "sl" (v "fd")) (.lit 0),
  unlockOn "fdt" rel]

/-- `f = fd_lookup(fdt, fd)`: the file, with a reference for the caller. -/
def lookup (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  .assign "f" NONE,
  .ite (.lt (v "fd") fdMax)
    (seqs [enter "fdt" acq,
           .ite (.lt (v "fd") (v "n"))
             (seqs [.load "f" (slotAt p "fdt" "sl" (v "fd")),
                    .ite (.ne (v "f") NONE) (fileGet "f") .skip])
             .skip,
           unlockOn "fdt" rel])
    .skip]

/-- `fd_close(fdt, fd)`: empty the slot, then drop its reference. -/
def close (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  .assign "r" errEBADF,
  .ite (.lt (v "fd") fdMax)
    (seqs [enter "fdt" acq,
           .ite (.lt (v "fd") (v "n"))
             (seqs [.load "f" (slotAt p "fdt" "sl" (v "fd")),
                    .store (slotAt p "fdt" "sl" (v "fd")) NONE,
                    .store (clxAt p "fdt" "sl" (v "fd")) (.lit 0)])
             (.assign "f" NONE),
           unlockOn "fdt" rel,
           .ite (.ne (v "f") NONE) (.seq (closePut "f") (.assign "r" (.lit 0))) .skip])
    .skip]

/-- `fd_dup2(fdt, oldfd, newfd, cloexec)`: `newfd` names `oldfd`'s
file; the new reference is taken before the old slot's is dropped. A
`newfd` that is reserved is another thread's until it is committed or
given back: EBUSY, as Linux's do_dup2. -/
def dup2 (p : Bool) (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "r" errEBADF,
  .ite (.and (.lt (v "oldfd") fdMax) (.lt (v "newfd") fdMax))
    (seqs [enter "fdt" acq,
           .ite (.lt (v "oldfd") (v "n"))
             (.load "f" (slotAt p "fdt" "sl" (v "oldfd")))
             (.assign "f" NONE),
           .ite (.eq (v "f") NONE) (.seq (unlockOn "fdt" rel) .ret) .skip,
           .ite (.lt (v "newfd") (v "n")) .skip (growOr p rel),
           .load "rv" (resvAt p "fdt" "sl" (v "newfd")),
           .ite (.ne (v "rv") (.lit 0))
             (seqs [unlockOn "fdt" rel, .assign "r" errEBUSY, .ret])
             .skip,
           .load "of" (slotAt p "fdt" "sl" (v "newfd")),
           .ite (.ne (v "of") (v "f"))
             (.seq (fileGet "f") (.store (slotAt p "fdt" "sl" (v "newfd")) (v "f")))
             (.assign "of" NONE),
           .store (clxAt p "fdt" "sl" (v "newfd")) (v "cloexec"),
           unlockOn "fdt" rel,
           .ite (.ne (v "of") NONE) (closePut "of") .skip,
           .assign "r" (v "newfd")])
    .skip])

/-- `fd_get_cloexec(fdt, fd)`. -/
def getCl (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  .assign "r" errEBADF,
  .ite (.lt (v "fd") fdMax)
    (seqs [enter "fdt" acq,
           .ite (.lt (v "fd") (v "n"))
             (seqs [.load "f" (slotAt p "fdt" "sl" (v "fd")),
                    .ite (.ne (v "f") NONE) (.load "r" (clxAt p "fdt" "sl" (v "fd"))) .skip])
             .skip,
           unlockOn "fdt" rel])
    .skip]

/-- `fd_set_cloexec(fdt, fd, on)`. -/
def setCl (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  .assign "r" errEBADF,
  .ite (.lt (v "fd") fdMax)
    (seqs [enter "fdt" acq,
           .ite (.lt (v "fd") (v "n"))
             (seqs [.load "f" (slotAt p "fdt" "sl" (v "fd")),
                    .ite (.ne (v "f") NONE)
                      (.seq (.store (clxAt p "fdt" "sl" (v "fd")) (v "on")) (.assign "r" (.lit 0)))
                      .skip])
             .skip,
           unlockOn "fdt" rel])
    .skip]

/-- `fd_size(fdt)`: the table's size, FD_SMALL or FD_MAX, read under
its lock (select's cut, files/calls.c). The size changes only under
the lock, so the answer is the size the table has from the load to
the release, never more than the table then has. -/
def size (acq rel : Stmt) : Stmt := seqs [
  lockOn "fdt" acq,
  .load "r" (capOf (v "fdt")),
  unlockOn "fdt" rel]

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
def opA (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  .choose "fd" (.lit (FDMAX + 1)),
  .choose "cloexec" (.lit 2),
  .choose "minfd" (.lit (FDMAX + 1)),
  .choose "on" (.lit 2),
  .choose "cmd" (.lit 1031),
  .assign "fdt" (v "tab"),
  .ite (.eq (v "fdt") NONE) .skip
    (seqs [.call "f = fd_lookup(fdt, fd)" (lookup p acq rel),
           .assign "hf" (v "f"),
           .ite (.eq (v "hf") NONE) .skip
             (seqs [.choose "rf" (.lit 2),
                    .ite refusedA (filePut "hf")
                      (.ite (.or (.eq (v "cmd") fDupfd) (.eq (v "cmd") fDupfdCloexec))
                        (seqs [.call "r = fd_install(fdt, f, cloexec, minfd)" (install p acq rel),
                               .ite (isErr "r") (filePut "hf") .skip])
                        (seqs [.ite (.eq (v "cmd") fGetfd)
                                 (.call "r = fd_get_cloexec(fdt, fd)" (getCl p acq rel))
                                 (.ite (.eq (v "cmd") fSetfd)
                                   (.call "r = fd_set_cloexec(fdt, fd, on)" (setCl p acq rel))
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
def rsvTo (p : Bool) (x : String) (acq rel : Stmt) : Stmt :=
  seqs [.assign "minfd" (.lit 0), reserve p acq rel, .assign x (v "r")]
def cmtOf (p : Bool) (x y : String) (acq rel : Stmt) : Stmt :=
  seqs [.assign "fd" (v x), .assign "f" (v y), .choose "cloexec" (.lit 2), commit p acq rel]
def unrOf (p : Bool) (x : String) (acq rel : Stmt) : Stmt := .seq (.assign "fd" (v x)) (unreserve p acq rel)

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
def reservesB (p : Bool) (acq rel : Stmt) : Stmt :=
  .seq (.call "ra = fd_reserve(fdt, 0)" (rsvTo p "ra" acq rel))
    (.ite (okC "ra")
      (.seq (.call "rb = fd_reserve(fdt, 0)" (rsvTo p "rb" acq rel))
        (.ite (okC "rb")
          (.seq (.call "pipe2_keep(fdt, ra, rb, fa, fb)" keepB) (.assign "pr" (.lit 0)))
          (seqs [.call "fd_unreserve(fdt, ra)" (unrOf p "ra" acq rel),
                 filePut "fa", filePut "fb", .assign "pr" (v "rb")])))
      (seqs [filePut "fa", filePut "fb", .assign "pr" (v "ra")]))

/-- The record read back; both slots given back and both files put. -/
def abortB (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  .call "pipe2_kept(&fdt, &ra, &rb, &fa, &fb)" keptB,
  .call "fd_unreserve(fdt, ra)" (unrOf p "ra" acq rel),
  .call "fd_unreserve(fdt, rb)" (unrOf p "rb" acq rel),
  filePut "fa", filePut "fb", .assign "pr" errEFAULT]

/-- The record read back; each file committed to its slot. -/
def commitB (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  .call "pipe2_kept(&fdt, &ra, &rb, &fa, &fb)" keptB,
  .call "fd_commit(fdt, ra, fa, cloexec)" (cmtOf p "ra" "fa" acq rel),
  .call "fd_commit(fdt, rb, fb, cloexec)" (cmtOf p "rb" "fb" acq rel)]

/-- The test's fourteenth operation, in sys_pipe2's shape
(files/pipe2call.lean's `make`, then by its result one of `commit`
and `abort`): two files made; a slot reserved and then a second;
both committed, or both given back and both files put; a reserve
that fails gives a first slot back and puts both. `pr` is the call's
result, 0 exactly when both slots are held for the second half,
which names them, the files and the table by the record the first
half kept. -/
def opB (p : Bool) (acq rel : Stmt) : Stmt := seqs [
  .assign "fdt" (v "tab"),
  .ite (.eq (v "fdt") NONE) (.assign "pr" errEPERM)
    (seqs [.choose "fl" (.lit 2),
           .ite (.eq (v "fl") (.lit 0)) (.assign "pr" errEINVAL)
             (seqs [.call "pr = pipe_create(&fa, &fb)" makeTwo,
                    .ite (okC "pr") (reservesB p acq rel) .skip])]),
  .ite (okC "pr")
    (seqs [.choose "go" (.lit 2),
           .ite (.ne (v "go") (.lit 0)) (abortB p acq rel) (commitB p acq rel)])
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
def roundHead (p : Bool) (acq rel : Stmt) : Stmt :=
  seqs [
    .choose "op" (.lit 13),
    opChain 0 [
      -- 0: make a table
      .ite (.eq (v "tab") (.lit 0)) (.seq (.call "nt = fdtable_new()" (newBody fdSmall)) (.assign "tab" (v "nt"))) .skip,
      -- 1: copy it, offering the copy
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "src" (v "tab"),
               .call "nt = fdtable_copy(src)" (copy p acq rel),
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
                        .call "r = fd_install(fdt, f, cloexec, minfd)" (install p acq rel),
                        .ite (.lt (v "r") fdMax) .skip (.assign "pf" (v "f"))])
                 .skip])
        .skip,
      -- 6: look one up, and drop it
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "fd" (.lit (FDMAX + 1)),
               .call "f = fd_lookup(fdt, fd)" (lookup p acq rel),
               .assign "pf" (v "f")])
        .skip,
      -- 7: close
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "fd" (.lit (FDMAX + 1)),
               .call "r = fd_close(fdt, fd)" (close p acq rel)])
        .skip,
      -- 8: dup2
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "oldfd" (.lit (FDMAX + 1)),
               .choose "newfd" (.lit (FDMAX + 1)),
               .choose "cloexec" (.lit 2),
               .call "r = fd_dup2(fdt, oldfd, newfd, cloexec)" (dup2 p acq rel)])
        .skip,
      -- 9: read a flag
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "fd" (.lit (FDMAX + 1)),
               .call "r = fd_get_cloexec(fdt, fd)" (getCl p acq rel)])
        .skip,
      -- 10: set a flag
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .choose "fd" (.lit (FDMAX + 1)),
               .choose "on" (.lit 2),
               .call "r = fd_set_cloexec(fdt, fd, on)" (setCl p acq rel)])
        .skip,
      -- 11: reserve a slot, perhaps a second, and of each in turn
      -- commit a file made to it or give it back
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .assign "rb" fdMax,
               .choose "minfd" (.lit (FDMAX + 1)),
               .call "r = fd_reserve(fdt, minfd)" (reserve p acq rel),
               .assign "ra" (v "r"),
               .ite (.lt (v "ra") fdMax)
                 (seqs [.choose "two" (.lit 2),
                        .ite (.ne (v "two") (.lit 0))
                          (seqs [.choose "minfd" (.lit (FDMAX + 1)),
                                 .call "r = fd_reserve(fdt, minfd)" (reserve p acq rel),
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
                                   .call "fd_commit(fdt, fd, f, cloexec)" (commit p acq rel)])
                            (.call "fd_unreserve(fdt, fd)" (unreserve p acq rel)),
                          .assign "ra" (v "rb"),
                          .assign "rb" fdMax])])
                 .skip])
        .skip,
      -- 12: exec's close
      .ite (.ne (v "tab") (.lit 0))
        (seqs [.assign "fdt" (v "tab"),
               .call "fdtable_close_exec(fdt)" (closeExec p acq rel)])
        .skip],
    -- the round's drops
    .ite (.ne (v "pt") (.lit 0))
      (seqs [.assign "fdt" (v "pt"), .call "fdtable_put(fdt)" (put p), .assign "pt" (.lit 0)])
      .skip,
    .ite (.ne (v "pf") (.lit 0))
      (seqs [.assign "f" (v "pf"), filePut "f", .assign "pf" (.lit 0)])
      .skip]

/-- The test's sixteenth operation: the size of the CPU's table read,
as select reads it (files/calls.c; the call layer's joined program,
files/calls_fdg.lean, has it at the same place). -/
def sizeOp (acq rel : Stmt) : Stmt :=
  .ite (.ne (v "tab") (.lit 0))
    (seqs [.assign "fdt" (v "tab"), .call "r = fd_size(fdt)" (size acq rel)])
    .skip

/-- The round's end: one of the two operations in the call layer's
shapes, the size's read, or none, by a second choice into `op` (13,
14, 15, or any other value). The read is last, so that every pc
before it is where it was without it (c26c). -/
def roundTail (p : Bool) (acq rel : Stmt) : Stmt :=
  .seq (.choose "op" (.lit 16))
    (.ite (.eq (v "op") (.lit 13)) (opA p acq rel)
      (.ite (.eq (v "op") (.lit 14)) (opB p acq rel)
        (.ite (.eq (v "op") (.lit 15)) (sizeOp acq rel) .skip)))

/-- What every CPU in the proof runs, forever: a round's first
thirteen operations and its drops (`roundHead`), then `roundTail`. -/
def test (p : Bool) (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (.seq (roundHead p acq rel) (roundTail p acq rel)))

/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test false absAcquire absRelease) 0
/-- The C's program over the lock's specification: the storages'
words where `progA` has the tables'. -/
def progP : List Instr := compile (test true absAcquire absRelease) 0


set_option maxRecDepth 40000 in
/-- The abstract program as a literal. -/
def progAL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 1251,   -- 2
      .choose "op" (.lit 13),   -- 3
      .br (.eq (.var "op") (.lit 0)) 39,   -- 4
      .br (.eq (.var "tab") (.lit 0)) 38,   -- 5
      .assign "nt" (.lit 0),   -- 6
      .choose "ns" (.lit 5),   -- 7
      .br (.ne (.var "ns") (.lit 0)) 21,   -- 8
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 9
      .br (.eq (.var "sk") (.lit 0)) 19,   -- 10
      .assign "j" (.lit 0),   -- 11
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 18,   -- 12
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 13
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 14
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 15
      .assign "j" (.add (.var "j") (.lit 1)),   -- 16
      .jmp 12,   -- 17
      .jmp 20,   -- 18
      .assign "ns" (.lit 0),   -- 19
      .jmp 21,   -- 20
      .br (.ne (.var "ns") (.lit 0)) 36,   -- 21
      .choose "nt" (.lit 4),   -- 22
      .br (.ne (.var "nt") (.lit 0)) 32,   -- 23
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 24
      .br (.eq (.var "ok") (.lit 0)) 30,   -- 25
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 26
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 27
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 28
      .jmp 31,   -- 29
      .assign "nt" (.lit 0),   -- 30
      .jmp 32,   -- 31
      .br (.eq (.var "nt") (.lit 0)) 35,   -- 32
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 33
      .jmp 35,   -- 34
      .jmp 36,   -- 35
      .assign "tab" (.var "nt"),   -- 36
      .jmp 38,   -- 37
      .jmp 698,   -- 38
      .br (.eq (.var "op") (.lit 1)) 140,   -- 39
      .br (.ne (.var "tab") (.lit 0)) 139,   -- 40
      .assign "src" (.var "tab"),   -- 41
      .assign "l" (.var "src"),   -- 42
      .assign "me" .cpu,   -- 43
      .load "self" (Ref.at "current" (.var "me")),   -- 44
      .br .tt 51,   -- 45
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 46
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 50,   -- 47
      .jmp 51,   -- 48
      .jmp 50,   -- 49
      .jmp 45,   -- 50
      .load "sl" (Ref.at "stor" (.var "src")),   -- 51
      .load "n" (Ref.at "cap" (.var "src")),   -- 52
      .br (.lt (.sym "FD_SMALL" 64) (.var "n")) 85,   -- 53
      .assign "nt" (.lit 0),   -- 54
      .choose "ns" (.lit 5),   -- 55
      .br (.ne (.var "ns") (.lit 0)) 69,   -- 56
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 57
      .br (.eq (.var "sk") (.lit 0)) 67,   -- 58
      .assign "j" (.lit 0),   -- 59
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 66,   -- 60
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 61
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 62
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 63
      .assign "j" (.add (.var "j") (.lit 1)),   -- 64
      .jmp 60,   -- 65
      .jmp 68,   -- 66
      .assign "ns" (.lit 0),   -- 67
      .jmp 69,   -- 68
      .br (.ne (.var "ns") (.lit 0)) 84,   -- 69
      .choose "nt" (.lit 4),   -- 70
      .br (.ne (.var "nt") (.lit 0)) 80,   -- 71
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 72
      .br (.eq (.var "ok") (.lit 0)) 78,   -- 73
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_MAX" 1024),   -- 74
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 75
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 76
      .jmp 79,   -- 77
      .assign "nt" (.lit 0),   -- 78
      .jmp 80,   -- 79
      .br (.eq (.var "nt") (.lit 0)) 83,   -- 80
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 81
      .jmp 83,   -- 82
      .jmp 84,   -- 83
      .jmp 115,   -- 84
      .assign "nt" (.lit 0),   -- 85
      .choose "ns" (.lit 5),   -- 86
      .br (.ne (.var "ns") (.lit 0)) 100,   -- 87
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 88
      .br (.eq (.var "sk") (.lit 0)) 98,   -- 89
      .assign "j" (.lit 0),   -- 90
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 97,   -- 91
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 92
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 93
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 94
      .assign "j" (.add (.var "j") (.lit 1)),   -- 95
      .jmp 91,   -- 96
      .jmp 99,   -- 97
      .assign "ns" (.lit 0),   -- 98
      .jmp 100,   -- 99
      .br (.ne (.var "ns") (.lit 0)) 115,   -- 100
      .choose "nt" (.lit 4),   -- 101
      .br (.ne (.var "nt") (.lit 0)) 111,   -- 102
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 103
      .br (.eq (.var "ok") (.lit 0)) 109,   -- 104
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 105
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 106
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 107
      .jmp 110,   -- 108
      .assign "nt" (.lit 0),   -- 109
      .jmp 111,   -- 110
      .br (.eq (.var "nt") (.lit 0)) 114,   -- 111
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 112
      .jmp 114,   -- 113
      .jmp 115,   -- 114
      .br (.eq (.var "nt") (.sym "NULL" 0)) 119,   -- 115
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 116
      .jmp 132,   -- 117
      .jmp 119,   -- 118
      .load "nsl" (Ref.at "stor" (.var "nt")),   -- 119
      .assign "i" (.lit 0),   -- 120
      .br (.lt (.var "i") (.var "n")) 131,   -- 121
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 122
      .br (.ne (.var "f") (.sym "NULL" 0)) 127,   -- 123
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 124
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 125
      .jmp 127,   -- 126
      .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 127
      .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "e"),   -- 128
      .assign "i" (.add (.var "i") (.lit 1)),   -- 129
      .jmp 121,   -- 130
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 131
      .br (.ne (.var "nt") (.lit 0)) 138,   -- 132
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 133
      .br (.ne (.var "bx") (.lit 0)) 137,   -- 134
      .assign "pt" (.var "nt"),   -- 135
      .jmp 137,   -- 136
      .jmp 138,   -- 137
      .jmp 139,   -- 138
      .jmp 698,   -- 139
      .br (.eq (.var "op") (.lit 2)) 150,   -- 140
      .br (.ne (.var "tab") (.lit 0)) 149,   -- 141
      .assign "fdt" (.var "tab"),   -- 142
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 143
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 144
      .br (.ne (.var "bx") (.lit 0)) 148,   -- 145
      .assign "pt" (.var "tab"),   -- 146
      .jmp 148,   -- 147
      .jmp 149,   -- 148
      .jmp 698,   -- 149
      .br (.eq (.var "op") (.lit 3)) 155,   -- 150
      .br (.eq (.var "tab") (.lit 0)) 154,   -- 151
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 152
      .jmp 154,   -- 153
      .jmp 698,   -- 154
      .br (.eq (.var "op") (.lit 4)) 161,   -- 155
      .br (.ne (.var "tab") (.lit 0)) 160,   -- 156
      .assign "pt" (.var "tab"),   -- 157
      .assign "tab" (.lit 0),   -- 158
      .jmp 160,   -- 159
      .jmp 698,   -- 160
      .br (.eq (.var "op") (.lit 5)) 247,   -- 161
      .br (.ne (.var "tab") (.lit 0)) 246,   -- 162
      .choose "nf" (.lit 3),   -- 163
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 164
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 165
      .br (.eq (.var "ok") (.lit 0)) 245,   -- 166
      .assign "fdt" (.var "tab"),   -- 167
      .assign "f" (.var "nf"),   -- 168
      .choose "cloexec" (.lit 2),   -- 169
      .choose "minfd" (.lit 1025),   -- 170
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 171
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 240,   -- 172
      .assign "l" (.var "fdt"),   -- 173
      .assign "me" .cpu,   -- 174
      .load "self" (Ref.at "current" (.var "me")),   -- 175
      .br .tt 182,   -- 176
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 177
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 181,   -- 178
      .jmp 182,   -- 179
      .jmp 181,   -- 180
      .jmp 176,   -- 181
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 182
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 183
      .assign "i" (.var "minfd"),   -- 184
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 238,   -- 185
      .br (.lt (.var "i") (.var "n")) 198,   -- 186
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 187
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 188
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 196,   -- 189
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 190
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 191
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 192
      .assign "r" (.var "i"),   -- 193
      .jmp 241,   -- 194
      .jmp 196,   -- 195
      .assign "i" (.add (.var "i") (.lit 1)),   -- 196
      .jmp 237,   -- 197
      .assign "gr" (.lit 0),   -- 198
      .choose "ns" (.lit 5),   -- 199
      .br (.ne (.var "ns") (.lit 0)) 213,   -- 200
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 201
      .br (.eq (.var "sk") (.lit 0)) 211,   -- 202
      .assign "j" (.lit 0),   -- 203
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 210,   -- 204
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 205
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 206
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 207
      .assign "j" (.add (.var "j") (.lit 1)),   -- 208
      .jmp 204,   -- 209
      .jmp 212,   -- 210
      .assign "ns" (.lit 0),   -- 211
      .jmp 213,   -- 212
      .br (.ne (.var "ns") (.sym "NULL" 0)) 230,   -- 213
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 214
      .assign "j" (.lit 0),   -- 215
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 225,   -- 216
      .load "gf" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 217
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 218
      .load "ge" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 219
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 220
      .load "gv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 221
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 222
      .assign "j" (.add (.var "j") (.lit 1)),   -- 223
      .jmp 216,   -- 224
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 225
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 226
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 227
      .assign "gr" (.lit 1),   -- 228
      .jmp 230,   -- 229
      .br (.eq (.var "gr") (.lit 0)) 235,   -- 230
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 231
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 232
      .jmp 241,   -- 233
      .jmp 235,   -- 234
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 235
      .assign "n" (.sym "FD_MAX" 1024),   -- 236
      .jmp 185,   -- 237
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 238
      .jmp 241,   -- 239
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 240
      .br (.lt (.var "r") (.sym "FD_MAX" 1024)) 243,   -- 241
      .jmp 244,   -- 242
      .assign "pf" (.var "f"),   -- 243
      .jmp 245,   -- 244
      .jmp 246,   -- 245
      .jmp 698,   -- 246
      .br (.eq (.var "op") (.lit 6)) 275,   -- 247
      .br (.ne (.var "tab") (.lit 0)) 274,   -- 248
      .assign "fdt" (.var "tab"),   -- 249
      .choose "fd" (.lit 1025),   -- 250
      .assign "f" (.sym "NULL" 0),   -- 251
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 272,   -- 252
      .assign "l" (.var "fdt"),   -- 253
      .assign "me" .cpu,   -- 254
      .load "self" (Ref.at "current" (.var "me")),   -- 255
      .br .tt 262,   -- 256
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 257
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 261,   -- 258
      .jmp 262,   -- 259
      .jmp 261,   -- 260
      .jmp 256,   -- 261
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 262
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 263
      .br (.lt (.var "fd") (.var "n")) 270,   -- 264
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 265
      .br (.ne (.var "f") (.sym "NULL" 0)) 269,   -- 266
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 267
      .jmp 269,   -- 268
      .jmp 270,   -- 269
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 270
      .jmp 272,   -- 271
      .assign "pf" (.var "f"),   -- 272
      .jmp 274,   -- 273
      .jmp 698,   -- 274
      .br (.eq (.var "op") (.lit 7)) 311,   -- 275
      .br (.ne (.var "tab") (.lit 0)) 310,   -- 276
      .assign "fdt" (.var "tab"),   -- 277
      .choose "fd" (.lit 1025),   -- 278
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 279
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 309,   -- 280
      .assign "l" (.var "fdt"),   -- 281
      .assign "me" .cpu,   -- 282
      .load "self" (Ref.at "current" (.var "me")),   -- 283
      .br .tt 290,   -- 284
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 285
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 289,   -- 286
      .jmp 290,   -- 287
      .jmp 289,   -- 288
      .jmp 284,   -- 289
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 290
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 291
      .br (.lt (.var "fd") (.var "n")) 297,   -- 292
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 293
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 294
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 295
      .jmp 298,   -- 296
      .assign "f" (.sym "NULL" 0),   -- 297
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 298
      .br (.ne (.var "f") (.sym "NULL" 0)) 308,   -- 299
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 300
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 301
      .br (.ne (.var "sn") (.var "ov")) 306,   -- 302
      .assign "ov" (.var "sn"),   -- 303
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 304
      .jmp 302,   -- 305
      .assign "r" (.lit 0),   -- 306
      .jmp 308,   -- 307
      .jmp 309,   -- 308
      .jmp 310,   -- 309
      .jmp 698,   -- 310
      .br (.eq (.var "op") (.lit 8)) 405,   -- 311
      .br (.ne (.var "tab") (.lit 0)) 404,   -- 312
      .assign "fdt" (.var "tab"),   -- 313
      .choose "oldfd" (.lit 1025),   -- 314
      .choose "newfd" (.lit 1025),   -- 315
      .choose "cloexec" (.lit 2),   -- 316
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 317
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 403,   -- 318
      .assign "l" (.var "fdt"),   -- 319
      .assign "me" .cpu,   -- 320
      .load "self" (Ref.at "current" (.var "me")),   -- 321
      .br .tt 328,   -- 322
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 323
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 327,   -- 324
      .jmp 328,   -- 325
      .jmp 327,   -- 326
      .jmp 322,   -- 327
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 328
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 329
      .br (.lt (.var "oldfd") (.var "n")) 333,   -- 330
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 331
      .jmp 334,   -- 332
      .assign "f" (.sym "NULL" 0),   -- 333
      .br (.eq (.var "f") (.sym "NULL" 0)) 338,   -- 334
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 335
      .jmp 403,   -- 336
      .jmp 338,   -- 337
      .br (.lt (.var "newfd") (.var "n")) 340,   -- 338
      .jmp 379,   -- 339
      .assign "gr" (.lit 0),   -- 340
      .choose "ns" (.lit 5),   -- 341
      .br (.ne (.var "ns") (.lit 0)) 355,   -- 342
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 343
      .br (.eq (.var "sk") (.lit 0)) 353,   -- 344
      .assign "j" (.lit 0),   -- 345
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 352,   -- 346
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 347
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 348
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 349
      .assign "j" (.add (.var "j") (.lit 1)),   -- 350
      .jmp 346,   -- 351
      .jmp 354,   -- 352
      .assign "ns" (.lit 0),   -- 353
      .jmp 355,   -- 354
      .br (.ne (.var "ns") (.sym "NULL" 0)) 372,   -- 355
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 356
      .assign "j" (.lit 0),   -- 357
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 367,   -- 358
      .load "gf" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 359
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 360
      .load "ge" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 361
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 362
      .load "gv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 363
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 364
      .assign "j" (.add (.var "j") (.lit 1)),   -- 365
      .jmp 358,   -- 366
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 367
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 368
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 369
      .assign "gr" (.lit 1),   -- 370
      .jmp 372,   -- 371
      .br (.eq (.var "gr") (.lit 0)) 377,   -- 372
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 373
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 374
      .jmp 403,   -- 375
      .jmp 377,   -- 376
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 377
      .assign "n" (.sym "FD_MAX" 1024),   -- 378
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 379
      .br (.ne (.var "rv") (.lit 0)) 385,   -- 380
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 381
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 382
      .jmp 403,   -- 383
      .jmp 385,   -- 384
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 385
      .br (.ne (.var "of") (.var "f")) 390,   -- 386
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 387
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 388
      .jmp 391,   -- 389
      .assign "of" (.sym "NULL" 0),   -- 390
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 391
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 392
      .br (.ne (.var "of") (.sym "NULL" 0)) 401,   -- 393
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 394
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 395
      .br (.ne (.var "sn") (.var "ov")) 400,   -- 396
      .assign "ov" (.var "sn"),   -- 397
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 398
      .jmp 396,   -- 399
      .jmp 401,   -- 400
      .assign "r" (.var "newfd"),   -- 401
      .jmp 403,   -- 402
      .jmp 404,   -- 403
      .jmp 698,   -- 404
      .br (.eq (.var "op") (.lit 9)) 432,   -- 405
      .br (.ne (.var "tab") (.lit 0)) 431,   -- 406
      .assign "fdt" (.var "tab"),   -- 407
      .choose "fd" (.lit 1025),   -- 408
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 409
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 430,   -- 410
      .assign "l" (.var "fdt"),   -- 411
      .assign "me" .cpu,   -- 412
      .load "self" (Ref.at "current" (.var "me")),   -- 413
      .br .tt 420,   -- 414
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 415
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 419,   -- 416
      .jmp 420,   -- 417
      .jmp 419,   -- 418
      .jmp 414,   -- 419
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 420
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 421
      .br (.lt (.var "fd") (.var "n")) 428,   -- 422
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 423
      .br (.ne (.var "f") (.sym "NULL" 0)) 427,   -- 424
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 425
      .jmp 427,   -- 426
      .jmp 428,   -- 427
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 428
      .jmp 430,   -- 429
      .jmp 431,   -- 430
      .jmp 698,   -- 431
      .br (.eq (.var "op") (.lit 10)) 461,   -- 432
      .br (.ne (.var "tab") (.lit 0)) 460,   -- 433
      .assign "fdt" (.var "tab"),   -- 434
      .choose "fd" (.lit 1025),   -- 435
      .choose "on" (.lit 2),   -- 436
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 437
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 459,   -- 438
      .assign "l" (.var "fdt"),   -- 439
      .assign "me" .cpu,   -- 440
      .load "self" (Ref.at "current" (.var "me")),   -- 441
      .br .tt 448,   -- 442
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 443
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 447,   -- 444
      .jmp 448,   -- 445
      .jmp 447,   -- 446
      .jmp 442,   -- 447
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 448
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 449
      .br (.lt (.var "fd") (.var "n")) 457,   -- 450
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 451
      .br (.ne (.var "f") (.sym "NULL" 0)) 456,   -- 452
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 453
      .assign "r" (.lit 0),   -- 454
      .jmp 456,   -- 455
      .jmp 457,   -- 456
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 457
      .jmp 459,   -- 458
      .jmp 460,   -- 459
      .jmp 698,   -- 460
      .br (.eq (.var "op") (.lit 11)) 658,   -- 461
      .br (.ne (.var "tab") (.lit 0)) 657,   -- 462
      .assign "fdt" (.var "tab"),   -- 463
      .assign "rb" (.sym "FD_MAX" 1024),   -- 464
      .choose "minfd" (.lit 1025),   -- 465
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 466
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 534,   -- 467
      .assign "l" (.var "fdt"),   -- 468
      .assign "me" .cpu,   -- 469
      .load "self" (Ref.at "current" (.var "me")),   -- 470
      .br .tt 477,   -- 471
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 472
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 476,   -- 473
      .jmp 477,   -- 474
      .jmp 476,   -- 475
      .jmp 471,   -- 476
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 477
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 478
      .assign "i" (.var "minfd"),   -- 479
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 532,   -- 480
      .br (.lt (.var "i") (.var "n")) 492,   -- 481
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 482
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 483
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 490,   -- 484
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 485
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 486
      .assign "r" (.var "i"),   -- 487
      .jmp 535,   -- 488
      .jmp 490,   -- 489
      .assign "i" (.add (.var "i") (.lit 1)),   -- 490
      .jmp 531,   -- 491
      .assign "gr" (.lit 0),   -- 492
      .choose "ns" (.lit 5),   -- 493
      .br (.ne (.var "ns") (.lit 0)) 507,   -- 494
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 495
      .br (.eq (.var "sk") (.lit 0)) 505,   -- 496
      .assign "j" (.lit 0),   -- 497
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 504,   -- 498
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 499
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 500
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 501
      .assign "j" (.add (.var "j") (.lit 1)),   -- 502
      .jmp 498,   -- 503
      .jmp 506,   -- 504
      .assign "ns" (.lit 0),   -- 505
      .jmp 507,   -- 506
      .br (.ne (.var "ns") (.sym "NULL" 0)) 524,   -- 507
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 508
      .assign "j" (.lit 0),   -- 509
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 519,   -- 510
      .load "gf" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 511
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 512
      .load "ge" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 513
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 514
      .load "gv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 515
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 516
      .assign "j" (.add (.var "j") (.lit 1)),   -- 517
      .jmp 510,   -- 518
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 519
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 520
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 521
      .assign "gr" (.lit 1),   -- 522
      .jmp 524,   -- 523
      .br (.eq (.var "gr") (.lit 0)) 529,   -- 524
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 525
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 526
      .jmp 535,   -- 527
      .jmp 529,   -- 528
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 529
      .assign "n" (.sym "FD_MAX" 1024),   -- 530
      .jmp 480,   -- 531
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 532
      .jmp 535,   -- 533
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 534
      .assign "ra" (.var "r"),   -- 535
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 656,   -- 536
      .choose "two" (.lit 2),   -- 537
      .br (.ne (.var "two") (.lit 0)) 611,   -- 538
      .choose "minfd" (.lit 1025),   -- 539
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 540
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 608,   -- 541
      .assign "l" (.var "fdt"),   -- 542
      .assign "me" .cpu,   -- 543
      .load "self" (Ref.at "current" (.var "me")),   -- 544
      .br .tt 551,   -- 545
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 546
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 550,   -- 547
      .jmp 551,   -- 548
      .jmp 550,   -- 549
      .jmp 545,   -- 550
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 551
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 552
      .assign "i" (.var "minfd"),   -- 553
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 606,   -- 554
      .br (.lt (.var "i") (.var "n")) 566,   -- 555
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 556
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 557
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 564,   -- 558
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 559
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 560
      .assign "r" (.var "i"),   -- 561
      .jmp 609,   -- 562
      .jmp 564,   -- 563
      .assign "i" (.add (.var "i") (.lit 1)),   -- 564
      .jmp 605,   -- 565
      .assign "gr" (.lit 0),   -- 566
      .choose "ns" (.lit 5),   -- 567
      .br (.ne (.var "ns") (.lit 0)) 581,   -- 568
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 569
      .br (.eq (.var "sk") (.lit 0)) 579,   -- 570
      .assign "j" (.lit 0),   -- 571
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 578,   -- 572
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 573
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 574
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 575
      .assign "j" (.add (.var "j") (.lit 1)),   -- 576
      .jmp 572,   -- 577
      .jmp 580,   -- 578
      .assign "ns" (.lit 0),   -- 579
      .jmp 581,   -- 580
      .br (.ne (.var "ns") (.sym "NULL" 0)) 598,   -- 581
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 582
      .assign "j" (.lit 0),   -- 583
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 593,   -- 584
      .load "gf" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 585
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 586
      .load "ge" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 587
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 588
      .load "gv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 589
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 590
      .assign "j" (.add (.var "j") (.lit 1)),   -- 591
      .jmp 584,   -- 592
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 593
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 594
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 595
      .assign "gr" (.lit 1),   -- 596
      .jmp 598,   -- 597
      .br (.eq (.var "gr") (.lit 0)) 603,   -- 598
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 599
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 600
      .jmp 609,   -- 601
      .jmp 603,   -- 602
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 603
      .assign "n" (.sym "FD_MAX" 1024),   -- 604
      .jmp 554,   -- 605
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 606
      .jmp 609,   -- 607
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 608
      .assign "rb" (.var "r"),   -- 609
      .jmp 611,   -- 610
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 655,   -- 611
      .assign "fd" (.var "ra"),   -- 612
      .assign "f" (.sym "NULL" 0),   -- 613
      .choose "go" (.lit 2),   -- 614
      .br (.ne (.var "go") (.lit 0)) 623,   -- 615
      .choose "nf" (.lit 3),   -- 616
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 617
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 618
      .br (.eq (.var "ok") (.lit 0)) 622,   -- 619
      .assign "f" (.var "nf"),   -- 620
      .jmp 622,   -- 621
      .jmp 623,   -- 622
      .br (.ne (.var "f") (.sym "NULL" 0)) 640,   -- 623
      .choose "cloexec" (.lit 2),   -- 624
      .assign "l" (.var "fdt"),   -- 625
      .assign "me" .cpu,   -- 626
      .load "self" (Ref.at "current" (.var "me")),   -- 627
      .br .tt 634,   -- 628
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 629
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 633,   -- 630
      .jmp 634,   -- 631
      .jmp 633,   -- 632
      .jmp 628,   -- 633
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 634
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 635
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 636
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 637
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 638
      .jmp 652,   -- 639
      .assign "l" (.var "fdt"),   -- 640
      .assign "me" .cpu,   -- 641
      .load "self" (Ref.at "current" (.var "me")),   -- 642
      .br .tt 649,   -- 643
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 644
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 648,   -- 645
      .jmp 649,   -- 646
      .jmp 648,   -- 647
      .jmp 643,   -- 648
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 649
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 650
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 651
      .assign "ra" (.var "rb"),   -- 652
      .assign "rb" (.sym "FD_MAX" 1024),   -- 653
      .jmp 611,   -- 654
      .jmp 656,   -- 655
      .jmp 657,   -- 656
      .jmp 698,   -- 657
      .br (.ne (.var "tab") (.lit 0)) 698,   -- 658
      .assign "fdt" (.var "tab"),   -- 659
      .assign "i" (.lit 0),   -- 660
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 697,   -- 661
      .assign "l" (.var "fdt"),   -- 662
      .assign "me" .cpu,   -- 663
      .load "self" (Ref.at "current" (.var "me")),   -- 664
      .br .tt 671,   -- 665
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 666
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 670,   -- 667
      .jmp 671,   -- 668
      .jmp 670,   -- 669
      .jmp 665,   -- 670
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 671
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 672
      .assign "f" (.sym "NULL" 0),   -- 673
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "f") (.sym "NULL" 0))) 684,   -- 674
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 675
      .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 676
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 682,   -- 677
      .assign "f" (.var "s"),   -- 678
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 679
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 680
      .jmp 682,   -- 681
      .assign "i" (.add (.var "i") (.lit 1)),   -- 682
      .jmp 674,   -- 683
      .br (.lt (.var "i") (.var "n")) 686,   -- 684
      .jmp 687,   -- 685
      .assign "i" (.sym "FD_MAX" 1024),   -- 686
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 687
      .br (.ne (.var "f") (.sym "NULL" 0)) 696,   -- 688
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 689
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 690
      .br (.ne (.var "sn") (.var "ov")) 695,   -- 691
      .assign "ov" (.var "sn"),   -- 692
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 693
      .jmp 691,   -- 694
      .jmp 696,   -- 695
      .jmp 661,   -- 696
      .jmp 698,   -- 697
      .br (.ne (.var "pt") (.lit 0)) 731,   -- 698
      .assign "fdt" (.var "pt"),   -- 699
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 700
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 701
      .br (.ne (.var "sn") (.var "ov")) 706,   -- 702
      .assign "ov" (.var "sn"),   -- 703
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 704
      .jmp 702,   -- 705
      .br (.ne (.var "ov") (.lit 1)) 709,   -- 706
      .jmp 729,   -- 707
      .jmp 709,   -- 708
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 709
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 710
      .assign "i" (.lit 0),   -- 711
      .br (.lt (.var "i") (.var "n")) 726,   -- 712
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 713
      .br (.ne (.var "f") (.sym "NULL" 0)) 723,   -- 714
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 715
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 716
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 717
      .br (.ne (.var "sn") (.var "ov")) 722,   -- 718
      .assign "ov" (.var "sn"),   -- 719
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 720
      .jmp 718,   -- 721
      .jmp 723,   -- 722
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 723
      .assign "i" (.add (.var "i") (.lit 1)),   -- 724
      .jmp 712,   -- 725
      .store (Ref.at "stor" (.var "fdt")) (.lit 0),   -- 726
      .xchg "_" (Ref.at "slive" (.var "sl")) (.lit 0),   -- 727
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 728
      .assign "pt" (.lit 0),   -- 729
      .jmp 731,   -- 730
      .br (.ne (.var "pf") (.lit 0)) 741,   -- 731
      .assign "f" (.var "pf"),   -- 732
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 733
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 734
      .br (.ne (.var "sn") (.var "ov")) 739,   -- 735
      .assign "ov" (.var "sn"),   -- 736
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 737
      .jmp 735,   -- 738
      .assign "pf" (.lit 0),   -- 739
      .jmp 741,   -- 740
      .choose "op" (.lit 16),   -- 741
      .br (.eq (.var "op") (.lit 13)) 922,   -- 742
      .choose "fd" (.lit 1025),   -- 743
      .choose "cloexec" (.lit 2),   -- 744
      .choose "minfd" (.lit 1025),   -- 745
      .choose "on" (.lit 2),   -- 746
      .choose "cmd" (.lit 1031),   -- 747
      .assign "fdt" (.var "tab"),   -- 748
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 751,   -- 749
      .jmp 921,   -- 750
      .assign "f" (.sym "NULL" 0),   -- 751
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 772,   -- 752
      .assign "l" (.var "fdt"),   -- 753
      .assign "me" .cpu,   -- 754
      .load "self" (Ref.at "current" (.var "me")),   -- 755
      .br .tt 762,   -- 756
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 757
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 761,   -- 758
      .jmp 762,   -- 759
      .jmp 761,   -- 760
      .jmp 756,   -- 761
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 762
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 763
      .br (.lt (.var "fd") (.var "n")) 770,   -- 764
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 765
      .br (.ne (.var "f") (.sym "NULL" 0)) 769,   -- 766
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 767
      .jmp 769,   -- 768
      .jmp 770,   -- 769
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 770
      .jmp 772,   -- 771
      .assign "hf" (.var "f"),   -- 772
      .br (.eq (.var "hf") (.sym "NULL" 0)) 775,   -- 773
      .jmp 921,   -- 774
      .choose "rf" (.lit 2),   -- 775
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 784,   -- 776
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 777
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 778
      .br (.ne (.var "sn") (.var "ov")) 783,   -- 779
      .assign "ov" (.var "sn"),   -- 780
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 781
      .jmp 779,   -- 782
      .jmp 921,   -- 783
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 864,   -- 784
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 785
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 854,   -- 786
      .assign "l" (.var "fdt"),   -- 787
      .assign "me" .cpu,   -- 788
      .load "self" (Ref.at "current" (.var "me")),   -- 789
      .br .tt 796,   -- 790
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 791
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 795,   -- 792
      .jmp 796,   -- 793
      .jmp 795,   -- 794
      .jmp 790,   -- 795
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 796
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 797
      .assign "i" (.var "minfd"),   -- 798
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 852,   -- 799
      .br (.lt (.var "i") (.var "n")) 812,   -- 800
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 801
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 802
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 810,   -- 803
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 804
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 805
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 806
      .assign "r" (.var "i"),   -- 807
      .jmp 855,   -- 808
      .jmp 810,   -- 809
      .assign "i" (.add (.var "i") (.lit 1)),   -- 810
      .jmp 851,   -- 811
      .assign "gr" (.lit 0),   -- 812
      .choose "ns" (.lit 5),   -- 813
      .br (.ne (.var "ns") (.lit 0)) 827,   -- 814
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 815
      .br (.eq (.var "sk") (.lit 0)) 825,   -- 816
      .assign "j" (.lit 0),   -- 817
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 824,   -- 818
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 819
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 820
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 821
      .assign "j" (.add (.var "j") (.lit 1)),   -- 822
      .jmp 818,   -- 823
      .jmp 826,   -- 824
      .assign "ns" (.lit 0),   -- 825
      .jmp 827,   -- 826
      .br (.ne (.var "ns") (.sym "NULL" 0)) 844,   -- 827
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 828
      .assign "j" (.lit 0),   -- 829
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 839,   -- 830
      .load "gf" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 831
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 832
      .load "ge" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 833
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 834
      .load "gv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 835
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 836
      .assign "j" (.add (.var "j") (.lit 1)),   -- 837
      .jmp 830,   -- 838
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 839
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 840
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 841
      .assign "gr" (.lit 1),   -- 842
      .jmp 844,   -- 843
      .br (.eq (.var "gr") (.lit 0)) 849,   -- 844
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 845
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 846
      .jmp 855,   -- 847
      .jmp 849,   -- 848
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 849
      .assign "n" (.sym "FD_MAX" 1024),   -- 850
      .jmp 799,   -- 851
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 852
      .jmp 855,   -- 853
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 854
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "r")) 863,   -- 855
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 856
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 857
      .br (.ne (.var "sn") (.var "ov")) 862,   -- 858
      .assign "ov" (.var "sn"),   -- 859
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 860
      .jmp 858,   -- 861
      .jmp 863,   -- 862
      .jmp 921,   -- 863
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 887,   -- 864
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 865
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 886,   -- 866
      .assign "l" (.var "fdt"),   -- 867
      .assign "me" .cpu,   -- 868
      .load "self" (Ref.at "current" (.var "me")),   -- 869
      .br .tt 876,   -- 870
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 871
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 875,   -- 872
      .jmp 876,   -- 873
      .jmp 875,   -- 874
      .jmp 870,   -- 875
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 876
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 877
      .br (.lt (.var "fd") (.var "n")) 884,   -- 878
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 879
      .br (.ne (.var "f") (.sym "NULL" 0)) 883,   -- 880
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 881
      .jmp 883,   -- 882
      .jmp 884,   -- 883
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 884
      .jmp 886,   -- 885
      .jmp 915,   -- 886
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 911,   -- 887
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 888
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 910,   -- 889
      .assign "l" (.var "fdt"),   -- 890
      .assign "me" .cpu,   -- 891
      .load "self" (Ref.at "current" (.var "me")),   -- 892
      .br .tt 899,   -- 893
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 894
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 898,   -- 895
      .jmp 899,   -- 896
      .jmp 898,   -- 897
      .jmp 893,   -- 898
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 899
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 900
      .br (.lt (.var "fd") (.var "n")) 908,   -- 901
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 902
      .br (.ne (.var "f") (.sym "NULL" 0)) 907,   -- 903
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 904
      .assign "r" (.lit 0),   -- 905
      .jmp 907,   -- 906
      .jmp 908,   -- 907
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 908
      .jmp 910,   -- 909
      .jmp 915,   -- 910
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 913,   -- 911
      .jmp 915,   -- 912
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 915,   -- 913
      .jmp 915,   -- 914
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 915
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 916
      .br (.ne (.var "sn") (.var "ov")) 921,   -- 917
      .assign "ov" (.var "sn"),   -- 918
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 919
      .jmp 917,   -- 920
      .jmp 1250,   -- 921
      .br (.eq (.var "op") (.lit 14)) 1234,   -- 922
      .assign "fdt" (.var "tab"),   -- 923
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 927,   -- 924
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 925
      .jmp 1145,   -- 926
      .choose "fl" (.lit 2),   -- 927
      .br (.eq (.var "fl") (.lit 0)) 931,   -- 928
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 929
      .jmp 1145,   -- 930
      .choose "nf" (.lit 3),   -- 931
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 932
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 933
      .br (.eq (.var "ok") (.lit 0)) 951,   -- 934
      .assign "fa" (.var "nf"),   -- 935
      .choose "nf" (.lit 3),   -- 936
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 937
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 938
      .br (.eq (.var "ok") (.lit 0)) 943,   -- 939
      .assign "fb" (.var "nf"),   -- 940
      .assign "pr" (.lit 0),   -- 941
      .jmp 950,   -- 942
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 943
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 944
      .br (.ne (.var "sn") (.var "ov")) 949,   -- 945
      .assign "ov" (.var "sn"),   -- 946
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 947
      .jmp 945,   -- 948
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 949
      .jmp 952,   -- 950
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 951
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1145,   -- 952
      .assign "minfd" (.lit 0),   -- 953
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 954
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1022,   -- 955
      .assign "l" (.var "fdt"),   -- 956
      .assign "me" .cpu,   -- 957
      .load "self" (Ref.at "current" (.var "me")),   -- 958
      .br .tt 965,   -- 959
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 960
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 964,   -- 961
      .jmp 965,   -- 962
      .jmp 964,   -- 963
      .jmp 959,   -- 964
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 965
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 966
      .assign "i" (.var "minfd"),   -- 967
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1020,   -- 968
      .br (.lt (.var "i") (.var "n")) 980,   -- 969
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 970
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 971
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 978,   -- 972
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 973
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 974
      .assign "r" (.var "i"),   -- 975
      .jmp 1023,   -- 976
      .jmp 978,   -- 977
      .assign "i" (.add (.var "i") (.lit 1)),   -- 978
      .jmp 1019,   -- 979
      .assign "gr" (.lit 0),   -- 980
      .choose "ns" (.lit 5),   -- 981
      .br (.ne (.var "ns") (.lit 0)) 995,   -- 982
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 983
      .br (.eq (.var "sk") (.lit 0)) 993,   -- 984
      .assign "j" (.lit 0),   -- 985
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 992,   -- 986
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 987
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 988
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 989
      .assign "j" (.add (.var "j") (.lit 1)),   -- 990
      .jmp 986,   -- 991
      .jmp 994,   -- 992
      .assign "ns" (.lit 0),   -- 993
      .jmp 995,   -- 994
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1012,   -- 995
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 996
      .assign "j" (.lit 0),   -- 997
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1007,   -- 998
      .load "gf" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 999
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1000
      .load "ge" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1001
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1002
      .load "gv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1003
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1004
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1005
      .jmp 998,   -- 1006
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1007
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1008
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1009
      .assign "gr" (.lit 1),   -- 1010
      .jmp 1012,   -- 1011
      .br (.eq (.var "gr") (.lit 0)) 1017,   -- 1012
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1013
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1014
      .jmp 1023,   -- 1015
      .jmp 1017,   -- 1016
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1017
      .assign "n" (.sym "FD_MAX" 1024),   -- 1018
      .jmp 968,   -- 1019
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1020
      .jmp 1023,   -- 1021
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1022
      .assign "ra" (.var "r"),   -- 1023
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 1131,   -- 1024
      .assign "minfd" (.lit 0),   -- 1025
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1026
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1094,   -- 1027
      .assign "l" (.var "fdt"),   -- 1028
      .assign "me" .cpu,   -- 1029
      .load "self" (Ref.at "current" (.var "me")),   -- 1030
      .br .tt 1037,   -- 1031
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1032
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1036,   -- 1033
      .jmp 1037,   -- 1034
      .jmp 1036,   -- 1035
      .jmp 1031,   -- 1036
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1037
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1038
      .assign "i" (.var "minfd"),   -- 1039
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1092,   -- 1040
      .br (.lt (.var "i") (.var "n")) 1052,   -- 1041
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1042
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1043
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1050,   -- 1044
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1045
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1046
      .assign "r" (.var "i"),   -- 1047
      .jmp 1095,   -- 1048
      .jmp 1050,   -- 1049
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1050
      .jmp 1091,   -- 1051
      .assign "gr" (.lit 0),   -- 1052
      .choose "ns" (.lit 5),   -- 1053
      .br (.ne (.var "ns") (.lit 0)) 1067,   -- 1054
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1055
      .br (.eq (.var "sk") (.lit 0)) 1065,   -- 1056
      .assign "j" (.lit 0),   -- 1057
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1064,   -- 1058
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1059
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1060
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1061
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1062
      .jmp 1058,   -- 1063
      .jmp 1066,   -- 1064
      .assign "ns" (.lit 0),   -- 1065
      .jmp 1067,   -- 1066
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1084,   -- 1067
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1068
      .assign "j" (.lit 0),   -- 1069
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1079,   -- 1070
      .load "gf" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1071
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1072
      .load "ge" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1073
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1074
      .load "gv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1075
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1076
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1077
      .jmp 1070,   -- 1078
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1079
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1080
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1081
      .assign "gr" (.lit 1),   -- 1082
      .jmp 1084,   -- 1083
      .br (.eq (.var "gr") (.lit 0)) 1089,   -- 1084
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1085
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1086
      .jmp 1095,   -- 1087
      .jmp 1089,   -- 1088
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1089
      .assign "n" (.sym "FD_MAX" 1024),   -- 1090
      .jmp 1040,   -- 1091
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1092
      .jmp 1095,   -- 1093
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1094
      .assign "rb" (.var "r"),   -- 1095
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 1104,   -- 1096
      .assign "kT" (.var "fdt"),   -- 1097
      .assign "kA" (.var "ra"),   -- 1098
      .assign "kB" (.var "rb"),   -- 1099
      .assign "kRd" (.var "fa"),   -- 1100
      .assign "kWr" (.var "fb"),   -- 1101
      .assign "pr" (.lit 0),   -- 1102
      .jmp 1130,   -- 1103
      .assign "fd" (.var "ra"),   -- 1104
      .assign "l" (.var "fdt"),   -- 1105
      .assign "me" .cpu,   -- 1106
      .load "self" (Ref.at "current" (.var "me")),   -- 1107
      .br .tt 1114,   -- 1108
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1109
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1113,   -- 1110
      .jmp 1114,   -- 1111
      .jmp 1113,   -- 1112
      .jmp 1108,   -- 1113
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1114
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1115
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1116
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1117
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1118
      .br (.ne (.var "sn") (.var "ov")) 1123,   -- 1119
      .assign "ov" (.var "sn"),   -- 1120
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1121
      .jmp 1119,   -- 1122
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1123
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1124
      .br (.ne (.var "sn") (.var "ov")) 1129,   -- 1125
      .assign "ov" (.var "sn"),   -- 1126
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1127
      .jmp 1125,   -- 1128
      .assign "pr" (.var "rb"),   -- 1129
      .jmp 1144,   -- 1130
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1131
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1132
      .br (.ne (.var "sn") (.var "ov")) 1137,   -- 1133
      .assign "ov" (.var "sn"),   -- 1134
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1135
      .jmp 1133,   -- 1136
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1137
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1138
      .br (.ne (.var "sn") (.var "ov")) 1143,   -- 1139
      .assign "ov" (.var "sn"),   -- 1140
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1141
      .jmp 1139,   -- 1142
      .assign "pr" (.var "ra"),   -- 1143
      .jmp 1145,   -- 1144
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1233,   -- 1145
      .choose "go" (.lit 2),   -- 1146
      .br (.ne (.var "go") (.lit 0)) 1193,   -- 1147
      .assign "fdt" (.var "kT"),   -- 1148
      .assign "ra" (.var "kA"),   -- 1149
      .assign "rb" (.var "kB"),   -- 1150
      .assign "fa" (.var "kRd"),   -- 1151
      .assign "fb" (.var "kWr"),   -- 1152
      .assign "fd" (.var "ra"),   -- 1153
      .assign "l" (.var "fdt"),   -- 1154
      .assign "me" .cpu,   -- 1155
      .load "self" (Ref.at "current" (.var "me")),   -- 1156
      .br .tt 1163,   -- 1157
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1158
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1162,   -- 1159
      .jmp 1163,   -- 1160
      .jmp 1162,   -- 1161
      .jmp 1157,   -- 1162
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1163
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1164
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1165
      .assign "fd" (.var "rb"),   -- 1166
      .assign "l" (.var "fdt"),   -- 1167
      .assign "me" .cpu,   -- 1168
      .load "self" (Ref.at "current" (.var "me")),   -- 1169
      .br .tt 1176,   -- 1170
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1171
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1175,   -- 1172
      .jmp 1176,   -- 1173
      .jmp 1175,   -- 1174
      .jmp 1170,   -- 1175
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1176
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1177
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1178
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1179
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1180
      .br (.ne (.var "sn") (.var "ov")) 1185,   -- 1181
      .assign "ov" (.var "sn"),   -- 1182
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1183
      .jmp 1181,   -- 1184
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1185
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1186
      .br (.ne (.var "sn") (.var "ov")) 1191,   -- 1187
      .assign "ov" (.var "sn"),   -- 1188
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1189
      .jmp 1187,   -- 1190
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1191
      .jmp 1232,   -- 1192
      .assign "fdt" (.var "kT"),   -- 1193
      .assign "ra" (.var "kA"),   -- 1194
      .assign "rb" (.var "kB"),   -- 1195
      .assign "fa" (.var "kRd"),   -- 1196
      .assign "fb" (.var "kWr"),   -- 1197
      .assign "fd" (.var "ra"),   -- 1198
      .assign "f" (.var "fa"),   -- 1199
      .choose "cloexec" (.lit 2),   -- 1200
      .assign "l" (.var "fdt"),   -- 1201
      .assign "me" .cpu,   -- 1202
      .load "self" (Ref.at "current" (.var "me")),   -- 1203
      .br .tt 1210,   -- 1204
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1205
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1209,   -- 1206
      .jmp 1210,   -- 1207
      .jmp 1209,   -- 1208
      .jmp 1204,   -- 1209
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1210
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1211
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 1212
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 1213
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1214
      .assign "fd" (.var "rb"),   -- 1215
      .assign "f" (.var "fb"),   -- 1216
      .choose "cloexec" (.lit 2),   -- 1217
      .assign "l" (.var "fdt"),   -- 1218
      .assign "me" .cpu,   -- 1219
      .load "self" (Ref.at "current" (.var "me")),   -- 1220
      .br .tt 1227,   -- 1221
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1222
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1226,   -- 1223
      .jmp 1227,   -- 1224
      .jmp 1226,   -- 1225
      .jmp 1221,   -- 1226
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1227
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1228
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 1229
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 1230
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1231
      .jmp 1233,   -- 1232
      .jmp 1250,   -- 1233
      .br (.eq (.var "op") (.lit 15)) 1250,   -- 1234
      .br (.ne (.var "tab") (.lit 0)) 1249,   -- 1235
      .assign "fdt" (.var "tab"),   -- 1236
      .assign "l" (.var "fdt"),   -- 1237
      .assign "me" .cpu,   -- 1238
      .load "self" (Ref.at "current" (.var "me")),   -- 1239
      .br .tt 1246,   -- 1240
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1241
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1245,   -- 1242
      .jmp 1246,   -- 1243
      .jmp 1245,   -- 1244
      .jmp 1240,   -- 1245
      .load "r" (Ref.at "cap" (.var "fdt")),   -- 1246
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1247
      .jmp 1249,   -- 1248
      .jmp 1250,   -- 1249
      .jmp 2   -- 1250
    ] 

set_option maxRecDepth 40000 in
theorem progA_eq : progA = progAL := by
  decide

set_option maxRecDepth 40000 in
/-- The C's program over the lock's specification, as a literal: the
same instructions at the same places, a storage's word where `progAL`
has a table's. -/
def progPL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 1251,   -- 2
      .choose "op" (.lit 13),   -- 3
      .br (.eq (.var "op") (.lit 0)) 39,   -- 4
      .br (.eq (.var "tab") (.lit 0)) 38,   -- 5
      .assign "nt" (.lit 0),   -- 6
      .choose "ns" (.lit 5),   -- 7
      .br (.ne (.var "ns") (.lit 0)) 21,   -- 8
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 9
      .br (.eq (.var "sk") (.lit 0)) 19,   -- 10
      .assign "j" (.lit 0),   -- 11
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 18,   -- 12
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 13
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 14
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 15
      .assign "j" (.add (.var "j") (.lit 1)),   -- 16
      .jmp 12,   -- 17
      .jmp 20,   -- 18
      .assign "ns" (.lit 0),   -- 19
      .jmp 21,   -- 20
      .br (.ne (.var "ns") (.lit 0)) 36,   -- 21
      .choose "nt" (.lit 4),   -- 22
      .br (.ne (.var "nt") (.lit 0)) 32,   -- 23
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 24
      .br (.eq (.var "ok") (.lit 0)) 30,   -- 25
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 26
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 27
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 28
      .jmp 31,   -- 29
      .assign "nt" (.lit 0),   -- 30
      .jmp 32,   -- 31
      .br (.eq (.var "nt") (.lit 0)) 35,   -- 32
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 33
      .jmp 35,   -- 34
      .jmp 36,   -- 35
      .assign "tab" (.var "nt"),   -- 36
      .jmp 38,   -- 37
      .jmp 698,   -- 38
      .br (.eq (.var "op") (.lit 1)) 140,   -- 39
      .br (.ne (.var "tab") (.lit 0)) 139,   -- 40
      .assign "src" (.var "tab"),   -- 41
      .assign "l" (.var "src"),   -- 42
      .assign "me" .cpu,   -- 43
      .load "self" (Ref.at "current" (.var "me")),   -- 44
      .br .tt 51,   -- 45
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 46
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 50,   -- 47
      .jmp 51,   -- 48
      .jmp 50,   -- 49
      .jmp 45,   -- 50
      .load "sl" (Ref.at "stor" (.var "src")),   -- 51
      .load "n" (Ref.at "cap" (.var "src")),   -- 52
      .br (.lt (.sym "FD_SMALL" 64) (.var "n")) 85,   -- 53
      .assign "nt" (.lit 0),   -- 54
      .choose "ns" (.lit 5),   -- 55
      .br (.ne (.var "ns") (.lit 0)) 69,   -- 56
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 57
      .br (.eq (.var "sk") (.lit 0)) 67,   -- 58
      .assign "j" (.lit 0),   -- 59
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 66,   -- 60
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 61
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 62
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 63
      .assign "j" (.add (.var "j") (.lit 1)),   -- 64
      .jmp 60,   -- 65
      .jmp 68,   -- 66
      .assign "ns" (.lit 0),   -- 67
      .jmp 69,   -- 68
      .br (.ne (.var "ns") (.lit 0)) 84,   -- 69
      .choose "nt" (.lit 4),   -- 70
      .br (.ne (.var "nt") (.lit 0)) 80,   -- 71
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 72
      .br (.eq (.var "ok") (.lit 0)) 78,   -- 73
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_MAX" 1024),   -- 74
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 75
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 76
      .jmp 79,   -- 77
      .assign "nt" (.lit 0),   -- 78
      .jmp 80,   -- 79
      .br (.eq (.var "nt") (.lit 0)) 83,   -- 80
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 81
      .jmp 83,   -- 82
      .jmp 84,   -- 83
      .jmp 115,   -- 84
      .assign "nt" (.lit 0),   -- 85
      .choose "ns" (.lit 5),   -- 86
      .br (.ne (.var "ns") (.lit 0)) 100,   -- 87
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 88
      .br (.eq (.var "sk") (.lit 0)) 98,   -- 89
      .assign "j" (.lit 0),   -- 90
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 97,   -- 91
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 92
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 93
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 94
      .assign "j" (.add (.var "j") (.lit 1)),   -- 95
      .jmp 91,   -- 96
      .jmp 99,   -- 97
      .assign "ns" (.lit 0),   -- 98
      .jmp 100,   -- 99
      .br (.ne (.var "ns") (.lit 0)) 115,   -- 100
      .choose "nt" (.lit 4),   -- 101
      .br (.ne (.var "nt") (.lit 0)) 111,   -- 102
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 103
      .br (.eq (.var "ok") (.lit 0)) 109,   -- 104
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 105
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 106
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 107
      .jmp 110,   -- 108
      .assign "nt" (.lit 0),   -- 109
      .jmp 111,   -- 110
      .br (.eq (.var "nt") (.lit 0)) 114,   -- 111
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 112
      .jmp 114,   -- 113
      .jmp 115,   -- 114
      .br (.eq (.var "nt") (.sym "NULL" 0)) 119,   -- 115
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 116
      .jmp 132,   -- 117
      .jmp 119,   -- 118
      .load "nsl" (Ref.at "stor" (.var "nt")),   -- 119
      .assign "i" (.lit 0),   -- 120
      .br (.lt (.var "i") (.var "n")) 131,   -- 121
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 122
      .br (.ne (.var "f") (.sym "NULL" 0)) 127,   -- 123
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 124
      .store (Ref.at "pslot" (.add (.mul (.var "nsl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 125
      .jmp 127,   -- 126
      .load "e" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 127
      .store (Ref.at "pclx" (.add (.mul (.var "nsl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "e"),   -- 128
      .assign "i" (.add (.var "i") (.lit 1)),   -- 129
      .jmp 121,   -- 130
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 131
      .br (.ne (.var "nt") (.lit 0)) 138,   -- 132
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 133
      .br (.ne (.var "bx") (.lit 0)) 137,   -- 134
      .assign "pt" (.var "nt"),   -- 135
      .jmp 137,   -- 136
      .jmp 138,   -- 137
      .jmp 139,   -- 138
      .jmp 698,   -- 139
      .br (.eq (.var "op") (.lit 2)) 150,   -- 140
      .br (.ne (.var "tab") (.lit 0)) 149,   -- 141
      .assign "fdt" (.var "tab"),   -- 142
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 143
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 144
      .br (.ne (.var "bx") (.lit 0)) 148,   -- 145
      .assign "pt" (.var "tab"),   -- 146
      .jmp 148,   -- 147
      .jmp 149,   -- 148
      .jmp 698,   -- 149
      .br (.eq (.var "op") (.lit 3)) 155,   -- 150
      .br (.eq (.var "tab") (.lit 0)) 154,   -- 151
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 152
      .jmp 154,   -- 153
      .jmp 698,   -- 154
      .br (.eq (.var "op") (.lit 4)) 161,   -- 155
      .br (.ne (.var "tab") (.lit 0)) 160,   -- 156
      .assign "pt" (.var "tab"),   -- 157
      .assign "tab" (.lit 0),   -- 158
      .jmp 160,   -- 159
      .jmp 698,   -- 160
      .br (.eq (.var "op") (.lit 5)) 247,   -- 161
      .br (.ne (.var "tab") (.lit 0)) 246,   -- 162
      .choose "nf" (.lit 3),   -- 163
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 164
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 165
      .br (.eq (.var "ok") (.lit 0)) 245,   -- 166
      .assign "fdt" (.var "tab"),   -- 167
      .assign "f" (.var "nf"),   -- 168
      .choose "cloexec" (.lit 2),   -- 169
      .choose "minfd" (.lit 1025),   -- 170
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 171
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 240,   -- 172
      .assign "l" (.var "fdt"),   -- 173
      .assign "me" .cpu,   -- 174
      .load "self" (Ref.at "current" (.var "me")),   -- 175
      .br .tt 182,   -- 176
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 177
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 181,   -- 178
      .jmp 182,   -- 179
      .jmp 181,   -- 180
      .jmp 176,   -- 181
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 182
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 183
      .assign "i" (.var "minfd"),   -- 184
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 238,   -- 185
      .br (.lt (.var "i") (.var "n")) 198,   -- 186
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 187
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 188
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 196,   -- 189
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 190
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 191
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 192
      .assign "r" (.var "i"),   -- 193
      .jmp 241,   -- 194
      .jmp 196,   -- 195
      .assign "i" (.add (.var "i") (.lit 1)),   -- 196
      .jmp 237,   -- 197
      .assign "gr" (.lit 0),   -- 198
      .choose "ns" (.lit 5),   -- 199
      .br (.ne (.var "ns") (.lit 0)) 213,   -- 200
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 201
      .br (.eq (.var "sk") (.lit 0)) 211,   -- 202
      .assign "j" (.lit 0),   -- 203
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 210,   -- 204
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 205
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 206
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 207
      .assign "j" (.add (.var "j") (.lit 1)),   -- 208
      .jmp 204,   -- 209
      .jmp 212,   -- 210
      .assign "ns" (.lit 0),   -- 211
      .jmp 213,   -- 212
      .br (.ne (.var "ns") (.sym "NULL" 0)) 230,   -- 213
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 214
      .assign "j" (.lit 0),   -- 215
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 225,   -- 216
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 217
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 218
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 219
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 220
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 221
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 222
      .assign "j" (.add (.var "j") (.lit 1)),   -- 223
      .jmp 216,   -- 224
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 225
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 226
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 227
      .assign "gr" (.lit 1),   -- 228
      .jmp 230,   -- 229
      .br (.eq (.var "gr") (.lit 0)) 235,   -- 230
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 231
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 232
      .jmp 241,   -- 233
      .jmp 235,   -- 234
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 235
      .assign "n" (.sym "FD_MAX" 1024),   -- 236
      .jmp 185,   -- 237
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 238
      .jmp 241,   -- 239
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 240
      .br (.lt (.var "r") (.sym "FD_MAX" 1024)) 243,   -- 241
      .jmp 244,   -- 242
      .assign "pf" (.var "f"),   -- 243
      .jmp 245,   -- 244
      .jmp 246,   -- 245
      .jmp 698,   -- 246
      .br (.eq (.var "op") (.lit 6)) 275,   -- 247
      .br (.ne (.var "tab") (.lit 0)) 274,   -- 248
      .assign "fdt" (.var "tab"),   -- 249
      .choose "fd" (.lit 1025),   -- 250
      .assign "f" (.sym "NULL" 0),   -- 251
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 272,   -- 252
      .assign "l" (.var "fdt"),   -- 253
      .assign "me" .cpu,   -- 254
      .load "self" (Ref.at "current" (.var "me")),   -- 255
      .br .tt 262,   -- 256
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 257
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 261,   -- 258
      .jmp 262,   -- 259
      .jmp 261,   -- 260
      .jmp 256,   -- 261
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 262
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 263
      .br (.lt (.var "fd") (.var "n")) 270,   -- 264
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 265
      .br (.ne (.var "f") (.sym "NULL" 0)) 269,   -- 266
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 267
      .jmp 269,   -- 268
      .jmp 270,   -- 269
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 270
      .jmp 272,   -- 271
      .assign "pf" (.var "f"),   -- 272
      .jmp 274,   -- 273
      .jmp 698,   -- 274
      .br (.eq (.var "op") (.lit 7)) 311,   -- 275
      .br (.ne (.var "tab") (.lit 0)) 310,   -- 276
      .assign "fdt" (.var "tab"),   -- 277
      .choose "fd" (.lit 1025),   -- 278
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 279
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 309,   -- 280
      .assign "l" (.var "fdt"),   -- 281
      .assign "me" .cpu,   -- 282
      .load "self" (Ref.at "current" (.var "me")),   -- 283
      .br .tt 290,   -- 284
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 285
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 289,   -- 286
      .jmp 290,   -- 287
      .jmp 289,   -- 288
      .jmp 284,   -- 289
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 290
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 291
      .br (.lt (.var "fd") (.var "n")) 297,   -- 292
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 293
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 294
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 295
      .jmp 298,   -- 296
      .assign "f" (.sym "NULL" 0),   -- 297
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 298
      .br (.ne (.var "f") (.sym "NULL" 0)) 308,   -- 299
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 300
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 301
      .br (.ne (.var "sn") (.var "ov")) 306,   -- 302
      .assign "ov" (.var "sn"),   -- 303
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 304
      .jmp 302,   -- 305
      .assign "r" (.lit 0),   -- 306
      .jmp 308,   -- 307
      .jmp 309,   -- 308
      .jmp 310,   -- 309
      .jmp 698,   -- 310
      .br (.eq (.var "op") (.lit 8)) 405,   -- 311
      .br (.ne (.var "tab") (.lit 0)) 404,   -- 312
      .assign "fdt" (.var "tab"),   -- 313
      .choose "oldfd" (.lit 1025),   -- 314
      .choose "newfd" (.lit 1025),   -- 315
      .choose "cloexec" (.lit 2),   -- 316
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 317
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 403,   -- 318
      .assign "l" (.var "fdt"),   -- 319
      .assign "me" .cpu,   -- 320
      .load "self" (Ref.at "current" (.var "me")),   -- 321
      .br .tt 328,   -- 322
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 323
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 327,   -- 324
      .jmp 328,   -- 325
      .jmp 327,   -- 326
      .jmp 322,   -- 327
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 328
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 329
      .br (.lt (.var "oldfd") (.var "n")) 333,   -- 330
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 331
      .jmp 334,   -- 332
      .assign "f" (.sym "NULL" 0),   -- 333
      .br (.eq (.var "f") (.sym "NULL" 0)) 338,   -- 334
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 335
      .jmp 403,   -- 336
      .jmp 338,   -- 337
      .br (.lt (.var "newfd") (.var "n")) 340,   -- 338
      .jmp 379,   -- 339
      .assign "gr" (.lit 0),   -- 340
      .choose "ns" (.lit 5),   -- 341
      .br (.ne (.var "ns") (.lit 0)) 355,   -- 342
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 343
      .br (.eq (.var "sk") (.lit 0)) 353,   -- 344
      .assign "j" (.lit 0),   -- 345
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 352,   -- 346
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 347
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 348
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 349
      .assign "j" (.add (.var "j") (.lit 1)),   -- 350
      .jmp 346,   -- 351
      .jmp 354,   -- 352
      .assign "ns" (.lit 0),   -- 353
      .jmp 355,   -- 354
      .br (.ne (.var "ns") (.sym "NULL" 0)) 372,   -- 355
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 356
      .assign "j" (.lit 0),   -- 357
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 367,   -- 358
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 359
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 360
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 361
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 362
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 363
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 364
      .assign "j" (.add (.var "j") (.lit 1)),   -- 365
      .jmp 358,   -- 366
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 367
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 368
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 369
      .assign "gr" (.lit 1),   -- 370
      .jmp 372,   -- 371
      .br (.eq (.var "gr") (.lit 0)) 377,   -- 372
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 373
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 374
      .jmp 403,   -- 375
      .jmp 377,   -- 376
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 377
      .assign "n" (.sym "FD_MAX" 1024),   -- 378
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 379
      .br (.ne (.var "rv") (.lit 0)) 385,   -- 380
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 381
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 382
      .jmp 403,   -- 383
      .jmp 385,   -- 384
      .load "of" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 385
      .br (.ne (.var "of") (.var "f")) 390,   -- 386
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 387
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 388
      .jmp 391,   -- 389
      .assign "of" (.sym "NULL" 0),   -- 390
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 391
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 392
      .br (.ne (.var "of") (.sym "NULL" 0)) 401,   -- 393
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 394
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 395
      .br (.ne (.var "sn") (.var "ov")) 400,   -- 396
      .assign "ov" (.var "sn"),   -- 397
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 398
      .jmp 396,   -- 399
      .jmp 401,   -- 400
      .assign "r" (.var "newfd"),   -- 401
      .jmp 403,   -- 402
      .jmp 404,   -- 403
      .jmp 698,   -- 404
      .br (.eq (.var "op") (.lit 9)) 432,   -- 405
      .br (.ne (.var "tab") (.lit 0)) 431,   -- 406
      .assign "fdt" (.var "tab"),   -- 407
      .choose "fd" (.lit 1025),   -- 408
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 409
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 430,   -- 410
      .assign "l" (.var "fdt"),   -- 411
      .assign "me" .cpu,   -- 412
      .load "self" (Ref.at "current" (.var "me")),   -- 413
      .br .tt 420,   -- 414
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 415
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 419,   -- 416
      .jmp 420,   -- 417
      .jmp 419,   -- 418
      .jmp 414,   -- 419
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 420
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 421
      .br (.lt (.var "fd") (.var "n")) 428,   -- 422
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 423
      .br (.ne (.var "f") (.sym "NULL" 0)) 427,   -- 424
      .load "r" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 425
      .jmp 427,   -- 426
      .jmp 428,   -- 427
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 428
      .jmp 430,   -- 429
      .jmp 431,   -- 430
      .jmp 698,   -- 431
      .br (.eq (.var "op") (.lit 10)) 461,   -- 432
      .br (.ne (.var "tab") (.lit 0)) 460,   -- 433
      .assign "fdt" (.var "tab"),   -- 434
      .choose "fd" (.lit 1025),   -- 435
      .choose "on" (.lit 2),   -- 436
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 437
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 459,   -- 438
      .assign "l" (.var "fdt"),   -- 439
      .assign "me" .cpu,   -- 440
      .load "self" (Ref.at "current" (.var "me")),   -- 441
      .br .tt 448,   -- 442
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 443
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 447,   -- 444
      .jmp 448,   -- 445
      .jmp 447,   -- 446
      .jmp 442,   -- 447
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 448
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 449
      .br (.lt (.var "fd") (.var "n")) 457,   -- 450
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 451
      .br (.ne (.var "f") (.sym "NULL" 0)) 456,   -- 452
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 453
      .assign "r" (.lit 0),   -- 454
      .jmp 456,   -- 455
      .jmp 457,   -- 456
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 457
      .jmp 459,   -- 458
      .jmp 460,   -- 459
      .jmp 698,   -- 460
      .br (.eq (.var "op") (.lit 11)) 658,   -- 461
      .br (.ne (.var "tab") (.lit 0)) 657,   -- 462
      .assign "fdt" (.var "tab"),   -- 463
      .assign "rb" (.sym "FD_MAX" 1024),   -- 464
      .choose "minfd" (.lit 1025),   -- 465
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 466
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 534,   -- 467
      .assign "l" (.var "fdt"),   -- 468
      .assign "me" .cpu,   -- 469
      .load "self" (Ref.at "current" (.var "me")),   -- 470
      .br .tt 477,   -- 471
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 472
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 476,   -- 473
      .jmp 477,   -- 474
      .jmp 476,   -- 475
      .jmp 471,   -- 476
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 477
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 478
      .assign "i" (.var "minfd"),   -- 479
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 532,   -- 480
      .br (.lt (.var "i") (.var "n")) 492,   -- 481
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 482
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 483
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 490,   -- 484
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 485
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 486
      .assign "r" (.var "i"),   -- 487
      .jmp 535,   -- 488
      .jmp 490,   -- 489
      .assign "i" (.add (.var "i") (.lit 1)),   -- 490
      .jmp 531,   -- 491
      .assign "gr" (.lit 0),   -- 492
      .choose "ns" (.lit 5),   -- 493
      .br (.ne (.var "ns") (.lit 0)) 507,   -- 494
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 495
      .br (.eq (.var "sk") (.lit 0)) 505,   -- 496
      .assign "j" (.lit 0),   -- 497
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 504,   -- 498
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 499
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 500
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 501
      .assign "j" (.add (.var "j") (.lit 1)),   -- 502
      .jmp 498,   -- 503
      .jmp 506,   -- 504
      .assign "ns" (.lit 0),   -- 505
      .jmp 507,   -- 506
      .br (.ne (.var "ns") (.sym "NULL" 0)) 524,   -- 507
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 508
      .assign "j" (.lit 0),   -- 509
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 519,   -- 510
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 511
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 512
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 513
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 514
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 515
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 516
      .assign "j" (.add (.var "j") (.lit 1)),   -- 517
      .jmp 510,   -- 518
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 519
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 520
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 521
      .assign "gr" (.lit 1),   -- 522
      .jmp 524,   -- 523
      .br (.eq (.var "gr") (.lit 0)) 529,   -- 524
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 525
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 526
      .jmp 535,   -- 527
      .jmp 529,   -- 528
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 529
      .assign "n" (.sym "FD_MAX" 1024),   -- 530
      .jmp 480,   -- 531
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 532
      .jmp 535,   -- 533
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 534
      .assign "ra" (.var "r"),   -- 535
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 656,   -- 536
      .choose "two" (.lit 2),   -- 537
      .br (.ne (.var "two") (.lit 0)) 611,   -- 538
      .choose "minfd" (.lit 1025),   -- 539
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 540
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 608,   -- 541
      .assign "l" (.var "fdt"),   -- 542
      .assign "me" .cpu,   -- 543
      .load "self" (Ref.at "current" (.var "me")),   -- 544
      .br .tt 551,   -- 545
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 546
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 550,   -- 547
      .jmp 551,   -- 548
      .jmp 550,   -- 549
      .jmp 545,   -- 550
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 551
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 552
      .assign "i" (.var "minfd"),   -- 553
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 606,   -- 554
      .br (.lt (.var "i") (.var "n")) 566,   -- 555
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 556
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 557
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 564,   -- 558
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 559
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 560
      .assign "r" (.var "i"),   -- 561
      .jmp 609,   -- 562
      .jmp 564,   -- 563
      .assign "i" (.add (.var "i") (.lit 1)),   -- 564
      .jmp 605,   -- 565
      .assign "gr" (.lit 0),   -- 566
      .choose "ns" (.lit 5),   -- 567
      .br (.ne (.var "ns") (.lit 0)) 581,   -- 568
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 569
      .br (.eq (.var "sk") (.lit 0)) 579,   -- 570
      .assign "j" (.lit 0),   -- 571
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 578,   -- 572
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 573
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 574
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 575
      .assign "j" (.add (.var "j") (.lit 1)),   -- 576
      .jmp 572,   -- 577
      .jmp 580,   -- 578
      .assign "ns" (.lit 0),   -- 579
      .jmp 581,   -- 580
      .br (.ne (.var "ns") (.sym "NULL" 0)) 598,   -- 581
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 582
      .assign "j" (.lit 0),   -- 583
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 593,   -- 584
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 585
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 586
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 587
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 588
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 589
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 590
      .assign "j" (.add (.var "j") (.lit 1)),   -- 591
      .jmp 584,   -- 592
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 593
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 594
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 595
      .assign "gr" (.lit 1),   -- 596
      .jmp 598,   -- 597
      .br (.eq (.var "gr") (.lit 0)) 603,   -- 598
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 599
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 600
      .jmp 609,   -- 601
      .jmp 603,   -- 602
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 603
      .assign "n" (.sym "FD_MAX" 1024),   -- 604
      .jmp 554,   -- 605
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 606
      .jmp 609,   -- 607
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 608
      .assign "rb" (.var "r"),   -- 609
      .jmp 611,   -- 610
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 655,   -- 611
      .assign "fd" (.var "ra"),   -- 612
      .assign "f" (.sym "NULL" 0),   -- 613
      .choose "go" (.lit 2),   -- 614
      .br (.ne (.var "go") (.lit 0)) 623,   -- 615
      .choose "nf" (.lit 3),   -- 616
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 617
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 618
      .br (.eq (.var "ok") (.lit 0)) 622,   -- 619
      .assign "f" (.var "nf"),   -- 620
      .jmp 622,   -- 621
      .jmp 623,   -- 622
      .br (.ne (.var "f") (.sym "NULL" 0)) 640,   -- 623
      .choose "cloexec" (.lit 2),   -- 624
      .assign "l" (.var "fdt"),   -- 625
      .assign "me" .cpu,   -- 626
      .load "self" (Ref.at "current" (.var "me")),   -- 627
      .br .tt 634,   -- 628
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 629
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 633,   -- 630
      .jmp 634,   -- 631
      .jmp 633,   -- 632
      .jmp 628,   -- 633
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 634
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 635
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 636
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 637
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 638
      .jmp 652,   -- 639
      .assign "l" (.var "fdt"),   -- 640
      .assign "me" .cpu,   -- 641
      .load "self" (Ref.at "current" (.var "me")),   -- 642
      .br .tt 649,   -- 643
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 644
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 648,   -- 645
      .jmp 649,   -- 646
      .jmp 648,   -- 647
      .jmp 643,   -- 648
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 649
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 650
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 651
      .assign "ra" (.var "rb"),   -- 652
      .assign "rb" (.sym "FD_MAX" 1024),   -- 653
      .jmp 611,   -- 654
      .jmp 656,   -- 655
      .jmp 657,   -- 656
      .jmp 698,   -- 657
      .br (.ne (.var "tab") (.lit 0)) 698,   -- 658
      .assign "fdt" (.var "tab"),   -- 659
      .assign "i" (.lit 0),   -- 660
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 697,   -- 661
      .assign "l" (.var "fdt"),   -- 662
      .assign "me" .cpu,   -- 663
      .load "self" (Ref.at "current" (.var "me")),   -- 664
      .br .tt 671,   -- 665
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 666
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 670,   -- 667
      .jmp 671,   -- 668
      .jmp 670,   -- 669
      .jmp 665,   -- 670
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 671
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 672
      .assign "f" (.sym "NULL" 0),   -- 673
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "f") (.sym "NULL" 0))) 684,   -- 674
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 675
      .load "e" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 676
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 682,   -- 677
      .assign "f" (.var "s"),   -- 678
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 679
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 680
      .jmp 682,   -- 681
      .assign "i" (.add (.var "i") (.lit 1)),   -- 682
      .jmp 674,   -- 683
      .br (.lt (.var "i") (.var "n")) 686,   -- 684
      .jmp 687,   -- 685
      .assign "i" (.sym "FD_MAX" 1024),   -- 686
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 687
      .br (.ne (.var "f") (.sym "NULL" 0)) 696,   -- 688
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 689
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 690
      .br (.ne (.var "sn") (.var "ov")) 695,   -- 691
      .assign "ov" (.var "sn"),   -- 692
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 693
      .jmp 691,   -- 694
      .jmp 696,   -- 695
      .jmp 661,   -- 696
      .jmp 698,   -- 697
      .br (.ne (.var "pt") (.lit 0)) 731,   -- 698
      .assign "fdt" (.var "pt"),   -- 699
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 700
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 701
      .br (.ne (.var "sn") (.var "ov")) 706,   -- 702
      .assign "ov" (.var "sn"),   -- 703
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 704
      .jmp 702,   -- 705
      .br (.ne (.var "ov") (.lit 1)) 709,   -- 706
      .jmp 729,   -- 707
      .jmp 709,   -- 708
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 709
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 710
      .assign "i" (.lit 0),   -- 711
      .br (.lt (.var "i") (.var "n")) 726,   -- 712
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 713
      .br (.ne (.var "f") (.sym "NULL" 0)) 723,   -- 714
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 715
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 716
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 717
      .br (.ne (.var "sn") (.var "ov")) 722,   -- 718
      .assign "ov" (.var "sn"),   -- 719
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 720
      .jmp 718,   -- 721
      .jmp 723,   -- 722
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 723
      .assign "i" (.add (.var "i") (.lit 1)),   -- 724
      .jmp 712,   -- 725
      .store (Ref.at "stor" (.var "fdt")) (.lit 0),   -- 726
      .xchg "_" (Ref.at "slive" (.var "sl")) (.lit 0),   -- 727
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 728
      .assign "pt" (.lit 0),   -- 729
      .jmp 731,   -- 730
      .br (.ne (.var "pf") (.lit 0)) 741,   -- 731
      .assign "f" (.var "pf"),   -- 732
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 733
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 734
      .br (.ne (.var "sn") (.var "ov")) 739,   -- 735
      .assign "ov" (.var "sn"),   -- 736
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 737
      .jmp 735,   -- 738
      .assign "pf" (.lit 0),   -- 739
      .jmp 741,   -- 740
      .choose "op" (.lit 16),   -- 741
      .br (.eq (.var "op") (.lit 13)) 922,   -- 742
      .choose "fd" (.lit 1025),   -- 743
      .choose "cloexec" (.lit 2),   -- 744
      .choose "minfd" (.lit 1025),   -- 745
      .choose "on" (.lit 2),   -- 746
      .choose "cmd" (.lit 1031),   -- 747
      .assign "fdt" (.var "tab"),   -- 748
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 751,   -- 749
      .jmp 921,   -- 750
      .assign "f" (.sym "NULL" 0),   -- 751
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 772,   -- 752
      .assign "l" (.var "fdt"),   -- 753
      .assign "me" .cpu,   -- 754
      .load "self" (Ref.at "current" (.var "me")),   -- 755
      .br .tt 762,   -- 756
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 757
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 761,   -- 758
      .jmp 762,   -- 759
      .jmp 761,   -- 760
      .jmp 756,   -- 761
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 762
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 763
      .br (.lt (.var "fd") (.var "n")) 770,   -- 764
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 765
      .br (.ne (.var "f") (.sym "NULL" 0)) 769,   -- 766
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 767
      .jmp 769,   -- 768
      .jmp 770,   -- 769
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 770
      .jmp 772,   -- 771
      .assign "hf" (.var "f"),   -- 772
      .br (.eq (.var "hf") (.sym "NULL" 0)) 775,   -- 773
      .jmp 921,   -- 774
      .choose "rf" (.lit 2),   -- 775
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 784,   -- 776
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 777
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 778
      .br (.ne (.var "sn") (.var "ov")) 783,   -- 779
      .assign "ov" (.var "sn"),   -- 780
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 781
      .jmp 779,   -- 782
      .jmp 921,   -- 783
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 864,   -- 784
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 785
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 854,   -- 786
      .assign "l" (.var "fdt"),   -- 787
      .assign "me" .cpu,   -- 788
      .load "self" (Ref.at "current" (.var "me")),   -- 789
      .br .tt 796,   -- 790
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 791
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 795,   -- 792
      .jmp 796,   -- 793
      .jmp 795,   -- 794
      .jmp 790,   -- 795
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 796
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 797
      .assign "i" (.var "minfd"),   -- 798
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 852,   -- 799
      .br (.lt (.var "i") (.var "n")) 812,   -- 800
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 801
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 802
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 810,   -- 803
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 804
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 805
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 806
      .assign "r" (.var "i"),   -- 807
      .jmp 855,   -- 808
      .jmp 810,   -- 809
      .assign "i" (.add (.var "i") (.lit 1)),   -- 810
      .jmp 851,   -- 811
      .assign "gr" (.lit 0),   -- 812
      .choose "ns" (.lit 5),   -- 813
      .br (.ne (.var "ns") (.lit 0)) 827,   -- 814
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 815
      .br (.eq (.var "sk") (.lit 0)) 825,   -- 816
      .assign "j" (.lit 0),   -- 817
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 824,   -- 818
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 819
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 820
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 821
      .assign "j" (.add (.var "j") (.lit 1)),   -- 822
      .jmp 818,   -- 823
      .jmp 826,   -- 824
      .assign "ns" (.lit 0),   -- 825
      .jmp 827,   -- 826
      .br (.ne (.var "ns") (.sym "NULL" 0)) 844,   -- 827
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 828
      .assign "j" (.lit 0),   -- 829
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 839,   -- 830
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 831
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 832
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 833
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 834
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 835
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 836
      .assign "j" (.add (.var "j") (.lit 1)),   -- 837
      .jmp 830,   -- 838
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 839
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 840
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 841
      .assign "gr" (.lit 1),   -- 842
      .jmp 844,   -- 843
      .br (.eq (.var "gr") (.lit 0)) 849,   -- 844
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 845
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 846
      .jmp 855,   -- 847
      .jmp 849,   -- 848
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 849
      .assign "n" (.sym "FD_MAX" 1024),   -- 850
      .jmp 799,   -- 851
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 852
      .jmp 855,   -- 853
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 854
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "r")) 863,   -- 855
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 856
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 857
      .br (.ne (.var "sn") (.var "ov")) 862,   -- 858
      .assign "ov" (.var "sn"),   -- 859
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 860
      .jmp 858,   -- 861
      .jmp 863,   -- 862
      .jmp 921,   -- 863
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 887,   -- 864
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 865
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 886,   -- 866
      .assign "l" (.var "fdt"),   -- 867
      .assign "me" .cpu,   -- 868
      .load "self" (Ref.at "current" (.var "me")),   -- 869
      .br .tt 876,   -- 870
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 871
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 875,   -- 872
      .jmp 876,   -- 873
      .jmp 875,   -- 874
      .jmp 870,   -- 875
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 876
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 877
      .br (.lt (.var "fd") (.var "n")) 884,   -- 878
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 879
      .br (.ne (.var "f") (.sym "NULL" 0)) 883,   -- 880
      .load "r" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 881
      .jmp 883,   -- 882
      .jmp 884,   -- 883
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 884
      .jmp 886,   -- 885
      .jmp 915,   -- 886
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 911,   -- 887
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 888
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 910,   -- 889
      .assign "l" (.var "fdt"),   -- 890
      .assign "me" .cpu,   -- 891
      .load "self" (Ref.at "current" (.var "me")),   -- 892
      .br .tt 899,   -- 893
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 894
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 898,   -- 895
      .jmp 899,   -- 896
      .jmp 898,   -- 897
      .jmp 893,   -- 898
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 899
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 900
      .br (.lt (.var "fd") (.var "n")) 908,   -- 901
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 902
      .br (.ne (.var "f") (.sym "NULL" 0)) 907,   -- 903
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 904
      .assign "r" (.lit 0),   -- 905
      .jmp 907,   -- 906
      .jmp 908,   -- 907
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 908
      .jmp 910,   -- 909
      .jmp 915,   -- 910
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 913,   -- 911
      .jmp 915,   -- 912
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 915,   -- 913
      .jmp 915,   -- 914
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 915
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 916
      .br (.ne (.var "sn") (.var "ov")) 921,   -- 917
      .assign "ov" (.var "sn"),   -- 918
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 919
      .jmp 917,   -- 920
      .jmp 1250,   -- 921
      .br (.eq (.var "op") (.lit 14)) 1234,   -- 922
      .assign "fdt" (.var "tab"),   -- 923
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 927,   -- 924
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 925
      .jmp 1145,   -- 926
      .choose "fl" (.lit 2),   -- 927
      .br (.eq (.var "fl") (.lit 0)) 931,   -- 928
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 929
      .jmp 1145,   -- 930
      .choose "nf" (.lit 3),   -- 931
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 932
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 933
      .br (.eq (.var "ok") (.lit 0)) 951,   -- 934
      .assign "fa" (.var "nf"),   -- 935
      .choose "nf" (.lit 3),   -- 936
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 937
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 938
      .br (.eq (.var "ok") (.lit 0)) 943,   -- 939
      .assign "fb" (.var "nf"),   -- 940
      .assign "pr" (.lit 0),   -- 941
      .jmp 950,   -- 942
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 943
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 944
      .br (.ne (.var "sn") (.var "ov")) 949,   -- 945
      .assign "ov" (.var "sn"),   -- 946
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 947
      .jmp 945,   -- 948
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 949
      .jmp 952,   -- 950
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 951
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1145,   -- 952
      .assign "minfd" (.lit 0),   -- 953
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 954
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1022,   -- 955
      .assign "l" (.var "fdt"),   -- 956
      .assign "me" .cpu,   -- 957
      .load "self" (Ref.at "current" (.var "me")),   -- 958
      .br .tt 965,   -- 959
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 960
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 964,   -- 961
      .jmp 965,   -- 962
      .jmp 964,   -- 963
      .jmp 959,   -- 964
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 965
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 966
      .assign "i" (.var "minfd"),   -- 967
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1020,   -- 968
      .br (.lt (.var "i") (.var "n")) 980,   -- 969
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 970
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 971
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 978,   -- 972
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 973
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 974
      .assign "r" (.var "i"),   -- 975
      .jmp 1023,   -- 976
      .jmp 978,   -- 977
      .assign "i" (.add (.var "i") (.lit 1)),   -- 978
      .jmp 1019,   -- 979
      .assign "gr" (.lit 0),   -- 980
      .choose "ns" (.lit 5),   -- 981
      .br (.ne (.var "ns") (.lit 0)) 995,   -- 982
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 983
      .br (.eq (.var "sk") (.lit 0)) 993,   -- 984
      .assign "j" (.lit 0),   -- 985
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 992,   -- 986
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 987
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 988
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 989
      .assign "j" (.add (.var "j") (.lit 1)),   -- 990
      .jmp 986,   -- 991
      .jmp 994,   -- 992
      .assign "ns" (.lit 0),   -- 993
      .jmp 995,   -- 994
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1012,   -- 995
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 996
      .assign "j" (.lit 0),   -- 997
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1007,   -- 998
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 999
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1000
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1001
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1002
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1003
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1004
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1005
      .jmp 998,   -- 1006
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1007
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1008
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1009
      .assign "gr" (.lit 1),   -- 1010
      .jmp 1012,   -- 1011
      .br (.eq (.var "gr") (.lit 0)) 1017,   -- 1012
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1013
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1014
      .jmp 1023,   -- 1015
      .jmp 1017,   -- 1016
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1017
      .assign "n" (.sym "FD_MAX" 1024),   -- 1018
      .jmp 968,   -- 1019
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1020
      .jmp 1023,   -- 1021
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1022
      .assign "ra" (.var "r"),   -- 1023
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 1131,   -- 1024
      .assign "minfd" (.lit 0),   -- 1025
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1026
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1094,   -- 1027
      .assign "l" (.var "fdt"),   -- 1028
      .assign "me" .cpu,   -- 1029
      .load "self" (Ref.at "current" (.var "me")),   -- 1030
      .br .tt 1037,   -- 1031
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1032
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1036,   -- 1033
      .jmp 1037,   -- 1034
      .jmp 1036,   -- 1035
      .jmp 1031,   -- 1036
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1037
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1038
      .assign "i" (.var "minfd"),   -- 1039
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1092,   -- 1040
      .br (.lt (.var "i") (.var "n")) 1052,   -- 1041
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1042
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1043
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1050,   -- 1044
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1045
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1046
      .assign "r" (.var "i"),   -- 1047
      .jmp 1095,   -- 1048
      .jmp 1050,   -- 1049
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1050
      .jmp 1091,   -- 1051
      .assign "gr" (.lit 0),   -- 1052
      .choose "ns" (.lit 5),   -- 1053
      .br (.ne (.var "ns") (.lit 0)) 1067,   -- 1054
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1055
      .br (.eq (.var "sk") (.lit 0)) 1065,   -- 1056
      .assign "j" (.lit 0),   -- 1057
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1064,   -- 1058
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1059
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1060
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1061
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1062
      .jmp 1058,   -- 1063
      .jmp 1066,   -- 1064
      .assign "ns" (.lit 0),   -- 1065
      .jmp 1067,   -- 1066
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1084,   -- 1067
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1068
      .assign "j" (.lit 0),   -- 1069
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1079,   -- 1070
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1071
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1072
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1073
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1074
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1075
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1076
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1077
      .jmp 1070,   -- 1078
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1079
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1080
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1081
      .assign "gr" (.lit 1),   -- 1082
      .jmp 1084,   -- 1083
      .br (.eq (.var "gr") (.lit 0)) 1089,   -- 1084
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1085
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1086
      .jmp 1095,   -- 1087
      .jmp 1089,   -- 1088
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1089
      .assign "n" (.sym "FD_MAX" 1024),   -- 1090
      .jmp 1040,   -- 1091
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1092
      .jmp 1095,   -- 1093
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1094
      .assign "rb" (.var "r"),   -- 1095
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 1104,   -- 1096
      .assign "kT" (.var "fdt"),   -- 1097
      .assign "kA" (.var "ra"),   -- 1098
      .assign "kB" (.var "rb"),   -- 1099
      .assign "kRd" (.var "fa"),   -- 1100
      .assign "kWr" (.var "fb"),   -- 1101
      .assign "pr" (.lit 0),   -- 1102
      .jmp 1130,   -- 1103
      .assign "fd" (.var "ra"),   -- 1104
      .assign "l" (.var "fdt"),   -- 1105
      .assign "me" .cpu,   -- 1106
      .load "self" (Ref.at "current" (.var "me")),   -- 1107
      .br .tt 1114,   -- 1108
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1109
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1113,   -- 1110
      .jmp 1114,   -- 1111
      .jmp 1113,   -- 1112
      .jmp 1108,   -- 1113
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1114
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1115
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1116
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1117
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1118
      .br (.ne (.var "sn") (.var "ov")) 1123,   -- 1119
      .assign "ov" (.var "sn"),   -- 1120
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1121
      .jmp 1119,   -- 1122
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1123
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1124
      .br (.ne (.var "sn") (.var "ov")) 1129,   -- 1125
      .assign "ov" (.var "sn"),   -- 1126
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1127
      .jmp 1125,   -- 1128
      .assign "pr" (.var "rb"),   -- 1129
      .jmp 1144,   -- 1130
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1131
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1132
      .br (.ne (.var "sn") (.var "ov")) 1137,   -- 1133
      .assign "ov" (.var "sn"),   -- 1134
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1135
      .jmp 1133,   -- 1136
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1137
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1138
      .br (.ne (.var "sn") (.var "ov")) 1143,   -- 1139
      .assign "ov" (.var "sn"),   -- 1140
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1141
      .jmp 1139,   -- 1142
      .assign "pr" (.var "ra"),   -- 1143
      .jmp 1145,   -- 1144
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1233,   -- 1145
      .choose "go" (.lit 2),   -- 1146
      .br (.ne (.var "go") (.lit 0)) 1193,   -- 1147
      .assign "fdt" (.var "kT"),   -- 1148
      .assign "ra" (.var "kA"),   -- 1149
      .assign "rb" (.var "kB"),   -- 1150
      .assign "fa" (.var "kRd"),   -- 1151
      .assign "fb" (.var "kWr"),   -- 1152
      .assign "fd" (.var "ra"),   -- 1153
      .assign "l" (.var "fdt"),   -- 1154
      .assign "me" .cpu,   -- 1155
      .load "self" (Ref.at "current" (.var "me")),   -- 1156
      .br .tt 1163,   -- 1157
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1158
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1162,   -- 1159
      .jmp 1163,   -- 1160
      .jmp 1162,   -- 1161
      .jmp 1157,   -- 1162
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1163
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1164
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1165
      .assign "fd" (.var "rb"),   -- 1166
      .assign "l" (.var "fdt"),   -- 1167
      .assign "me" .cpu,   -- 1168
      .load "self" (Ref.at "current" (.var "me")),   -- 1169
      .br .tt 1176,   -- 1170
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1171
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1175,   -- 1172
      .jmp 1176,   -- 1173
      .jmp 1175,   -- 1174
      .jmp 1170,   -- 1175
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1176
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1177
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1178
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1179
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1180
      .br (.ne (.var "sn") (.var "ov")) 1185,   -- 1181
      .assign "ov" (.var "sn"),   -- 1182
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1183
      .jmp 1181,   -- 1184
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1185
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1186
      .br (.ne (.var "sn") (.var "ov")) 1191,   -- 1187
      .assign "ov" (.var "sn"),   -- 1188
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1189
      .jmp 1187,   -- 1190
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1191
      .jmp 1232,   -- 1192
      .assign "fdt" (.var "kT"),   -- 1193
      .assign "ra" (.var "kA"),   -- 1194
      .assign "rb" (.var "kB"),   -- 1195
      .assign "fa" (.var "kRd"),   -- 1196
      .assign "fb" (.var "kWr"),   -- 1197
      .assign "fd" (.var "ra"),   -- 1198
      .assign "f" (.var "fa"),   -- 1199
      .choose "cloexec" (.lit 2),   -- 1200
      .assign "l" (.var "fdt"),   -- 1201
      .assign "me" .cpu,   -- 1202
      .load "self" (Ref.at "current" (.var "me")),   -- 1203
      .br .tt 1210,   -- 1204
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1205
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1209,   -- 1206
      .jmp 1210,   -- 1207
      .jmp 1209,   -- 1208
      .jmp 1204,   -- 1209
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1210
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1211
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 1212
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 1213
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1214
      .assign "fd" (.var "rb"),   -- 1215
      .assign "f" (.var "fb"),   -- 1216
      .choose "cloexec" (.lit 2),   -- 1217
      .assign "l" (.var "fdt"),   -- 1218
      .assign "me" .cpu,   -- 1219
      .load "self" (Ref.at "current" (.var "me")),   -- 1220
      .br .tt 1227,   -- 1221
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1222
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1226,   -- 1223
      .jmp 1227,   -- 1224
      .jmp 1226,   -- 1225
      .jmp 1221,   -- 1226
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1227
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1228
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 1229
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 1230
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1231
      .jmp 1233,   -- 1232
      .jmp 1250,   -- 1233
      .br (.eq (.var "op") (.lit 15)) 1250,   -- 1234
      .br (.ne (.var "tab") (.lit 0)) 1249,   -- 1235
      .assign "fdt" (.var "tab"),   -- 1236
      .assign "l" (.var "fdt"),   -- 1237
      .assign "me" .cpu,   -- 1238
      .load "self" (Ref.at "current" (.var "me")),   -- 1239
      .br .tt 1246,   -- 1240
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1241
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1245,   -- 1242
      .jmp 1246,   -- 1243
      .jmp 1245,   -- 1244
      .jmp 1240,   -- 1245
      .load "r" (Ref.at "cap" (.var "fdt")),   -- 1246
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1247
      .jmp 1249,   -- 1248
      .jmp 1250,   -- 1249
      .jmp 2   -- 1250
    ] 

set_option maxRecDepth 40000 in
theorem progP_eq : progP = progPL := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread holds its table's lock (`l`): from a successful
exchange to the release, at each site of the thirteen functions
(copy, install, lookup, close, dup2, the flag's read and set, exec's
close, the two reserves, the commit, the giving back, the size's
read), the copies in the test's last three operations among them. -/
def hCp (c : Cpu) : Prop :=
  (c.pc = 47 ∧ c.l "old" = 0) ∨ c.pc = 48 ∨ (51 ≤ c.pc ∧ c.pc ≤ 116) ∨ (119 ≤ c.pc ∧ c.pc ≤ 131)
def hIn (c : Cpu) : Prop :=
  (c.pc = 178 ∧ c.l "old" = 0) ∨ c.pc = 179 ∨ (182 ≤ c.pc ∧ c.pc ≤ 192) ∨ (195 ≤ c.pc ∧ c.pc ≤ 231) ∨ (235 ≤ c.pc ∧ c.pc ≤ 238) ∨
    (c.pc = 792 ∧ c.l "old" = 0) ∨ c.pc = 793 ∨ (796 ≤ c.pc ∧ c.pc ≤ 806) ∨ (809 ≤ c.pc ∧ c.pc ≤ 845) ∨ (849 ≤ c.pc ∧ c.pc ≤ 852)
def hLu (c : Cpu) : Prop :=
  (c.pc = 258 ∧ c.l "old" = 0) ∨ c.pc = 259 ∨ (262 ≤ c.pc ∧ c.pc ≤ 270) ∨ (c.pc = 758 ∧ c.l "old" = 0) ∨
    c.pc = 759 ∨ (762 ≤ c.pc ∧ c.pc ≤ 770)
def hCl (c : Cpu) : Prop :=
  (c.pc = 286 ∧ c.l "old" = 0) ∨ c.pc = 287 ∨ (290 ≤ c.pc ∧ c.pc ≤ 298)
def hDp (c : Cpu) : Prop :=
  (c.pc = 324 ∧ c.l "old" = 0) ∨ c.pc = 325 ∨ (328 ≤ c.pc ∧ c.pc ≤ 335) ∨ (337 ≤ c.pc ∧ c.pc ≤ 373) ∨ (377 ≤ c.pc ∧ c.pc ≤ 381) ∨
  (384 ≤ c.pc ∧ c.pc ≤ 392)
def hGc (c : Cpu) : Prop :=
  (c.pc = 416 ∧ c.l "old" = 0) ∨ c.pc = 417 ∨ (420 ≤ c.pc ∧ c.pc ≤ 428) ∨ (c.pc = 872 ∧ c.l "old" = 0) ∨
    c.pc = 873 ∨ (876 ≤ c.pc ∧ c.pc ≤ 884)
def hSc (c : Cpu) : Prop :=
  (c.pc = 444 ∧ c.l "old" = 0) ∨ c.pc = 445 ∨ (448 ≤ c.pc ∧ c.pc ≤ 457) ∨ (c.pc = 895 ∧ c.l "old" = 0) ∨
    c.pc = 896 ∨ (899 ≤ c.pc ∧ c.pc ≤ 908)
def hCe (c : Cpu) : Prop :=
  (c.pc = 667 ∧ c.l "old" = 0) ∨ c.pc = 668 ∨ (671 ≤ c.pc ∧ c.pc ≤ 687)
def hR1 (c : Cpu) : Prop :=
  (c.pc = 473 ∧ c.l "old" = 0) ∨ c.pc = 474 ∨ (477 ≤ c.pc ∧ c.pc ≤ 486) ∨ (489 ≤ c.pc ∧ c.pc ≤ 525) ∨ (529 ≤ c.pc ∧ c.pc ≤ 532) ∨
    (c.pc = 961 ∧ c.l "old" = 0) ∨ c.pc = 962 ∨ (965 ≤ c.pc ∧ c.pc ≤ 974) ∨ (977 ≤ c.pc ∧ c.pc ≤ 1013) ∨ (1017 ≤ c.pc ∧ c.pc ≤ 1020) ∨
    (c.pc = 1033 ∧ c.l "old" = 0) ∨ c.pc = 1034 ∨ (1037 ≤ c.pc ∧ c.pc ≤ 1046) ∨ (1049 ≤ c.pc ∧ c.pc ≤ 1085) ∨ (1089 ≤ c.pc ∧ c.pc ≤ 1092)
def hR2 (c : Cpu) : Prop :=
  (c.pc = 547 ∧ c.l "old" = 0) ∨ c.pc = 548 ∨ (551 ≤ c.pc ∧ c.pc ≤ 560) ∨ (563 ≤ c.pc ∧ c.pc ≤ 599) ∨ (603 ≤ c.pc ∧ c.pc ≤ 606)
def hCm (c : Cpu) : Prop :=
  (c.pc = 630 ∧ c.l "old" = 0) ∨ c.pc = 631 ∨ (634 ≤ c.pc ∧ c.pc ≤ 638) ∨ (c.pc = 1206 ∧ c.l "old" = 0) ∨
    c.pc = 1207 ∨ (1210 ≤ c.pc ∧ c.pc ≤ 1214) ∨ (c.pc = 1223 ∧ c.l "old" = 0) ∨ c.pc = 1224 ∨
    (1227 ≤ c.pc ∧ c.pc ≤ 1231)
def hUr (c : Cpu) : Prop :=
  (c.pc = 645 ∧ c.l "old" = 0) ∨ c.pc = 646 ∨ (649 ≤ c.pc ∧ c.pc ≤ 651) ∨ (c.pc = 1110 ∧ c.l "old" = 0) ∨
    c.pc = 1111 ∨ (1114 ≤ c.pc ∧ c.pc ≤ 1116) ∨ (c.pc = 1159 ∧ c.l "old" = 0) ∨ c.pc = 1160 ∨
    (1163 ≤ c.pc ∧ c.pc ≤ 1165) ∨ (c.pc = 1172 ∧ c.l "old" = 0) ∨ c.pc = 1173 ∨ (1176 ≤ c.pc ∧ c.pc ≤ 1178)
def hSz (c : Cpu) : Prop :=
  (c.pc = 1242 ∧ c.l "old" = 0) ∨ c.pc = 1243 ∨ (1246 ≤ c.pc ∧ c.pc ≤ 1247)
def holdsL (c : Cpu) : Prop :=
  hCp c ∨ hIn c ∨ hLu c ∨ hCl c ∨ hDp c ∨ hGc c ∨ hSc c ∨ hCe c ∨ hR1 c ∨ hR2 c ∨ hCm c ∨ hUr c ∨
    hSz c

/-- The copy's new table `nt` is this CPU's alone: from the allocator's
count store to the release of the source. -/
def copyLive (c : Cpu) : Prop :=
  (c.pc = 77 ∨ (79 ≤ c.pc ∧ c.pc ≤ 84) ∨ c.pc = 108 ∨ (110 ≤ c.pc ∧ c.pc ≤ 131)) ∧ c.l "nt" ≠ 0
/-- The allocator has claimed `nt`, its count not yet stored. -/
def allocWin (c : Cpu) : Prop :=
  ((c.pc = 25 ∨ c.pc = 73 ∨ c.pc = 104) ∧ c.l "ok" = 0) ∨ (26 ≤ c.pc ∧ c.pc ≤ 28) ∨
  (74 ≤ c.pc ∧ c.pc ≤ 76) ∨ (105 ≤ c.pc ∧ c.pc ≤ 107)
/-- The last share of `fdt` is gone and this CPU is closing it: from
the successful exchange that took the count to zero to the free. -/
def tearing (c : Cpu) : Prop :=
  ((c.pc = 702 ∨ c.pc = 705) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 706 ∧ c.l "ov" = 1) ∨
  (709 ≤ c.pc ∧ c.pc ≤ 728)

/-- The tables whose slots this CPU may write, or whose words its
clauses read: the one whose lock it holds, the copy it is filling, the
one it is allocating, the one it is closing. At most one CPU has a
stake in a table (`Inv.excl`). -/
def stake (c : Cpu) (t : Nat) : Prop :=
  (holdsL c ∧ c.l "l" = t) ∨ (copyLive c ∧ c.l "nt" = t) ∨ (allocWin c ∧ c.l "nt" = t) ∨
  (tearing c ∧ c.l "fdt" = t)

/-- A table's size: FD_SMALL as made, FD_MAX once grown. -/
def Sz (x : Nat) : Prop := x = 64 ∨ x = 1024

/-- A storage the allocator has handed this CPU, in `ns`, that is no
table's yet: from the successful claim to the store that makes it a
table's, or to its giving back. -/
def sownN (c : Cpu) : Prop :=
  (c.pc = 10 ∧ c.l "sk" = 0) ∨ (c.pc = 58 ∧ c.l "sk" = 0) ∨ (c.pc = 89 ∧ c.l "sk" = 0) ∨
  (11 ≤ c.pc ∧ c.pc ≤ 18) ∨ (20 ≤ c.pc ∧ c.pc ≤ 27) ∨ c.pc = 30 ∨ c.pc = 33 ∨
  (59 ≤ c.pc ∧ c.pc ≤ 66) ∨ (68 ≤ c.pc ∧ c.pc ≤ 75) ∨ c.pc = 78 ∨ c.pc = 81 ∨
  (90 ≤ c.pc ∧ c.pc ≤ 97) ∨ (99 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 109 ∨ c.pc = 112 ∨
  ((c.pc = 31 ∨ c.pc = 32) ∧ c.l "nt" = 0) ∨ ((c.pc = 79 ∨ c.pc = 80) ∧ c.l "nt" = 0) ∨
  ((c.pc = 110 ∨ c.pc = 111) ∧ c.l "nt" = 0) ∨ (c.pc = 202 ∧ c.l "sk" = 0) ∨
  (c.pc = 344 ∧ c.l "sk" = 0) ∨ (c.pc = 496 ∧ c.l "sk" = 0) ∨ (c.pc = 570 ∧ c.l "sk" = 0) ∨
  (c.pc = 816 ∧ c.l "sk" = 0) ∨ (c.pc = 984 ∧ c.l "sk" = 0) ∨ (c.pc = 1056 ∧ c.l "sk" = 0) ∨
  (203 ≤ c.pc ∧ c.pc ≤ 210) ∨ (212 ≤ c.pc ∧ c.pc ≤ 225) ∨ (345 ≤ c.pc ∧ c.pc ≤ 352) ∨
  (354 ≤ c.pc ∧ c.pc ≤ 367) ∨ (497 ≤ c.pc ∧ c.pc ≤ 504) ∨ (506 ≤ c.pc ∧ c.pc ≤ 519) ∨
  (571 ≤ c.pc ∧ c.pc ≤ 578) ∨ (580 ≤ c.pc ∧ c.pc ≤ 593) ∨ (817 ≤ c.pc ∧ c.pc ≤ 824) ∨
  (826 ≤ c.pc ∧ c.pc ≤ 839) ∨ (985 ≤ c.pc ∧ c.pc ≤ 992) ∨ (994 ≤ c.pc ∧ c.pc ≤ 1007) ∨
  (1057 ≤ c.pc ∧ c.pc ≤ 1064) ∨ (1066 ≤ c.pc ∧ c.pc ≤ 1079)
/-- The storage a growth replaced, in `os`, no table's any more: from
the store that published the new one to its free. -/
def sownO (c : Cpu) : Prop := (226 ≤ c.pc ∧ c.pc ≤ 227) ∨ (368 ≤ c.pc ∧ c.pc ≤ 369) ∨ (520 ≤ c.pc ∧ c.pc ≤ 521) ∨
  (594 ≤ c.pc ∧ c.pc ≤ 595) ∨ (840 ≤ c.pc ∧ c.pc ≤ 841) ∨ (1008 ≤ c.pc ∧ c.pc ≤ 1009) ∨
  (1080 ≤ c.pc ∧ c.pc ≤ 1081)
/-- The storage of a table being freed, in `sl`: from the store that
took it out of the table to its free. -/
def sownS (c : Cpu) : Prop := c.pc = 727
/-- The storages in this CPU's hand: no table's, and no other CPU's
(`Inv.sexcl`, `Inv.spriv`). 0 is no storage. -/
def sown (c : Cpu) (x : Nat) : Prop :=
  x ≠ 0 ∧ ((sownN c ∧ c.l "ns" = x) ∨ (sownO c ∧ c.l "os" = x) ∨ (sownS c ∧ c.l "sl" = x))
/-- A growth has published `ns` and not yet the size: the storage is
the table's, and its slots beyond the old size are still this CPU's
to speak of. -/
def pubWin (c : Cpu) : Prop := c.pc = 226 ∨ c.pc = 368 ∨ c.pc = 520 ∨ c.pc = 594 ∨ c.pc = 840 ∨ c.pc = 1008 ∨ c.pc = 1080
/-- The storages whose words this CPU's clauses read. -/
def sreads (c : Cpu) (x : Nat) : Prop := sown c x ∨ (pubWin c ∧ c.l "ns" = x)

/-- The allocator's zeroing of `ns`: in its scan; with the slot, the
flag and the mark at `j` done; and done, until the storage is a
table's (a table made) or the copy into it begins (a growth). -/
def zLoop (c : Cpu) : Prop := (12 ≤ c.pc ∧ c.pc ≤ 17) ∨ (60 ≤ c.pc ∧ c.pc ≤ 65) ∨ (91 ≤ c.pc ∧ c.pc ≤ 96) ∨
  (204 ≤ c.pc ∧ c.pc ≤ 209) ∨ (346 ≤ c.pc ∧ c.pc ≤ 351) ∨ (498 ≤ c.pc ∧ c.pc ≤ 503) ∨
  (572 ≤ c.pc ∧ c.pc ≤ 577) ∨ (818 ≤ c.pc ∧ c.pc ≤ 823) ∨ (986 ≤ c.pc ∧ c.pc ≤ 991) ∨
  (1058 ≤ c.pc ∧ c.pc ≤ 1063)
def zP1 (c : Cpu) : Prop := (14 ≤ c.pc ∧ c.pc ≤ 16) ∨ (62 ≤ c.pc ∧ c.pc ≤ 64) ∨ (93 ≤ c.pc ∧ c.pc ≤ 95) ∨
  (206 ≤ c.pc ∧ c.pc ≤ 208) ∨ (348 ≤ c.pc ∧ c.pc ≤ 350) ∨ (500 ≤ c.pc ∧ c.pc ≤ 502) ∨
  (574 ≤ c.pc ∧ c.pc ≤ 576) ∨ (820 ≤ c.pc ∧ c.pc ≤ 822) ∨ (988 ≤ c.pc ∧ c.pc ≤ 990) ∨
  (1060 ≤ c.pc ∧ c.pc ≤ 1062)
def zP2 (c : Cpu) : Prop := (15 ≤ c.pc ∧ c.pc ≤ 16) ∨ (63 ≤ c.pc ∧ c.pc ≤ 64) ∨ (94 ≤ c.pc ∧ c.pc ≤ 95) ∨
  (207 ≤ c.pc ∧ c.pc ≤ 208) ∨ (349 ≤ c.pc ∧ c.pc ≤ 350) ∨ (501 ≤ c.pc ∧ c.pc ≤ 502) ∨
  (575 ≤ c.pc ∧ c.pc ≤ 576) ∨ (821 ≤ c.pc ∧ c.pc ≤ 822) ∨ (989 ≤ c.pc ∧ c.pc ≤ 990) ∨
  (1061 ≤ c.pc ∧ c.pc ≤ 1062)
def zP3 (c : Cpu) : Prop := c.pc = 16 ∨ c.pc = 64 ∨ c.pc = 95 ∨ c.pc = 208 ∨ c.pc = 350 ∨ c.pc = 502 ∨ c.pc = 576 ∨
  c.pc = 822 ∨ c.pc = 990 ∨ c.pc = 1062
def zFull (c : Cpu) : Prop := c.pc = 18 ∨ (20 ≤ c.pc ∧ c.pc ≤ 27) ∨ c.pc = 66 ∨ (68 ≤ c.pc ∧ c.pc ≤ 75) ∨ c.pc = 97 ∨
  (99 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 210 ∨ (212 ≤ c.pc ∧ c.pc ≤ 215) ∨ c.pc = 352 ∨
  (354 ≤ c.pc ∧ c.pc ≤ 357) ∨ c.pc = 504 ∨ (506 ≤ c.pc ∧ c.pc ≤ 509) ∨ c.pc = 578 ∨
  (580 ≤ c.pc ∧ c.pc ≤ 583) ∨ c.pc = 824 ∨ (826 ≤ c.pc ∧ c.pc ≤ 829) ∨ c.pc = 992 ∨
  (994 ≤ c.pc ∧ c.pc ≤ 997) ∨ c.pc = 1064 ∨ (1066 ≤ c.pc ∧ c.pc ≤ 1069)
/-- The scan's body: `j` is a slot of the storage. -/
def zBody (c : Cpu) : Prop := (13 ≤ c.pc ∧ c.pc ≤ 16) ∨ (61 ≤ c.pc ∧ c.pc ≤ 64) ∨ (92 ≤ c.pc ∧ c.pc ≤ 95) ∨
  (205 ≤ c.pc ∧ c.pc ≤ 208) ∨ (347 ≤ c.pc ∧ c.pc ≤ 350) ∨ (499 ≤ c.pc ∧ c.pc ≤ 502) ∨
  (573 ≤ c.pc ∧ c.pc ≤ 576) ∨ (819 ≤ c.pc ∧ c.pc ≤ 822) ∨ (987 ≤ c.pc ∧ c.pc ≤ 990) ∨
  (1059 ≤ c.pc ∧ c.pc ≤ 1062)
/-- The growth's copy into `ns`, to the store of the new size. -/
def cpyWin (c : Cpu) : Prop := (216 ≤ c.pc ∧ c.pc ≤ 226) ∨ (358 ≤ c.pc ∧ c.pc ≤ 368) ∨ (510 ≤ c.pc ∧ c.pc ≤ 520) ∨
  (584 ≤ c.pc ∧ c.pc ≤ 594) ∨ (830 ≤ c.pc ∧ c.pc ≤ 840) ∨ (998 ≤ c.pc ∧ c.pc ≤ 1008) ∨
  (1070 ≤ c.pc ∧ c.pc ≤ 1080)

/-- A file put at the compare-and-swap loop at `b` still holds its
reference: until the exchange succeeds. -/
def putHeld (c : Cpu) (b : Nat) : Prop :=
  c.pc = b ∨ c.pc = b + 1 ∨ c.pc = b + 3 ∨ c.pc = b + 4 ∨
  ((c.pc = b + 2 ∨ c.pc = b + 5) ∧ c.l "sn" ≠ c.l "ov")

/-- The round's drop of `pf` has happened. -/
def pfDropped (c : Cpu) : Prop := ((c.pc = 735 ∨ c.pc = 738) ∧ c.l "sn" = c.l "ov") ∨ c.pc = 739
/-- The round's drop of `pt` has happened. -/
def ptDropped (c : Cpu) : Prop := ((c.pc = 702 ∨ c.pc = 705) ∧ c.l "sn" = c.l "ov") ∨
    (706 ≤ c.pc ∧ c.pc ≤ 729)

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
  (if (c.pc = 166 ∧ c.l "ok" = 0) ∨ c.pc = 167 ∨ c.pc = 168 ∨ (c.pc = 934 ∧ c.l "ok" = 0) ∨ c.pc = 935 ∨
      (c.pc = 939 ∧ c.l "ok" = 0) ∨ c.pc = 940 then [c.l "nf"] else []) ++
  (if (169 ≤ c.pc ∧ c.pc ≤ 190) ∨ (196 ≤ c.pc ∧ c.pc ≤ 240) ∨ (c.pc = 241 ∧ 1024 ≤ c.l "r") ∨ c.pc = 243
   then [c.l "f"] else []) ++
  (if (268 ≤ c.pc ∧ c.pc ≤ 272) ∨ (768 ≤ c.pc ∧ c.pc ≤ 772) then [c.l "f"] else []) ++
  (if c.pc = 295 ∨ c.pc = 296 ∨ (298 ≤ c.pc ∧ c.pc ≤ 299) ∨ putHeld c 300 then [c.l "f"] else []) ++
  (if c.pc = 388 ∨ c.pc = 125 then [c.l "f"] else []) ++
  (if c.pc = 389 ∨ (391 ≤ c.pc ∧ c.pc ≤ 393) ∨ putHeld c 394 then [c.l "of"] else []) ++
  (if c.pc = 674 ∨ (680 ≤ c.pc ∧ c.pc ≤ 688) ∨ putHeld c 689 then [c.l "f"] else []) ++
  (if putHeld c 716 then [c.l "f"] else []) ++
  (if (c.pc = 619 ∧ c.l "ok" = 0) ∨ c.pc = 620 then [c.l "nf"] else []) ++
  (if 621 ≤ c.pc ∧ c.pc ≤ 636 then [c.l "f"] else []) ++
  (if (773 ≤ c.pc ∧ c.pc ≤ 776) ∨ putHeld c 777 ∨ (784 ≤ c.pc ∧ c.pc ≤ 804) ∨ (810 ≤ c.pc ∧ c.pc ≤ 854) ∨
      (c.pc = 855 ∧ 18446744073709547520 < c.l "r") ∨ putHeld c 856 ∨ (864 ≤ c.pc ∧ c.pc ≤ 914) ∨
      putHeld c 915 then [c.l "hf"] else []) ++
  (if (936 ≤ c.pc ∧ c.pc ≤ 942) ∨ putHeld c 943 ∨ ((c.pc = 950 ∨ c.pc = 952 ∨ c.pc = 1130 ∨ c.pc = 1144 ∨
    c.pc = 1145) ∧ c.l "pr" < 18446744073709547521) ∨
      (953 ≤ c.pc ∧ c.pc ≤ 1116) ∨ putHeld c 1117 ∨ putHeld c 1131 ∨ (1146 ≤ c.pc ∧ c.pc ≤ 1178) ∨
        putHeld c 1179 ∨
      (1193 ≤ c.pc ∧ c.pc ≤ 1212) then [c.l "fa"] else []) ++
  (if (941 ≤ c.pc ∧ c.pc ≤ 942) ∨ ((c.pc = 950 ∨ c.pc = 952 ∨ c.pc = 1130 ∨ c.pc = 1144 ∨
    c.pc = 1145) ∧ c.l "pr" < 18446744073709547521) ∨
      (953 ≤ c.pc ∧ c.pc ≤ 1122) ∨ putHeld c 1123 ∨ (1131 ≤ c.pc ∧ c.pc ≤ 1136) ∨ putHeld c 1137 ∨
      (1146 ≤ c.pc ∧ c.pc ≤ 1184) ∨ putHeld c 1185 ∨ (1193 ≤ c.pc ∧ c.pc ≤ 1229) then [c.l "fb"] else []) ++
  (if pfDropped c then [] else [c.l "pf"])

/-- The shares of tables a CPU holds: its own, the round's to drop, a
table it has just made or copied, a share it has just taken to offer. -/
def heldT (c : Cpu) : List Nat :=
  (if c.pc = 158 then [] else [c.l "tab"]) ++
  (if ptDropped c then [] else [c.l "pt"]) ++
  (if c.pc = 29 ∨ (31 ≤ c.pc ∧ c.pc ≤ 36) then [c.l "nt"] else []) ++
  (if c.pc = 77 ∨ (79 ≤ c.pc ∧ c.pc ≤ 84) ∨ c.pc = 108 ∨ (110 ≤ c.pc ∧ c.pc ≤ 133) ∨ ((c.pc = 134 ∨
    c.pc = 135) ∧ c.l "bx" ≠ 0) then [c.l "nt"] else []) ++
  (if c.pc = 144 ∨ ((c.pc = 145 ∨ c.pc = 146) ∧ c.l "bx" ≠ 0) then [c.l "tab"] else [])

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
  (if (486 ≤ c.pc ∧ c.pc ≤ 487) ∨ (974 ≤ c.pc ∧ c.pc ≤ 975) ∨ (1046 ≤ c.pc ∧ c.pc ≤ 1047)
   then [c.l "fdt" * 1024 + c.l "i"] else []) ++
  (if (c.pc = 488 ∨ c.pc = 535 ∨ c.pc = 976 ∨ c.pc = 1023 ∨ c.pc = 1048 ∨ c.pc = 1095) ∧ c.l "r" < 1024
   then [c.l "fdt" * 1024 + c.l "r"] else []) ++
  (if ((536 ≤ c.pc ∧ c.pc ≤ 635) ∨ (640 ≤ c.pc ∧ c.pc ≤ 650) ∨ (653 ≤ c.pc ∧ c.pc ≤ 654) ∨
       (1024 ≤ c.pc ∧ c.pc ≤ 1115) ∨ ((c.pc = 1130 ∨ c.pc = 1144 ∨
         c.pc = 1145) ∧ c.l "pr" < 18446744073709547521) ∨
       (1146 ≤ c.pc ∧ c.pc ≤ 1164) ∨ (1193 ≤ c.pc ∧ c.pc ≤ 1211)) ∧ c.l "ra" < 1024
   then [c.l "fdt" * 1024 + c.l "ra"] else []) ++
  (if 560 ≤ c.pc ∧ c.pc ≤ 561 then [c.l "fdt" * 1024 + c.l "i"] else []) ++
  (if (c.pc = 562 ∨ c.pc = 609) ∧ c.l "r" < 1024 then [c.l "fdt" * 1024 + c.l "r"] else []) ++
  (if ((610 ≤ c.pc ∧ c.pc ≤ 652) ∨ (1096 ≤ c.pc ∧ c.pc ≤ 1103) ∨
       ((c.pc = 1130 ∨ c.pc = 1144 ∨ c.pc = 1145) ∧ c.l "pr" < 18446744073709547521) ∨
       (1146 ≤ c.pc ∧ c.pc ≤ 1177) ∨ (1193 ≤ c.pc ∧ c.pc ≤ 1228)) ∧ c.l "rb" < 1024
   then [c.l "fdt" * 1024 + c.l "rb"] else [])

/-! ## The invariant -/

/-- Slots are counted below this bound: every table is below NT + 1. -/
def SB : Nat := (NT + 1) * FDMAX

/-- The per-CPU facts about its own locals, by pc. -/
structure LocOK (c : Cpu) : Prop where
  pcMax : c.pc ≤ 1250
  dead : c.pc ≠ 118 ∧ c.pc ≠ 49 ∧ c.pc ≠ 180 ∧ c.pc ≠ 195 ∧ c.pc ≠ 260 ∧ c.pc ≠ 288 ∧ c.pc ≠ 326 ∧
    c.pc ≠ 337 ∧ c.pc ≠ 418 ∧ c.pc ≠ 446 ∧ c.pc ≠ 669 ∧ c.pc ≠ 708 ∧ c.pc ≠ 384 ∧ c.pc ≠ 475 ∧
    c.pc ≠ 489 ∧ c.pc ≠ 549 ∧ c.pc ≠ 563 ∧ c.pc ≠ 632 ∧ c.pc ≠ 647 ∧ c.pc ≠ 760 ∧ c.pc ≠ 794 ∧ c.pc ≠ 809 ∧ c.pc ≠ 874 ∧ c.pc ≠ 897 ∧ c.pc ≠ 963 ∧ c.pc ≠ 977 ∧ c.pc ≠ 1035 ∧ c.pc ≠ 1049 ∧ c.pc ≠ 1112 ∧ c.pc ≠ 1161 ∧ c.pc ≠ 1174 ∧ c.pc ≠ 1208 ∧ c.pc ≠ 1225 ∧ c.pc ≠ 234 ∧ c.pc ≠ 376 ∧ c.pc ≠ 528 ∧ c.pc ≠ 602 ∧ c.pc ≠ 848 ∧ c.pc ≠ 1016 ∧ c.pc ≠ 1088 ∧ c.pc ≠ 1244
  bTab : c.l "tab" ≤ NT
  bPt : c.l "pt" ≤ NT
  bNt : c.l "nt" ≤ NT
  bFdt : c.l "fdt" ≤ NT
  bSrc : c.l "src" ≤ NT
  /-- The lock sites: `me` before the load of `self`, `self` through the loop. -/
  me : (c.pc = 44 ∨ c.pc = 175 ∨ c.pc = 255 ∨ c.pc = 283 ∨ c.pc = 321 ∨ c.pc = 413 ∨ c.pc = 441 ∨
    c.pc = 664 ∨ c.pc = 470 ∨ c.pc = 544 ∨ c.pc = 627 ∨ c.pc = 642 ∨ c.pc = 755 ∨ c.pc = 789 ∨ c.pc = 869 ∨
    c.pc = 892 ∨ c.pc = 958 ∨ c.pc = 1030 ∨ c.pc = 1107 ∨ c.pc = 1156 ∨ c.pc = 1169 ∨ c.pc = 1203 ∨
    c.pc = 1220 ∨ c.pc = 1239) → c.l "me" = c.id
  self : ((45 ≤ c.pc ∧ c.pc ≤ 50) ∨ (176 ≤ c.pc ∧ c.pc ≤ 181) ∨ (256 ≤ c.pc ∧ c.pc ≤ 261) ∨
    (284 ≤ c.pc ∧ c.pc ≤ 289) ∨ (322 ≤ c.pc ∧ c.pc ≤ 327) ∨ (414 ≤ c.pc ∧ c.pc ≤ 419) ∨
    (442 ≤ c.pc ∧ c.pc ≤ 447) ∨ (665 ≤ c.pc ∧ c.pc ≤ 670) ∨ (471 ≤ c.pc ∧ c.pc ≤ 476) ∨
    (545 ≤ c.pc ∧ c.pc ≤ 550) ∨ (628 ≤ c.pc ∧ c.pc ≤ 633) ∨ (643 ≤ c.pc ∧ c.pc ≤ 648) ∨
    (756 ≤ c.pc ∧ c.pc ≤ 761) ∨ (790 ≤ c.pc ∧ c.pc ≤ 795) ∨ (870 ≤ c.pc ∧ c.pc ≤ 875) ∨
    (893 ≤ c.pc ∧ c.pc ≤ 898) ∨ (959 ≤ c.pc ∧ c.pc ≤ 964) ∨ (1031 ≤ c.pc ∧ c.pc ≤ 1036) ∨
    (1108 ≤ c.pc ∧ c.pc ≤ 1113) ∨ (1157 ≤ c.pc ∧ c.pc ≤ 1162) ∨ (1170 ≤ c.pc ∧ c.pc ≤ 1175) ∨
    (1204 ≤ c.pc ∧ c.pc ≤ 1209) ∨ (1221 ≤ c.pc ∧ c.pc ≤ 1226) ∨ (1240 ≤ c.pc ∧ c.pc ≤ 1245)) →
    c.l "self" = c.id + 1
  /-- The lock is the table's. -/
  lSrc : (43 ≤ c.pc ∧ c.pc ≤ 131) → c.l "l" = c.l "src"
  lIn : ((174 ≤ c.pc ∧ c.pc ≤ 238) ∨ (788 ≤ c.pc ∧ c.pc ≤ 852)) → c.l "l" = c.l "fdt"
  lLu : ((254 ≤ c.pc ∧ c.pc ≤ 270) ∨ (754 ≤ c.pc ∧ c.pc ≤ 770)) → c.l "l" = c.l "fdt"
  lCl : (282 ≤ c.pc ∧ c.pc ≤ 298) → c.l "l" = c.l "fdt"
  lDp : (320 ≤ c.pc ∧ c.pc ≤ 392) → c.l "l" = c.l "fdt"
  lGc : ((412 ≤ c.pc ∧ c.pc ≤ 428) ∨ (868 ≤ c.pc ∧ c.pc ≤ 884)) → c.l "l" = c.l "fdt"
  lSc : ((440 ≤ c.pc ∧ c.pc ≤ 457) ∨ (891 ≤ c.pc ∧ c.pc ≤ 908)) → c.l "l" = c.l "fdt"
  lSz : (1238 ≤ c.pc ∧ c.pc ≤ 1247) → c.l "l" = c.l "fdt"
  lCe : (663 ≤ c.pc ∧ c.pc ≤ 687) → c.l "l" = c.l "fdt"
  /-- The table an operation is on is the CPU's own, and is one. -/
  srcTab : (42 ≤ c.pc ∧ c.pc ≤ 131) → c.l "src" = c.l "tab"
  fdtSh : c.pc = 143 → c.l "fdt" = c.l "tab"
  fdtIn : ((168 ≤ c.pc ∧ c.pc ≤ 240) ∨ (751 ≤ c.pc ∧ c.pc ≤ 920)) → c.l "fdt" = c.l "tab"
  fdtLu : ((250 ≤ c.pc ∧ c.pc ≤ 272) ∨ c.pc = 749 ∨ (751 ≤ c.pc ∧ c.pc ≤ 920)) → c.l "fdt" = c.l "tab"
  fdtCl : (278 ≤ c.pc ∧ c.pc ≤ 309) → c.l "fdt" = c.l "tab"
  fdtDp : (314 ≤ c.pc ∧ c.pc ≤ 403) → c.l "fdt" = c.l "tab"
  fdtGc : ((408 ≤ c.pc ∧ c.pc ≤ 430) ∨ (751 ≤ c.pc ∧ c.pc ≤ 920)) → c.l "fdt" = c.l "tab"
  fdtSc : ((435 ≤ c.pc ∧ c.pc ≤ 459) ∨ (751 ≤ c.pc ∧ c.pc ≤ 920)) → c.l "fdt" = c.l "tab"
  fdtSz : (1237 ≤ c.pc ∧ c.pc ≤ 1248) → c.l "fdt" = c.l "tab"
  fdtCe : (660 ≤ c.pc ∧ c.pc ≤ 697) → c.l "fdt" = c.l "tab"
  tabCp : (41 ≤ c.pc ∧ c.pc ≤ 138) → c.l "tab" ≠ 0
  tabSh : (142 ≤ c.pc ∧ c.pc ≤ 148) → c.l "tab" ≠ 0
  tabIn : ((163 ≤ c.pc ∧ c.pc ≤ 245) ∨ (751 ≤ c.pc ∧ c.pc ≤ 920)) → c.l "tab" ≠ 0
  tabLu : ((249 ≤ c.pc ∧ c.pc ≤ 273) ∨ (751 ≤ c.pc ∧ c.pc ≤ 920)) → c.l "tab" ≠ 0
  tabCl : (277 ≤ c.pc ∧ c.pc ≤ 309) → c.l "tab" ≠ 0
  tabDp : (313 ≤ c.pc ∧ c.pc ≤ 403) → c.l "tab" ≠ 0
  tabGc : ((407 ≤ c.pc ∧ c.pc ≤ 430) ∨ (751 ≤ c.pc ∧ c.pc ≤ 920)) → c.l "tab" ≠ 0
  tabSc : ((434 ≤ c.pc ∧ c.pc ≤ 459) ∨ (751 ≤ c.pc ∧ c.pc ≤ 920)) → c.l "tab" ≠ 0
  tabSz : (1236 ≤ c.pc ∧ c.pc ≤ 1248) → c.l "tab" ≠ 0
  tabCe : (659 ≤ c.pc ∧ c.pc ≤ 697) → c.l "tab" ≠ 0
  tabZ : ((6 ≤ c.pc ∧ c.pc ≤ 36) ∨ c.pc = 152) → c.l "tab" = 0
  fdtPt : (700 ≤ c.pc ∧ c.pc ≤ 728) → c.l "fdt" = c.l "pt"
  ptNZ : (699 ≤ c.pc ∧ c.pc ≤ 729) → c.l "pt" ≠ 0
  /-- The round's drops are empty outside their windows. -/
  ptZ : (c.pc ≤ 135 ∨ (140 ≤ c.pc ∧ c.pc ≤ 146) ∨ (150 ≤ c.pc ∧ c.pc ≤ 157) ∨ (161 ≤ c.pc ∧ c.pc ≤ 697) ∨
    730 ≤ c.pc) → c.l "pt" = 0
  pfZ : (c.pc ≤ 243 ∨ (247 ≤ c.pc ∧ c.pc ≤ 272) ∨ (275 ≤ c.pc ∧ c.pc ≤ 697) ∨ 740 ≤ c.pc) → c.l "pf" = 0
  /-- A table being made or copied is one. -/
  ntNZ : ((24 ≤ c.pc ∧ c.pc ≤ 29) ∨ (72 ≤ c.pc ∧ c.pc ≤ 77) ∨ (103 ≤ c.pc ∧ c.pc ≤ 108) ∨
    (119 ≤ c.pc ∧ c.pc ≤ 131)) →
    c.l "nt" ≠ 0
  /-- Indices in range. -/
  iCp1 : (121 ≤ c.pc ∧ c.pc ≤ 130) → c.l "i" ≤ 1024
  iCp2 : (122 ≤ c.pc ∧ c.pc ≤ 129) → c.l "i" < 1024
  minfdB : ((173 ≤ c.pc ∧ c.pc ≤ 184) ∨ (787 ≤ c.pc ∧ c.pc ≤ 798)) → c.l "minfd" < 1024
  iIn1 : ((185 ≤ c.pc ∧ c.pc ≤ 237) ∨ (799 ≤ c.pc ∧ c.pc ≤ 851)) → c.l "i" ≤ 1024
  iIn2 : ((186 ≤ c.pc ∧ c.pc ≤ 196) ∨ (800 ≤ c.pc ∧ c.pc ≤ 810)) → c.l "i" < 1024
  fdLu : ((253 ≤ c.pc ∧ c.pc ≤ 270) ∨ (753 ≤ c.pc ∧ c.pc ≤ 770)) → c.l "fd" < 1024
  fdCl : (281 ≤ c.pc ∧ c.pc ≤ 298) → c.l "fd" < 1024
  fdDp : (319 ≤ c.pc ∧ c.pc ≤ 392) → c.l "oldfd" < 1024 ∧ c.l "newfd" < 1024
  fdGc : ((411 ≤ c.pc ∧ c.pc ≤ 428) ∨ (867 ≤ c.pc ∧ c.pc ≤ 884)) → c.l "fd" < 1024
  fdSc : ((439 ≤ c.pc ∧ c.pc ≤ 457) ∨ (890 ≤ c.pc ∧ c.pc ≤ 908)) → c.l "fd" < 1024
  iCe1 : (661 ≤ c.pc ∧ c.pc ≤ 696) → c.l "i" ≤ 1024
  iCe2 : (675 ≤ c.pc ∧ c.pc ≤ 682) → c.l "i" < 1024
  iTd1 : (712 ≤ c.pc ∧ c.pc ≤ 728) → c.l "i" ≤ 1024
  iTd2 : (713 ≤ c.pc ∧ c.pc ≤ 724) → c.l "i" < 1024
  iTd3 : (726 ≤ c.pc ∧ c.pc ≤ 728) → c.l "n" ≤ c.l "i"
  /-- install's result. -/
  rIn : ((172 ≤ c.pc ∧ c.pc ≤ 192) ∨ (196 ≤ c.pc ∧ c.pc ≤ 232) ∨ (235 ≤ c.pc ∧ c.pc ≤ 239) ∨ (786 ≤ c.pc ∧ c.pc ≤ 806) ∨
    (810 ≤ c.pc ∧ c.pc ≤ 846) ∨ (849 ≤ c.pc ∧ c.pc ≤ 853)) → c.l "r" = 2 ^ 64 - 24
  rIn2 : (c.pc = 194 ∨ c.pc = 808 ∨ c.pc = 976 ∨ c.pc = 1048) → c.l "r" < 1024
  /-- exec's close: nothing taken inside the scan, then the slot's file. -/
  fCe0 : (675 ≤ c.pc ∧ c.pc ≤ 678) → c.l "f" = 0
  fCeS : c.pc = 679 → c.l "f" = c.l "s"
  /-- The round's file drop puts `pf`. -/
  fPf : (733 ≤ c.pc ∧ c.pc ≤ 738) → c.l "f" = c.l "pf"
  /-- A file made is one of the test's. -/
  nfB : ((165 ≤ c.pc ∧ c.pc ≤ 168) ∨ (618 ≤ c.pc ∧ c.pc ≤ 620) ∨ (933 ≤ c.pc ∧ c.pc ≤ 935) ∨
    (938 ≤ c.pc ∧ c.pc ≤ 940)) → 1 ≤ c.l "nf" ∧ c.l "nf" ≤ NF
  nfC : (c.pc = 164 ∨ c.pc = 617 ∨ c.pc = 932 ∨ c.pc = 937) → c.l "nf" < NF
  /-- lookup's file before the range check. -/
  fLu0 : ((252 ≤ c.pc ∧ c.pc ≤ 264) ∨ (752 ≤ c.pc ∧ c.pc ≤ 764)) → c.l "f" = 0
  /-- An offer the box refused. -/
  bxNZ : (c.pc = 135 ∨ c.pc = 146) → c.l "bx" ≠ 0
  /-- The reserving operation: the table, the locks, the indices. -/
  lR1 : ((469 ≤ c.pc ∧ c.pc ≤ 532) ∨ (957 ≤ c.pc ∧ c.pc ≤ 1020) ∨
    (1029 ≤ c.pc ∧ c.pc ≤ 1092)) → c.l "l" = c.l "fdt"
  lR2 : (543 ≤ c.pc ∧ c.pc ≤ 606) → c.l "l" = c.l "fdt"
  lCm : ((626 ≤ c.pc ∧ c.pc ≤ 638) ∨ (1202 ≤ c.pc ∧ c.pc ≤ 1214) ∨
    (1219 ≤ c.pc ∧ c.pc ≤ 1231)) → c.l "l" = c.l "fdt"
  lUr : ((641 ≤ c.pc ∧ c.pc ≤ 651) ∨ (1106 ≤ c.pc ∧ c.pc ≤ 1116) ∨ (1155 ≤ c.pc ∧ c.pc ≤ 1165) ∨
    (1168 ≤ c.pc ∧ c.pc ≤ 1178)) → c.l "l" = c.l "fdt"
  fdtRs : ((464 ≤ c.pc ∧ c.pc ≤ 656) ∨ c.pc = 924 ∨ (927 ≤ c.pc ∧ c.pc ≤ 1144) ∨
    (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → c.l "fdt" = c.l "tab"
  tabRs : ((463 ≤ c.pc ∧ c.pc ≤ 656) ∨ (927 ≤ c.pc ∧ c.pc ≤ 1144) ∨
    (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → c.l "tab" ≠ 0
  minfdR1 : ((468 ≤ c.pc ∧ c.pc ≤ 479) ∨ (956 ≤ c.pc ∧ c.pc ≤ 967) ∨
    (1028 ≤ c.pc ∧ c.pc ≤ 1039)) → c.l "minfd" < 1024
  minfdR2 : (542 ≤ c.pc ∧ c.pc ≤ 553) → c.l "minfd" < 1024
  iR1a : ((480 ≤ c.pc ∧ c.pc ≤ 531) ∨ (968 ≤ c.pc ∧ c.pc ≤ 1019) ∨ (1040 ≤ c.pc ∧ c.pc ≤ 1091)) → c.l "i" ≤ 1024
  iR1b : ((481 ≤ c.pc ∧ c.pc ≤ 490) ∨ (969 ≤ c.pc ∧ c.pc ≤ 978) ∨ (1041 ≤ c.pc ∧ c.pc ≤ 1050)) → c.l "i" < 1024
  iR2a : (554 ≤ c.pc ∧ c.pc ≤ 605) → c.l "i" ≤ 1024
  iR2b : (555 ≤ c.pc ∧ c.pc ≤ 564) → c.l "i" < 1024
  /-- A reserve's result: EMFILE until a slot is marked. -/
  rR1 : ((467 ≤ c.pc ∧ c.pc ≤ 486) ∨ (490 ≤ c.pc ∧ c.pc ≤ 526) ∨ (529 ≤ c.pc ∧ c.pc ≤ 533) ∨ (955 ≤ c.pc ∧ c.pc ≤ 974) ∨
    (978 ≤ c.pc ∧ c.pc ≤ 1014) ∨ (1017 ≤ c.pc ∧ c.pc ≤ 1021) ∨ (1027 ≤ c.pc ∧ c.pc ≤ 1046) ∨
    (1050 ≤ c.pc ∧ c.pc ≤ 1086) ∨ (1089 ≤ c.pc ∧ c.pc ≤ 1093)) → c.l "r" = 2 ^ 64 - 24
  rR2 : ((541 ≤ c.pc ∧ c.pc ≤ 560) ∨ (564 ≤ c.pc ∧ c.pc ≤ 600) ∨ (603 ≤ c.pc ∧ c.pc ≤ 607)) → c.l "r" = 2 ^ 64 - 24
  /-- No second slot until the second reserve answers. -/
  rbNo : (465 ≤ c.pc ∧ c.pc ≤ 609) → c.l "rb" = 1024
  /-- The first slot is one while it is held, and is the one finished. -/
  raB : ((537 ≤ c.pc ∧ c.pc ≤ 610) ∨ (612 ≤ c.pc ∧ c.pc ≤ 652) ∨ (1025 ≤ c.pc ∧ c.pc ≤ 1129) ∨
    (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → c.l "ra" < 1024
  fdRa : ((613 ≤ c.pc ∧ c.pc ≤ 652) ∨ (1105 ≤ c.pc ∧ c.pc ≤ 1116) ∨ (1154 ≤ c.pc ∧ c.pc ≤ 1165) ∨
    (1199 ≤ c.pc ∧ c.pc ≤ 1214)) → c.l "fd" = c.l "ra"
  /-- The second slot has moved to `ra`, or there was none, once the
  first is done with. -/
  rbHead : c.pc = 611 → (c.l "ra" < 1024 ∨ c.l "rb" = 1024)
  rbEnd : c.pc = 654 → c.l "rb" = 1024
  /-- No file until one is made. -/
  fRs0 : (614 ≤ c.pc ∧ c.pc ≤ 620) → c.l "f" = 0
  /-- The round's first choice, until its second. -/
  opB : (4 ≤ c.pc ∧ c.pc ≤ 741) → c.l "op" < 13
  /-- The thirteenth operation: no file looked up, or the file held
  is the one the install hands on. -/
  hfZ : c.pc = 774 → c.l "hf" = 0
  hfNZ : (775 ≤ c.pc ∧ c.pc ≤ 920) → c.l "hf" ≠ 0
  fHf : ((773 ≤ c.pc ∧ c.pc ≤ 776) ∨ (784 ≤ c.pc ∧ c.pc ≤ 851)) → c.l "f" = c.l "hf"
  /-- The fourteenth: a reserve answers a slot or an error; past a
  failed reserve its answer is an error, and so is the result of a
  call that keeps no slot; with result 0 both slots are kept. -/
  rvE : (c.pc = 1023 ∨ c.pc = 1095) → (c.l "r" < 1024 ∨ 18446744073709547521 ≤ c.l "r")
  raE : c.pc = 1024 → (c.l "ra" < 1024 ∨ 18446744073709547521 ≤ c.l "ra")
  rbE : c.pc = 1096 → (c.l "rb" < 1024 ∨ 18446744073709547521 ≤ c.l "rb")
  raErr : (1131 ≤ c.pc ∧ c.pc ≤ 1143) → 18446744073709547521 ≤ c.l "ra"
  rbErr : (1104 ≤ c.pc ∧ c.pc ≤ 1129) → 18446744073709547521 ≤ c.l "rb"
  prErr : (c.pc = 926 ∨ c.pc = 930) → 18446744073709547521 ≤ c.l "pr"
  pr0 : (c.pc = 942 ∨ c.pc = 1103) → c.l "pr" = 0
  rbB : ((1097 ≤ c.pc ∧ c.pc ≤ 1103) ∨ (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → c.l "rb" < 1024
  fdRb : ((1167 ≤ c.pc ∧ c.pc ≤ 1178) ∨ (1216 ≤ c.pc ∧ c.pc ≤ 1231)) → c.l "fd" = c.l "rb"
  fFa : (1200 ≤ c.pc ∧ c.pc ≤ 1212) → c.l "f" = c.l "fa"
  fFb : (1217 ≤ c.pc ∧ c.pc ≤ 1229) → c.l "f" = c.l "fb"
  /-- The two files made are files, while the operation has them. -/
  faNZ : ((936 ≤ c.pc ∧ c.pc ≤ 950) ∨ (953 ≤ c.pc ∧ c.pc ≤ 1129) ∨ (1131 ≤ c.pc ∧ c.pc ≤ 1143) ∨
    (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → 1 ≤ c.l "fa"
  fbNZ : ((941 ≤ c.pc ∧ c.pc ≤ 942) ∨ (953 ≤ c.pc ∧ c.pc ≤ 1129) ∨ (1131 ≤ c.pc ∧ c.pc ≤ 1143) ∨
    (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → 1 ≤ c.l "fb"
  mkB : (c.pc = 950 ∨ c.pc = 952) → (18446744073709547521 ≤ c.l "pr" ∨ (1 ≤ c.l "fa" ∧ 1 ≤ c.l "fb"))
  /-- The record names the table, the slots and the files, from its
  keeping on. -/
  kT : ((1098 ≤ c.pc ∧ c.pc ≤ 1103) ∨ (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → c.l "kT" = c.l "fdt"
  kA : ((1099 ≤ c.pc ∧ c.pc ≤ 1103) ∨ (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → c.l "kA" = c.l "ra"
  kB : ((1100 ≤ c.pc ∧ c.pc ≤ 1103) ∨ (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → c.l "kB" = c.l "rb"
  kRd : ((1101 ≤ c.pc ∧ c.pc ≤ 1103) ∨ (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → c.l "kRd" = c.l "fa"
  kWr : ((1102 ≤ c.pc ∧ c.pc ≤ 1103) ∨ (1146 ≤ c.pc ∧ c.pc ≤ 1232)) → c.l "kWr" = c.l "fb"
  /-- Where the ways out of the first half meet: an error, or both
  slots held in the CPU's own table and the record of them kept. -/
  jB : (c.pc = 1130 ∨ c.pc = 1144 ∨ c.pc = 1145) →
    (18446744073709547521 ≤ c.l "pr" ∨
      (c.l "fdt" = c.l "tab" ∧ c.l "tab" ≠ 0 ∧ c.l "ra" < 1024 ∧ c.l "rb" < 1024 ∧
      c.l "kT" = c.l "fdt" ∧ c.l "kA" = c.l "ra" ∧ c.l "kB" = c.l "rb" ∧ c.l "kRd" = c.l "fa" ∧
      c.l "kWr" = c.l "fb" ∧ 1 ≤ c.l "fa" ∧ 1 ≤ c.l "fb"))
  /-- The table's size and the indices below it; the allocator's and
  the growth's scans. -/
  nV : ((53 ≤ c.pc ∧ c.pc ≤ 116) ∨ (119 ≤ c.pc ∧ c.pc ≤ 131) ∨ (184 ≤ c.pc ∧ c.pc ≤ 192) ∨
    (196 ≤ c.pc ∧ c.pc ≤ 231) ∨ (235 ≤ c.pc ∧ c.pc ≤ 238) ∨ (264 ≤ c.pc ∧ c.pc ≤ 270) ∨
    (292 ≤ c.pc ∧ c.pc ≤ 298) ∨ (330 ≤ c.pc ∧ c.pc ≤ 335) ∨ (338 ≤ c.pc ∧ c.pc ≤ 373) ∨
    (377 ≤ c.pc ∧ c.pc ≤ 381) ∨ (385 ≤ c.pc ∧ c.pc ≤ 392) ∨ (422 ≤ c.pc ∧ c.pc ≤ 428) ∨
    (450 ≤ c.pc ∧ c.pc ≤ 457) ∨ (479 ≤ c.pc ∧ c.pc ≤ 486) ∨ (490 ≤ c.pc ∧ c.pc ≤ 525) ∨
    (529 ≤ c.pc ∧ c.pc ≤ 532) ∨ (553 ≤ c.pc ∧ c.pc ≤ 560) ∨ (564 ≤ c.pc ∧ c.pc ≤ 599) ∨
    (603 ≤ c.pc ∧ c.pc ≤ 606) ∨ (673 ≤ c.pc ∧ c.pc ≤ 687) ∨ (711 ≤ c.pc ∧ c.pc ≤ 728) ∨
    (764 ≤ c.pc ∧ c.pc ≤ 770) ∨ (798 ≤ c.pc ∧ c.pc ≤ 806) ∨ (810 ≤ c.pc ∧ c.pc ≤ 845) ∨
    (849 ≤ c.pc ∧ c.pc ≤ 852) ∨ (878 ≤ c.pc ∧ c.pc ≤ 884) ∨ (901 ≤ c.pc ∧ c.pc ≤ 908) ∨
    (967 ≤ c.pc ∧ c.pc ≤ 974) ∨ (978 ≤ c.pc ∧ c.pc ≤ 1013) ∨ (1017 ≤ c.pc ∧ c.pc ≤ 1020) ∨
    (1039 ≤ c.pc ∧ c.pc ≤ 1046) ∨ (1050 ≤ c.pc ∧ c.pc ≤ 1085) ∨ (1089 ≤ c.pc ∧ c.pc ≤ 1092)) →
    (c.l "n" = 64 ∨ c.l "n" = 1024)
  iLtN : ((122 ≤ c.pc ∧ c.pc ≤ 129) ∨ (187 ≤ c.pc ∧ c.pc ≤ 191) ∨ c.pc = 196 ∨ (482 ≤ c.pc ∧ c.pc ≤ 485) ∨
    c.pc = 490 ∨ (556 ≤ c.pc ∧ c.pc ≤ 559) ∨ c.pc = 564 ∨ (675 ≤ c.pc ∧ c.pc ≤ 682) ∨ c.pc = 685 ∨
    (713 ≤ c.pc ∧ c.pc ≤ 724) ∨ (801 ≤ c.pc ∧ c.pc ≤ 805) ∨ c.pc = 810 ∨
    (970 ≤ c.pc ∧ c.pc ≤ 973) ∨ c.pc = 978 ∨ (1042 ≤ c.pc ∧ c.pc ≤ 1045) ∨ c.pc = 1050) →
    c.l "i" < c.l "n"
  fdLtN : ((265 ≤ c.pc ∧ c.pc ≤ 269) ∨ (293 ≤ c.pc ∧ c.pc ≤ 296) ∨ (423 ≤ c.pc ∧ c.pc ≤ 427) ∨
    (451 ≤ c.pc ∧ c.pc ≤ 456) ∨ (765 ≤ c.pc ∧ c.pc ≤ 769) ∨ (879 ≤ c.pc ∧ c.pc ≤ 883) ∨
    (902 ≤ c.pc ∧ c.pc ≤ 907)) →
    c.l "fd" < c.l "n"
  oldLtN : (c.pc = 331) → c.l "oldfd" < c.l "n"
  newLtN : (c.pc = 339 ∨ (379 ≤ c.pc ∧ c.pc ≤ 380) ∨ (385 ≤ c.pc ∧ c.pc ≤ 391)) → c.l "newfd" < c.l "n"
  zJ : zLoop c → c.l "j" ≤ 1024
  zJ2 : zBody c → c.l "j" < 1024
  zJ3 : (c.pc = 18 ∨ c.pc = 66 ∨ c.pc = 97 ∨ c.pc = 210 ∨ c.pc = 352 ∨ c.pc = 504 ∨ c.pc = 578 ∨
    c.pc = 824 ∨ c.pc = 992 ∨ c.pc = 1064) → c.l "j" = 1024
  nsB : ((8 ≤ c.pc ∧ c.pc ≤ 35) ∨ (56 ≤ c.pc ∧ c.pc ≤ 83) ∨ (87 ≤ c.pc ∧ c.pc ≤ 114) ∨
    (200 ≤ c.pc ∧ c.pc ≤ 229) ∨ (342 ≤ c.pc ∧ c.pc ≤ 371) ∨ (494 ≤ c.pc ∧ c.pc ≤ 523) ∨
    (568 ≤ c.pc ∧ c.pc ≤ 597) ∨ (814 ≤ c.pc ∧ c.pc ≤ 843) ∨ (982 ≤ c.pc ∧ c.pc ≤ 1011) ∨
    (1054 ≤ c.pc ∧ c.pc ≤ 1083)) →
    c.l "ns" ≤ NS
  nsNZ : ((9 ≤ c.pc ∧ c.pc ≤ 18) ∨ (22 ≤ c.pc ∧ c.pc ≤ 35) ∨ (57 ≤ c.pc ∧ c.pc ≤ 66) ∨
    (70 ≤ c.pc ∧ c.pc ≤ 83) ∨ (88 ≤ c.pc ∧ c.pc ≤ 97) ∨ (101 ≤ c.pc ∧ c.pc ≤ 114) ∨
    (201 ≤ c.pc ∧ c.pc ≤ 210) ∨ (214 ≤ c.pc ∧ c.pc ≤ 229) ∨ (343 ≤ c.pc ∧ c.pc ≤ 352) ∨
    (356 ≤ c.pc ∧ c.pc ≤ 371) ∨ (495 ≤ c.pc ∧ c.pc ≤ 504) ∨ (508 ≤ c.pc ∧ c.pc ≤ 523) ∨
    (569 ≤ c.pc ∧ c.pc ≤ 578) ∨ (582 ≤ c.pc ∧ c.pc ≤ 597) ∨ (815 ≤ c.pc ∧ c.pc ≤ 824) ∨
    (828 ≤ c.pc ∧ c.pc ≤ 843) ∨ (983 ≤ c.pc ∧ c.pc ≤ 992) ∨ (996 ≤ c.pc ∧ c.pc ≤ 1011) ∨
    (1055 ≤ c.pc ∧ c.pc ≤ 1064) ∨ (1068 ≤ c.pc ∧ c.pc ≤ 1083)) →
    c.l "ns" ≠ 0
  nSmall : ((198 ≤ c.pc ∧ c.pc ≤ 226) ∨ (340 ≤ c.pc ∧ c.pc ≤ 368) ∨ (492 ≤ c.pc ∧ c.pc ≤ 520) ∨
    (566 ≤ c.pc ∧ c.pc ≤ 594) ∨ (812 ≤ c.pc ∧ c.pc ≤ 840) ∨ (980 ≤ c.pc ∧ c.pc ≤ 1008) ∨
    (1052 ≤ c.pc ∧ c.pc ≤ 1080)) →
    c.l "n" = 64
  gJ : ((216 ≤ c.pc ∧ c.pc ≤ 225) ∨ (358 ≤ c.pc ∧ c.pc ≤ 367) ∨ (510 ≤ c.pc ∧ c.pc ≤ 519) ∨
    (584 ≤ c.pc ∧ c.pc ≤ 593) ∨ (830 ≤ c.pc ∧ c.pc ≤ 839) ∨ (998 ≤ c.pc ∧ c.pc ≤ 1007) ∨
    (1070 ≤ c.pc ∧ c.pc ≤ 1079)) →
    c.l "j" ≤ 64
  gJ2 : ((217 ≤ c.pc ∧ c.pc ≤ 223) ∨ (359 ≤ c.pc ∧ c.pc ≤ 365) ∨ (511 ≤ c.pc ∧ c.pc ≤ 517) ∨
    (585 ≤ c.pc ∧ c.pc ≤ 591) ∨ (831 ≤ c.pc ∧ c.pc ≤ 837) ∨ (999 ≤ c.pc ∧ c.pc ≤ 1005) ∨
    (1071 ≤ c.pc ∧ c.pc ≤ 1077)) →
    c.l "j" < 64
  gJ3 : (c.pc = 225 ∨ c.pc = 367 ∨ c.pc = 519 ∨ c.pc = 593 ∨ c.pc = 839 ∨ c.pc = 1007 ∨ c.pc = 1079) → c.l "j" = 64
  lGr : ((198 ≤ c.pc ∧ c.pc ≤ 236) ∨ (340 ≤ c.pc ∧ c.pc ≤ 378) ∨ (492 ≤ c.pc ∧ c.pc ≤ 530) ∨
    (566 ≤ c.pc ∧ c.pc ≤ 604) ∨ (812 ≤ c.pc ∧ c.pc ≤ 850) ∨ (980 ≤ c.pc ∧ c.pc ≤ 1018) ∨
    (1052 ≤ c.pc ∧ c.pc ≤ 1090)) →
    c.l "l" = c.l "fdt"
  /-- The allocator has no table before its claim; the growth has not
  succeeded before its last store, and its failure answers ENOMEM;
  the copy of a small table is at the small size. -/
  ntZ0 : ((7 ≤ c.pc ∧ c.pc ≤ 21) ∨ (55 ≤ c.pc ∧ c.pc ≤ 69) ∨ (86 ≤ c.pc ∧ c.pc ≤ 100)) → c.l "nt" = 0
  grZ : ((199 ≤ c.pc ∧ c.pc ≤ 227) ∨ (341 ≤ c.pc ∧ c.pc ≤ 369) ∨ (493 ≤ c.pc ∧ c.pc ≤ 521) ∨
    (567 ≤ c.pc ∧ c.pc ≤ 595) ∨ (813 ≤ c.pc ∧ c.pc ≤ 841) ∨ (981 ≤ c.pc ∧ c.pc ≤ 1009) ∨
    (1053 ≤ c.pc ∧ c.pc ≤ 1081)) →
    c.l "gr" = 0
  grErr : (c.pc = 233 ∨ c.pc = 375 ∨ c.pc = 527 ∨ c.pc = 601 ∨ c.pc = 847 ∨ c.pc = 1015 ∨
    c.pc = 1087) →
    c.l "r" = 18446744073709551604
  nSm : (85 ≤ c.pc ∧ c.pc ≤ 114) → c.l "n" ≤ 64
  slNZ : ((52 ≤ c.pc ∧ c.pc ≤ 116) ∨ (119 ≤ c.pc ∧ c.pc ≤ 131) ∨ (183 ≤ c.pc ∧ c.pc ≤ 192) ∨
    (196 ≤ c.pc ∧ c.pc ≤ 225) ∨ (236 ≤ c.pc ∧ c.pc ≤ 238) ∨ (263 ≤ c.pc ∧ c.pc ≤ 270) ∨
    (291 ≤ c.pc ∧ c.pc ≤ 298) ∨ (329 ≤ c.pc ∧ c.pc ≤ 335) ∨ (338 ≤ c.pc ∧ c.pc ≤ 367) ∨
    (378 ≤ c.pc ∧ c.pc ≤ 381) ∨ (385 ≤ c.pc ∧ c.pc ≤ 392) ∨ (421 ≤ c.pc ∧ c.pc ≤ 428) ∨
    (449 ≤ c.pc ∧ c.pc ≤ 457) ∨ (478 ≤ c.pc ∧ c.pc ≤ 486) ∨ (490 ≤ c.pc ∧ c.pc ≤ 519) ∨
    (530 ≤ c.pc ∧ c.pc ≤ 532) ∨ (552 ≤ c.pc ∧ c.pc ≤ 560) ∨ (564 ≤ c.pc ∧ c.pc ≤ 593) ∨
    (604 ≤ c.pc ∧ c.pc ≤ 606) ∨ (635 ≤ c.pc ∧ c.pc ≤ 638) ∨ (650 ≤ c.pc ∧ c.pc ≤ 651) ∨
    (672 ≤ c.pc ∧ c.pc ≤ 687) ∨ (710 ≤ c.pc ∧ c.pc ≤ 726) ∨ (763 ≤ c.pc ∧ c.pc ≤ 770) ∨
    (797 ≤ c.pc ∧ c.pc ≤ 806) ∨ (810 ≤ c.pc ∧ c.pc ≤ 839) ∨ (850 ≤ c.pc ∧ c.pc ≤ 852) ∨
    (877 ≤ c.pc ∧ c.pc ≤ 884) ∨ (900 ≤ c.pc ∧ c.pc ≤ 908) ∨ (966 ≤ c.pc ∧ c.pc ≤ 974) ∨
    (978 ≤ c.pc ∧ c.pc ≤ 1007) ∨ (1018 ≤ c.pc ∧ c.pc ≤ 1020) ∨ (1038 ≤ c.pc ∧ c.pc ≤ 1046) ∨
    (1050 ≤ c.pc ∧ c.pc ≤ 1079) ∨ (1090 ≤ c.pc ∧ c.pc ≤ 1092) ∨ (1115 ≤ c.pc ∧ c.pc ≤ 1116) ∨
    (1164 ≤ c.pc ∧ c.pc ≤ 1165) ∨ (1177 ≤ c.pc ∧ c.pc ≤ 1178) ∨ (1211 ≤ c.pc ∧ c.pc ≤ 1214) ∨
    (1228 ≤ c.pc ∧ c.pc ≤ 1231)) →
    c.l "sl" ≠ 0

/-- The per-CPU facts about shared words: the CPU's `current`, the
lock it holds, and what a CPU with a stake in a table knows of it. -/
structure GlobOK (g : Store) (c : Cpu) : Prop where
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  holds : holdsL c → g "owner" (c.l "l") = c.id + 1
  /-- The copy's new table: one share, and empty above the scan. -/
  cpRefs : copyLive c → g "refs" (c.l "nt") = 1
  cpFresh0 : (c.pc = 77 ∨ (79 ≤ c.pc ∧ c.pc ≤ 84) ∨ c.pc = 108 ∨ (110 ≤ c.pc ∧ c.pc ≤ 120)) → c.l "nt" ≠ 0 →
    ∀ j, j < 1024 → g "slot" (c.l "nt" * 1024 + j) = 0
  cpFreshA : ((121 ≤ c.pc ∧ c.pc ≤ 125) ∨
    c.pc = 130) → ∀ j, c.l "i" ≤ j → j < 1024 → g "slot" (c.l "nt" * 1024 + j) = 0
  cpFreshB : (126 ≤ c.pc ∧ c.pc ≤ 129) → ∀ j, c.l "i" < j → j < 1024 → g "slot" (c.l "nt" * 1024 + j) = 0
  cpSrc : (123 ≤ c.pc ∧ c.pc ≤ 124) → g "slot" (c.l "src" * 1024 + c.l "i") = c.l "f"
  /-- A table being made: allocated, no share, empty. -/
  alT : allocWin c → g "tlive" (c.l "nt") = 1 ∧ g "refs" (c.l "nt") = 0 ∧
    ∀ j, j < 1024 → g "slot" (c.l "nt" * 1024 + j) = 0
  /-- What the lock holder read. -/
  inS : ((188 ≤ c.pc ∧ c.pc ≤ 189) ∨
    (802 ≤ c.pc ∧ c.pc ≤ 803)) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "s"
  inZ : (c.pc = 190 ∨ c.pc = 804) → g "slot" (c.l "fdt" * 1024 + c.l "i") = 0
  luF : ((266 ≤ c.pc ∧ c.pc ≤ 267) ∨
    (766 ≤ c.pc ∧ c.pc ≤ 767)) → g "slot" (c.l "fdt" * 1024 + c.l "fd") = c.l "f"
  clF : c.pc = 294 → g "slot" (c.l "fdt" * 1024 + c.l "fd") = c.l "f"
  dpF : (c.pc = 332 ∨ (c.pc = 334 ∧ c.l "f" ≠ 0) ∨ (338 ≤ c.pc ∧ c.pc ≤ 373) ∨ (377 ≤ c.pc ∧ c.pc ≤ 381) ∨
    (385 ≤ c.pc ∧ c.pc ≤ 387)) →
    g "slot" (c.l "fdt" * 1024 + c.l "oldfd") = c.l "f"
  dpO : (386 ≤ c.pc ∧ c.pc ≤ 388) → g "slot" (c.l "fdt" * 1024 + c.l "newfd") = c.l "of"
  ceS : (676 ≤ c.pc ∧ c.pc ≤ 679) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "s"
  /-- The table being closed: no share, allocated, emptied below the scan. -/
  tdTop : tearing c → g "refs" (c.l "fdt") = 0 ∧ g "tlive" (c.l "fdt") = 1
  tdZero : (712 ≤ c.pc ∧ c.pc ≤ 728) → ∀ j, j < c.l "i" → g "slot" (c.l "fdt" * 1024 + j) = 0
  tdF : (714 ≤ c.pc ∧ c.pc ≤ 715) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "f"
  tdCur : (716 ≤ c.pc ∧ c.pc ≤ 724) → g "slot" (c.l "fdt" * 1024 + c.l "i") = 0
  /-- What the lock holder read of a mark, and the slot it may take:
  empty and not reserved. -/
  inRv : (c.pc = 189 ∨ c.pc = 803) → g "resv" (c.l "fdt" * 1024 + c.l "i") = c.l "rv"
  inRZ : (c.pc = 190 ∨ c.pc = 804) → g "resv" (c.l "fdt" * 1024 + c.l "i") = 0
  dpRv : c.pc = 380 → g "resv" (c.l "fdt" * 1024 + c.l "newfd") = c.l "rv"
  dpRZ : (385 ≤ c.pc ∧ c.pc ≤ 388) → g "resv" (c.l "fdt" * 1024 + c.l "newfd") = 0
  r1S : ((483 ≤ c.pc ∧ c.pc ≤ 484) ∨ (971 ≤ c.pc ∧ c.pc ≤ 972) ∨
    (1043 ≤ c.pc ∧ c.pc ≤ 1044)) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "s"
  r1Rv : (c.pc = 484 ∨ c.pc = 972 ∨ c.pc = 1044) → g "resv" (c.l "fdt" * 1024 + c.l "i") = c.l "rv"
  r1SZ : (c.pc = 485 ∨ c.pc = 973 ∨ c.pc = 1045) → g "slot" (c.l "fdt" * 1024 + c.l "i") = 0
  r1RZ : (c.pc = 485 ∨ c.pc = 973 ∨ c.pc = 1045) → g "resv" (c.l "fdt" * 1024 + c.l "i") = 0
  r2S : (557 ≤ c.pc ∧ c.pc ≤ 558) → g "slot" (c.l "fdt" * 1024 + c.l "i") = c.l "s"
  r2Rv : c.pc = 558 → g "resv" (c.l "fdt" * 1024 + c.l "i") = c.l "rv"
  r2SZ : c.pc = 559 → g "slot" (c.l "fdt" * 1024 + c.l "i") = 0
  r2RZ : c.pc = 559 → g "resv" (c.l "fdt" * 1024 + c.l "i") = 0
  /-- The commit, its mark gone: the slot still empty, as it was
  while reserved. -/
  cmSZ : (c.pc = 636 ∨ c.pc = 1212 ∨ c.pc = 1229) → g "slot" (c.l "fdt" * 1024 + c.l "fd") = 0
  cmRZ : (c.pc = 636 ∨ c.pc = 1212 ∨ c.pc = 1229) → g "resv" (c.l "fdt" * 1024 + c.l "fd") = 0
  /-- The storage and the size a section has loaded are the table's;
  the storages in hand; the allocator's zeroing; the growth's copy. -/
  slF : ((183 ≤ c.pc ∧ c.pc ≤ 192) ∨ (196 ≤ c.pc ∧ c.pc ≤ 225) ∨ (236 ≤ c.pc ∧ c.pc ≤ 238) ∨
    (263 ≤ c.pc ∧ c.pc ≤ 270) ∨ (291 ≤ c.pc ∧ c.pc ≤ 298) ∨ (329 ≤ c.pc ∧ c.pc ≤ 335) ∨
    (338 ≤ c.pc ∧ c.pc ≤ 367) ∨ (378 ≤ c.pc ∧ c.pc ≤ 381) ∨ (385 ≤ c.pc ∧ c.pc ≤ 392) ∨
    (421 ≤ c.pc ∧ c.pc ≤ 428) ∨ (449 ≤ c.pc ∧ c.pc ≤ 457) ∨ (478 ≤ c.pc ∧ c.pc ≤ 486) ∨
    (490 ≤ c.pc ∧ c.pc ≤ 519) ∨ (530 ≤ c.pc ∧ c.pc ≤ 532) ∨ (552 ≤ c.pc ∧ c.pc ≤ 560) ∨
    (564 ≤ c.pc ∧ c.pc ≤ 593) ∨ (604 ≤ c.pc ∧ c.pc ≤ 606) ∨ (635 ≤ c.pc ∧ c.pc ≤ 638) ∨
    (650 ≤ c.pc ∧ c.pc ≤ 651) ∨ (672 ≤ c.pc ∧ c.pc ≤ 687) ∨ (710 ≤ c.pc ∧ c.pc ≤ 726) ∨
    (763 ≤ c.pc ∧ c.pc ≤ 770) ∨ (797 ≤ c.pc ∧ c.pc ≤ 806) ∨ (810 ≤ c.pc ∧ c.pc ≤ 839) ∨
    (850 ≤ c.pc ∧ c.pc ≤ 852) ∨ (877 ≤ c.pc ∧ c.pc ≤ 884) ∨ (900 ≤ c.pc ∧ c.pc ≤ 908) ∨
    (966 ≤ c.pc ∧ c.pc ≤ 974) ∨ (978 ≤ c.pc ∧ c.pc ≤ 1007) ∨ (1018 ≤ c.pc ∧ c.pc ≤ 1020) ∨
    (1038 ≤ c.pc ∧ c.pc ≤ 1046) ∨ (1050 ≤ c.pc ∧ c.pc ≤ 1079) ∨ (1090 ≤ c.pc ∧ c.pc ≤ 1092) ∨
    (1115 ≤ c.pc ∧ c.pc ≤ 1116) ∨ (1164 ≤ c.pc ∧ c.pc ≤ 1165) ∨ (1177 ≤ c.pc ∧ c.pc ≤ 1178) ∨
    (1211 ≤ c.pc ∧ c.pc ≤ 1214) ∨ (1228 ≤ c.pc ∧ c.pc ≤ 1231)) →
    g "stor" (c.l "fdt") = c.l "sl"
  slS : ((52 ≤ c.pc ∧ c.pc ≤ 116) ∨ (119 ≤ c.pc ∧ c.pc ≤ 131)) → g "stor" (c.l "src") = c.l "sl"
  capF : ((184 ≤ c.pc ∧ c.pc ≤ 192) ∨ (196 ≤ c.pc ∧ c.pc ≤ 226) ∨ (237 ≤ c.pc ∧ c.pc ≤ 238) ∨
    (264 ≤ c.pc ∧ c.pc ≤ 270) ∨ (292 ≤ c.pc ∧ c.pc ≤ 298) ∨ (330 ≤ c.pc ∧ c.pc ≤ 335) ∨
    (338 ≤ c.pc ∧ c.pc ≤ 368) ∨ (379 ≤ c.pc ∧ c.pc ≤ 381) ∨ (385 ≤ c.pc ∧ c.pc ≤ 392) ∨
    (422 ≤ c.pc ∧ c.pc ≤ 428) ∨ (450 ≤ c.pc ∧ c.pc ≤ 457) ∨ (479 ≤ c.pc ∧ c.pc ≤ 486) ∨
    (490 ≤ c.pc ∧ c.pc ≤ 520) ∨ (531 ≤ c.pc ∧ c.pc ≤ 532) ∨ (553 ≤ c.pc ∧ c.pc ≤ 560) ∨
    (564 ≤ c.pc ∧ c.pc ≤ 594) ∨ (605 ≤ c.pc ∧ c.pc ≤ 606) ∨ (673 ≤ c.pc ∧ c.pc ≤ 687) ∨
    (711 ≤ c.pc ∧ c.pc ≤ 728) ∨ (764 ≤ c.pc ∧ c.pc ≤ 770) ∨ (798 ≤ c.pc ∧ c.pc ≤ 806) ∨
    (810 ≤ c.pc ∧ c.pc ≤ 840) ∨ (851 ≤ c.pc ∧ c.pc ≤ 852) ∨ (878 ≤ c.pc ∧ c.pc ≤ 884) ∨
    (901 ≤ c.pc ∧ c.pc ≤ 908) ∨ (967 ≤ c.pc ∧ c.pc ≤ 974) ∨ (978 ≤ c.pc ∧ c.pc ≤ 1008) ∨
    (1019 ≤ c.pc ∧ c.pc ≤ 1020) ∨ (1039 ≤ c.pc ∧ c.pc ≤ 1046) ∨ (1050 ≤ c.pc ∧ c.pc ≤ 1080) ∨
    (1091 ≤ c.pc ∧ c.pc ≤ 1092)) →
    g "cap" (c.l "fdt") = c.l "n"
  capS : ((53 ≤ c.pc ∧ c.pc ≤ 116) ∨ (119 ≤ c.pc ∧ c.pc ≤ 131)) → g "cap" (c.l "src") = c.l "n"
  /-- fd_size's answer is the table's size from its load to the release. -/
  szR : c.pc = 1247 → g "cap" (c.l "fdt") = c.l "r"
  nsL : sownN c → c.l "ns" ≠ 0 → g "slive" (c.l "ns") = 1 ∧ c.l "ns" ≤ NS
  osL : sownO c → c.l "os" ≠ 0 ∧ g "slive" (c.l "os") = 1
  slL : sownS c → c.l "sl" ≠ 0 ∧ g "slive" (c.l "sl") = 1
  zAll : zLoop c → ∀ x, x < c.l "j" → g "pslot" (c.l "ns" * 1024 + x) = 0 ∧ g "pclx" (c.l "ns" * 1024 + x) = 0 ∧
      g "prsv" (c.l "ns" * 1024 + x) = 0
  z1 : zP1 c → g "pslot" (c.l "ns" * 1024 + c.l "j") = 0
  z2 : zP2 c → g "pclx" (c.l "ns" * 1024 + c.l "j") = 0
  z3 : zP3 c → g "prsv" (c.l "ns" * 1024 + c.l "j") = 0
  zDone : zFull c → c.l "ns" ≠ 0 → ∀ x, x < 1024 → g "pslot" (c.l "ns" * 1024 + x) = 0 ∧ g "pclx" (c.l "ns" * 1024 + x) = 0 ∧
      g "prsv" (c.l "ns" * 1024 + x) = 0
  alCap : ((27 ≤ c.pc ∧ c.pc ≤ 28) ∨ (75 ≤ c.pc ∧ c.pc ≤ 76) ∨ (106 ≤ c.pc ∧ c.pc ≤ 107)) →
    (g "cap" (c.l "nt") = 64 ∨ g "cap" (c.l "nt") = 1024)
  alCapB : (75 ≤ c.pc ∧ c.pc ≤ 76) → g "cap" (c.l "nt") = 1024
  alCapS : (106 ≤ c.pc ∧ c.pc ≤ 107) → g "cap" (c.l "nt") = 64
  alStor : (c.pc = 28 ∨ c.pc = 76 ∨ c.pc = 107) → g "stor" (c.l "nt") = c.l "ns"
  alStor0 : ((c.pc = 25 ∧ c.l "ok" = 0) ∨ (c.pc = 73 ∧ c.l "ok" = 0) ∨ (c.pc = 104 ∧ c.l "ok" = 0) ∨
    (26 ≤ c.pc ∧ c.pc ≤ 27) ∨ (74 ≤ c.pc ∧ c.pc ≤ 75) ∨ (105 ≤ c.pc ∧ c.pc ≤ 106)) →
    g "stor" (c.l "nt") = 0
  gOs : ((215 ≤ c.pc ∧ c.pc ≤ 225) ∨ (357 ≤ c.pc ∧ c.pc ≤ 367) ∨ (509 ≤ c.pc ∧ c.pc ≤ 519) ∨
    (583 ≤ c.pc ∧ c.pc ≤ 593) ∨ (829 ≤ c.pc ∧ c.pc ≤ 839) ∨ (997 ≤ c.pc ∧ c.pc ≤ 1007) ∨
    (1069 ≤ c.pc ∧ c.pc ≤ 1079)) →
    g "stor" (c.l "fdt") = c.l "os" ∧ c.l "os" ≠ 0
  gNs : ((226 ≤ c.pc ∧ c.pc ≤ 229) ∨ (368 ≤ c.pc ∧ c.pc ≤ 371) ∨ (520 ≤ c.pc ∧ c.pc ≤ 523) ∨
    (594 ≤ c.pc ∧ c.pc ≤ 597) ∨ (840 ≤ c.pc ∧ c.pc ≤ 843) ∨ (1008 ≤ c.pc ∧ c.pc ≤ 1011) ∨
    (1080 ≤ c.pc ∧ c.pc ≤ 1083) ∨ (c.pc = 230 ∧ c.l "gr" ≠ 0) ∨ (c.pc = 372 ∧ c.l "gr" ≠ 0) ∨
    (c.pc = 524 ∧ c.l "gr" ≠ 0) ∨ (c.pc = 598 ∧ c.l "gr" ≠ 0) ∨ (c.pc = 844 ∧ c.l "gr" ≠ 0) ∨
    (c.pc = 1012 ∧ c.l "gr" ≠ 0) ∨ (c.pc = 1084 ∧ c.l "gr" ≠ 0) ∨ c.pc = 235 ∨ c.pc = 377 ∨
    c.pc = 529 ∨ c.pc = 603 ∨ c.pc = 849 ∨ c.pc = 1017 ∨ c.pc = 1089) →
    g "stor" (c.l "fdt") = c.l "ns"
  pbNs : pubWin c → g "stor" (c.l "fdt") = c.l "ns"
  grCap : ((227 ≤ c.pc ∧ c.pc ≤ 229) ∨ (369 ≤ c.pc ∧ c.pc ≤ 371) ∨ (521 ≤ c.pc ∧ c.pc ≤ 523) ∨
    (595 ≤ c.pc ∧ c.pc ≤ 597) ∨ (841 ≤ c.pc ∧ c.pc ≤ 843) ∨ (1009 ≤ c.pc ∧ c.pc ≤ 1011) ∨
    (1081 ≤ c.pc ∧ c.pc ≤ 1083) ∨ (c.pc = 230 ∧ c.l "gr" ≠ 0) ∨ (c.pc = 372 ∧ c.l "gr" ≠ 0) ∨
    (c.pc = 524 ∧ c.l "gr" ≠ 0) ∨ (c.pc = 598 ∧ c.l "gr" ≠ 0) ∨ (c.pc = 844 ∧ c.l "gr" ≠ 0) ∨
    (c.pc = 1012 ∧ c.l "gr" ≠ 0) ∨ (c.pc = 1084 ∧ c.l "gr" ≠ 0) ∨ (235 ≤ c.pc ∧ c.pc ≤ 236) ∨
    (377 ≤ c.pc ∧ c.pc ≤ 378) ∨ (529 ≤ c.pc ∧ c.pc ≤ 530) ∨ (603 ≤ c.pc ∧ c.pc ≤ 604) ∨
    (849 ≤ c.pc ∧ c.pc ≤ 850) ∨ (1017 ≤ c.pc ∧ c.pc ≤ 1018) ∨ (1089 ≤ c.pc ∧ c.pc ≤ 1090)) →
    g "cap" (c.l "fdt") = 1024
  gCap : ((198 ≤ c.pc ∧ c.pc ≤ 226) ∨ (340 ≤ c.pc ∧ c.pc ≤ 368) ∨ (492 ≤ c.pc ∧ c.pc ≤ 520) ∨
    (566 ≤ c.pc ∧ c.pc ≤ 594) ∨ (812 ≤ c.pc ∧ c.pc ≤ 840) ∨ (980 ≤ c.pc ∧ c.pc ≤ 1008) ∨
    (1052 ≤ c.pc ∧ c.pc ≤ 1080)) →
    g "cap" (c.l "fdt") = 64
  cAll : ((216 ≤ c.pc ∧ c.pc ≤ 225) ∨ (358 ≤ c.pc ∧ c.pc ≤ 367) ∨ (510 ≤ c.pc ∧ c.pc ≤ 519) ∨
    (584 ≤ c.pc ∧ c.pc ≤ 593) ∨ (830 ≤ c.pc ∧ c.pc ≤ 839) ∨ (998 ≤ c.pc ∧ c.pc ≤ 1007) ∨
    (1070 ≤ c.pc ∧ c.pc ≤ 1079)) →
    ∀ x, x < c.l "j" → g "pslot" (c.l "ns" * 1024 + x) = g "slot" (c.l "fdt" * 1024 + x) ∧
      g "pclx" (c.l "ns" * 1024 + x) = g "cloex" (c.l "fdt" * 1024 + x) ∧
      g "prsv" (c.l "ns" * 1024 + x) = g "resv" (c.l "fdt" * 1024 + x)
  cHi : cpyWin c → ∀ x, 64 ≤ x → x < 1024 → g "pslot" (c.l "ns" * 1024 + x) = 0 ∧ g "pclx" (c.l "ns" * 1024 + x) = 0 ∧
      g "prsv" (c.l "ns" * 1024 + x) = 0
  cGf : (c.pc = 218 ∨ c.pc = 360 ∨ c.pc = 512 ∨ c.pc = 586 ∨ c.pc = 832 ∨ c.pc = 1000 ∨ c.pc = 1072) → g "slot" (c.l "fdt" * 1024 + c.l "j") = c.l "gf"
  c1 : ((219 ≤ c.pc ∧ c.pc ≤ 223) ∨ (361 ≤ c.pc ∧ c.pc ≤ 365) ∨ (513 ≤ c.pc ∧ c.pc ≤ 517) ∨
    (587 ≤ c.pc ∧ c.pc ≤ 591) ∨ (833 ≤ c.pc ∧ c.pc ≤ 837) ∨ (1001 ≤ c.pc ∧ c.pc ≤ 1005) ∨
    (1073 ≤ c.pc ∧ c.pc ≤ 1077)) →
    g "pslot" (c.l "ns" * 1024 + c.l "j") = g "slot" (c.l "fdt" * 1024 + c.l "j")
  cGe : (c.pc = 220 ∨ c.pc = 362 ∨ c.pc = 514 ∨ c.pc = 588 ∨ c.pc = 834 ∨ c.pc = 1002 ∨ c.pc = 1074) → g "cloex" (c.l "fdt" * 1024 + c.l "j") = c.l "ge"
  c2 : ((221 ≤ c.pc ∧ c.pc ≤ 223) ∨ (363 ≤ c.pc ∧ c.pc ≤ 365) ∨ (515 ≤ c.pc ∧ c.pc ≤ 517) ∨
    (589 ≤ c.pc ∧ c.pc ≤ 591) ∨ (835 ≤ c.pc ∧ c.pc ≤ 837) ∨ (1003 ≤ c.pc ∧ c.pc ≤ 1005) ∨
    (1075 ≤ c.pc ∧ c.pc ≤ 1077)) →
    g "pclx" (c.l "ns" * 1024 + c.l "j") = g "cloex" (c.l "fdt" * 1024 + c.l "j")
  cGv : (c.pc = 222 ∨ c.pc = 364 ∨ c.pc = 516 ∨ c.pc = 590 ∨ c.pc = 836 ∨ c.pc = 1004 ∨ c.pc = 1076) → g "resv" (c.l "fdt" * 1024 + c.l "j") = c.l "gv"
  c3 : (c.pc = 223 ∨ c.pc = 365 ∨ c.pc = 517 ∨ c.pc = 591 ∨ c.pc = 837 ∨ c.pc = 1005 ∨ c.pc = 1077) →
    g "prsv" (c.l "ns" * 1024 + c.l "j") = g "resv" (c.l "fdt" * 1024 + c.l "j")
  cpNsl : (120 ≤ c.pc ∧ c.pc ≤ 131) → g "stor" (c.l "nt") = c.l "nsl" ∧ c.l "nsl" ≠ 0
  cpCap : copyLive c → c.l "n" ≤ g "cap" (c.l "nt") ∧ g "stor" (c.l "nt") ≠ 0
  tdInit : tearing c → c.pc ≤ 726 →
    (g "cap" (c.l "fdt") = 64 ∨ g "cap" (c.l "fdt") = 1024) ∧ g "stor" (c.l "fdt") ≠ 0
  tdZeroC : (712 ≤ c.pc ∧ c.pc ≤ 728) → ∀ x, x < c.l "i" → g "cloex" (c.l "fdt" * 1024 + x) = 0
  tdCurC : c.pc = 724 → g "cloex" (c.l "fdt" * 1024 + c.l "i") = 0
  tdStor0 : (727 ≤ c.pc ∧ c.pc ≤ 728) → g "stor" (c.l "fdt") = 0
  cmCap : (c.pc = 636 ∨ c.pc = 1212 ∨ c.pc = 1229) → c.l "fd" < g "cap" (c.l "fdt")
  cmCap2 : (c.pc = 637 ∨ c.pc = 1213 ∨ c.pc = 1230) → c.l "fd" < g "cap" (c.l "fdt")

/-- The shared words a CPU's `GlobOK` reads. -/
def readsAt (c : Cpu) (w : String) (i : Nat) : Prop :=
  (w = "current" ∧ 1 ≤ c.pc ∧ i = c.id) ∨
  (w = "owner" ∧ holdsL c ∧ i = c.l "l") ∨
  (w = "slot" ∧ ∃ t, stake c t ∧ t * 1024 ≤ i ∧ i < t * 1024 + 1024) ∨
  (w = "refs" ∧ ((copyLive c ∧ i = c.l "nt") ∨ (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt"))) ∨
  (w = "tlive" ∧ ((allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt"))) ∨
  (w = "resv" ∧ ∃ t, stake c t ∧ t * 1024 ≤ i ∧ i < t * 1024 + 1024) ∨
  (w = "cloex" ∧ ∃ t, stake c t ∧ t * 1024 ≤ i ∧ i < t * 1024 + 1024) ∨
  (w = "cap" ∧ stake c i) ∨ (w = "stor" ∧ stake c i) ∨ (w = "slive" ∧ sown c i) ∨
  ((w = "pslot" ∨ w = "pclx" ∨ w = "prsv") ∧ ∃ x, sreads c x ∧ x * 1024 ≤ i ∧ i < x * 1024 + 1024)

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
  /-- A table's size. Its slots and marks from the size up are
  empty: a descriptor at or beyond the size names nothing and is
  nobody's, so a growth has only the slots below the old size to
  copy. -/
  capZ : ∀ t j, s.g "cap" t ≤ j → j < 1024 →
    s.g "slot" (t * 1024 + j) = 0 ∧ s.g "resv" (t * 1024 + j) = 0
  /-- A table with a share has a size and a storage. -/
  tinit : ∀ t, 1 ≤ t → 1 ≤ s.g "refs" t → Sz (s.g "cap" t) ∧ s.g "stor" t ≠ 0
  /-- A table not allocated has no storage. -/
  deadS : ∀ t, 1 ≤ t → t ≤ NT → s.g "tlive" t = 0 → s.g "stor" t = 0
  /-- The storages. One in a CPU's hand is in no other's (`sexcl`)
  and is no table's (`spriv`); no two tables have one storage
  (`sinj`); a table's storage is out (`storL`): so a storage is
  freed by the one CPU that took it out of its table, once, and no
  table's slots are in a freed storage. -/
  sexcl : ∀ c c' x, c ≠ c' → sown (s.cpu c) x → sown (s.cpu c') x → False
  spriv : ∀ c x t, sown (s.cpu c) x → s.g "stor" t ≠ x
  sinj : ∀ t t', t ≠ t' → s.g "stor" t ≠ 0 → s.g "stor" t ≠ s.g "stor" t'
  storL : ∀ t, s.g "stor" t ≠ 0 → s.g "slive" (s.g "stor" t) = 1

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
  loc := fun c => by constructor <;> simp [init, NT, NF, zLoop, zBody]
  glob := fun c => by
    constructor <;> simp [init, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive, allocWin, tearing,
      sownN, sownO, sownS, zLoop, zP1, zP2, zP3, zFull, cpyWin]
  excl := fun c c' t _ h _ => by
    simp [stake, init, holdsL, hCp, hIn, hLu, hCl, hDp, hGc, hSc, hCe, hR1, hR2, hCm, hUr, hSz, copyLive, allocWin, tearing] at h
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
  capZ := fun _ _ _ _ => by simp [init]
  tinit := fun _ _ h => by simp [init] at h
  deadS := fun _ _ _ _ => by simp [init]
  sexcl := fun c _ x _ h _ => by
    simp [sown, sownN, sownO, sownS, init] at h
  spriv := fun c x _ h => by
    simp [sown, sownN, sownO, sownS, init] at h
  sinj := fun _ _ _ h => by simp [init] at h
  storL := fun _ h => by simp [init] at h

end Files.Fdg
