-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Count
import model.Tactics
import concurrency.adaptive_spec

/-!
# proc/mm.lean

The mm's reference count (proc/INVARIANTS.md, "One mm a space";
PLAN.md, m6 and p7): the program, emitted as proc/mm.c by
proc/mm_gen.lean. An mm is a counted record: a space, the adaptive
lock under which that space's memory calls run, and their
bookkeeping. This module is the four functions of the count and the
callers' events around them, written in `model/Lang.lean`;
proc/mm_inv.lean states the invariant, proc/mm_step.lean proves it
of every reachable state, proc/mm_thm.lean has the theorems.

    mm_new(S, E)  a record from the allocator, one reference, over
                  space S and optional executable vnode E (NULL for
                  init's bootstrap mm), whose references become the
                  mm's.
    mm_fork(mm)   a record from the allocator; then, in one section
                  of mm's lock, a space that shares mm's pages
                  (space_fork), mm's executable vnode taken with one
                  more reference (vnode_get) if non-NULL, and mm's
                  bookkeeping copied; the record freed again if no
                  space was to be had.
    mm_get(mm)    one more reference.
    mm_put(mm)    one fewer. The last detaches the executable and
                  space, releases the space and mapping pins, puts
                  the executable if present and frees the record.

What the module calls and does not emit, each a contract, the file
that implements it trusted (arch/x86_64/INVARIANTS.md,
"proc/mm_alloc.c"): `mm_alloc` (a record nobody names, allocated,
with no space, its lock free, one reference; or none) and `mm_free`
(the record given back; in the model its count is cleared too, a
dead record reading zero where the C's memory is not read at all);
`mm_account_copy` (the bookkeeping's words, source to copy: a label
in the model, which has no such words);  `mm_fork_space`
(copy mapping pins and fork the space or fail), `mm_release_space`
(put the space and drop mapping pins) and, in the test, vm's
`space_create` and `space_put`. Mapping pins are external holders
in this count model. The
lock is the adaptive lock through its specification
(concurrency/adaptive_spec.lean): `l` is the mm, by a ghost
assignment.

The model's words: `refs`, `mspace` (`mm->space`), `mexe` (`mm->exe`)
and `mlive` (the allocator's view: 1 while allocated) per mm; `slive`
per space (1 while it has its reference); `vcnt` (`v->refs`) and
`vext` (references to the vnode held outside the mm subsystem: open
files, cwd/root, mounts, path walks) per vnode; and the callers':
`gmm` (`p->mm`) and `gnt` (`p->nthreads`) per group, and `tbox`, the
one thread record of the test. Mms are 1..NM, spaces 1..NS, groups
1..NG, vnodes 1..NV. And `gex` per group, the mark of an exec past
its point of no return (`p->exec_pending`).

## The test: the callers

A CPU is a thread of group `g`, or no thread (`g` 0). proc/proc.c,
proc/exec.c and proc/sys.c are trusted C and are not emitted from
this; what the test does is what the proof assumes of them, and
proc/INVARIANTS.md lists it as what they must keep.

* CPU 0, until it has (`bt`): the kernel starts init
  (proc_start_init): a space, its mm, a group over it with one
  thread, which the CPU becomes.
* A CPU that is no thread takes up the thread in `tbox`, if one was
  made runnable there, and is a thread of its group from then.
* A thread makes a memory call (proc/sys.c's mm_lock and mm_unlock
  around a call's body): the group's mm read under no lock, its lock
  taken and released.
* A thread clones (do_clone). The thread record first (thread_alloc:
  `tbox` reserved). With CLONE_THREAD the new thread is counted in
  the caller's group and takes no reference. Otherwise the caller's
  mm, read under no lock, is shared (mm_get) or copied (mm_fork);
  then the clone may fail (the descriptor table or the filesystem
  context not to be had: `fl`; or no group record: the slot taken),
  and the reference it took is put; or a new group takes the
  reference (proc_new: the group's mm word from NULL) and is entered
  with one thread to come. Last the thread is made runnable (`tbox`
  named with its group), or the record given back.
* A thread execs (proc/exec.c): a space and its mm made first, with
  nothing changed if either is not to be had. A build failure
  after mm_new takes the extra local edge proved by exec_abort in
  mm_thm.lean, to the lost-race put. Otherwise the point of no
  return (proc_exec_sole_thread): it takes the group's mark, or,
  the mark another thread's, puts the mm it made and changes
  nothing; with the mark it waits until the group's count of
  threads is one (the others leave by their own exits), clears the
  mark, stores the new mm as the group's with no lock and puts the
  old one.
* A thread exits (proc_thread_exit): the group's count of threads
  goes down by one, and the thread that takes it to zero takes the
  mm off the group. Its put is after.

A reference to put is put once, at the end of the round (`pt`), as
the callers put after their sections.

proc_lock is not in the model. Each of its sections in the callers
that the model has is one atomic instruction here, in the callers'
order (the count of threads up, down; the last thread's exchange of
`p->mm` for NULL; a new group's first words; an exec's test and set
of its group's mark, a compare-and-swap, and its clearing of it, an
exchange: the C tests the count of threads and clears the mark in
one section, the model in two instructions), so every run of the
callers under the lock is a run of the model, and the model asks
less of them than they give: that these updates are atomic.

What the model does not have: the bookkeeping and the page tables
(proc/mm_calls.lean has the calls under the lock;
vm/space_trim_sim.py the tables); the reason a thread leaves when
another execs (the kick; a thread here exits when it chooses to,
the exec'er that did not get the mark among them, so the theorems
are of safety: that one thread of a group at most waits,
`one_exec`, not that its wait ends); the other two ways a group
leaves, exit_group and a fatal signal, which the C tests with the
mark; a group record's life
after its last thread (the zombie, the reap: the slot is free again
once its mm word is NULL).

Assumptions beyond the model. The semantics is sequentially
consistent; the program has no plain store (`storeFree`,
proc/mm_thm.lean), so its x86-TSO runs are these. A count does not
wrap (the C's are 64-bit; a count is never decremented from zero,
proved). One thread per CPU. `choose` models the callers and the
allocators; a `call`'s text names the function whose body is the
inlined statement (model/Lang.lean). The lock's real bodies have
private locals (`m`, `t`, `w`, `b` and others,
concurrency/adaptive_spec.lean), which is why the mm is `mm` here
and in the C.
-/

set_option warningAsError true

namespace Proc.Mm
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Constants and words -/

/-- Mms are 1..NM in the test, spaces 1..NS, groups 1..NG, vnodes 1..NV. -/
def NM : Nat := 3
def NS : Nat := 3
def NG : Nat := 3
def NV : Nat := 2

def NONE : Expr := .sym "NULL" 0
/-- `tbox` reserved: a thread record had from thread_alloc and not
yet a thread. -/
def RSV : Expr := .lit (NG + 1)

/-- An mm's count of references: the groups that share it. -/
def refsOf (m : Expr) : Ref := Ref.at "refs" m
/-- An mm's space (`mm->space`), and its reference to it. -/
def spaceOf (m : Expr) : Ref := Ref.at "mspace" m
/-- An mm's executable vnode (`mm->exe`), and its reference to it (0: NULL). -/
def exeOf (m : Expr) : Ref := Ref.at "mexe" m
/-- The allocator's view of an mm: 1 while it is allocated. -/
def mliveOf (m : Expr) : Ref := Ref.at "mlive" m
/-- A space: 1 while it has its one reference. -/
def sliveOf (s : Expr) : Ref := Ref.at "slive" s
/-- A vnode's reference count (`v->refs`). -/
def vcntOf (x : Expr) : Ref := Ref.at "vcnt" x
/-- References to a vnode held outside the mm subsystem (open files,
cwd/root, mounts, walks): other holders never take `vcnt` below what
they hold. -/
def vextOf (x : Expr) : Ref := Ref.at "vext" x
/-- A group's mm (`p->mm`) and its count of threads. -/
def gmmOf (g : Expr) : Ref := Ref.at "gmm" g
def gntOf (g : Expr) : Ref := Ref.at "gnt" g
/-- A group's mark (`p->exec_pending`): 1 while a thread of it is past
its exec's point of no return and has not yet switched. -/
def gexOf (g : Expr) : Ref := Ref.at "gex" g
/-- The test's thread record: 0 free, RSV had and not yet a thread,
else the group of a thread made runnable and not yet on a CPU. -/
def boxR : Ref := Ref.scalar "tbox"

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def v (x : String) : Expr := .var x

/-! ## The program -/

/-- Take mm `t`'s lock: the model's lock index `l` is the mm (a ghost
assignment: the C names the lock by its address). -/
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

/-- `n = mm_alloc()`, the trusted allocator (proc/mm_alloc.c): a
record not allocated, made live with one reference and no space; or
none. -/
def allocBody : Stmt := seqs [
  .choose "n" (.lit (NM + 1)),
  .ite (.ne (v "n") (.lit 0))
    (seqs [.cas "ok" (mliveOf (v "n")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0))
             (.xchg "_" (refsOf (v "n")) (.lit 1))
             (.assign "n" (.lit 0))])
    .skip]

/-- `mm_free(x)`, the allocator's: the record given back. -/
def freeBody (x : String) : Stmt := .call s!"mm_free({x})" (seqs [
  .xchg "_" (refsOf (v x)) (.lit 0),
  .xchg "_" (mliveOf (v x)) (.lit 0)])

/-- A space from vm/: `space_create` and `space_fork` to this model,
a space that had no reference, with one; or none. -/
def spaceBody (x : String) : Stmt := seqs [
  .choose x (.lit (NS + 1)),
  .ite (.ne (v x) (.lit 0))
    (seqs [.cas "ok" (sliveOf (v x)) (.lit 0) (.lit 1),
           .ite (.ne (v "ok") (.lit 0)) (.assign x (.lit 0)) .skip])
    .skip]

/-- vm/space.h's `space_put` of the last reference. -/
def spacePut (x : String) : Stmt := .call s!"space_put({x})" (.xchg "_" (sliveOf (v x)) (.lit 0))

/-- files/vfs.h's `vnode_get` and `vnode_put` on the vnode's count (the
release at zero acts on filesystem state this module does not model).
The image wrappers pair the modeled reference with a deny-write
hold. The separate signed word is modeled in files/wcount.lean. -/
def imageGet (x : String) : Stmt := .call s!"vnode_image_get({x})" (.fetchAdd "_" (vcntOf (v x)) (.lit 1))
def imagePut (x : String) : Stmt := .call s!"vnode_image_put({x})" (decr (vcntOf (v x)))
def vnodePut (x : String) : Stmt := .call s!"vnode_put({x})" (decr (vcntOf (v x)))

/-- `n = mm_new(S, E)`: a new mm over `S` and optional executable vnode
`E` (NULL for init's bootstrap mm), whose references become the mm's;
NULL with nothing kept, and `S` and `E` still the caller's. -/
def new : Stmt := seqs [
  .call "n = mm_alloc()" allocBody,
  .ite (.ne (v "n") NONE)
    (seqs [.xchg "_" (exeOf (v "n")) (v "E"),
           .xchg "_" (spaceOf (v "n")) (v "S")])
    .skip]

/-- `n = mm_fork(mm)`: a copy of `mm`: a new space that shares its
pages, a reference to its executable vnode if non-NULL, and its
bookkeeping as it stands, all in one section of `mm`'s lock; NULL
with nothing kept. -/
def fork (acq rel : Stmt) : Stmt := .block (seqs [
  .call "n = mm_alloc()" allocBody,
  .ite (.eq (v "n") NONE) .ret .skip,
  lockOn "mm" acq,
  .load "sp" (spaceOf (v "mm")),
  .call "ns = mm_fork_space(n, mm, sp)" (spaceBody "ns"),
  .ite (.ne (v "ns") NONE)
    (seqs [.load "ex" (exeOf (v "mm")),
           .ite (.ne (v "ex") NONE)
             (seqs [imageGet "ex",
                    .xchg "_" (exeOf (v "n")) (v "ex")])
             .skip,
           .xchg "_" (spaceOf (v "n")) (v "ns"),
           .call "mm_account_copy(n, mm)" (.label "account_copy")])
    .skip,
  unlockOn "mm" rel,
  .ite (.eq (v "ns") NONE) (seqs [freeBody "n", .assign "n" NONE]) .skip])

/-- `mm_get(mm)`: one more reference. -/
def get : Stmt := .call "mm_get_live(mm)" (.fetchAdd "_" (refsOf (v "mm")) (.lit 1))

/-- A weak link protects the allocation only through this attempt.
    A failed CAS returns the next observed count. -/
def tryGet : Stmt := .block (seqs [
  .load "ov" (refsOf (v "mm")),
  .«while» (.ne (v "ov") (.lit 0)) (seqs [
    .ite (.eq (v "ov") (.sym "UINT64_MAX" (2^64-1)))
      (.call "mm_overflow()" .skip) .skip,
    .cas "sn" (refsOf (v "mm")) (v "ov") (.add (v "ov") (.lit 1)),
    .ite (.eq (v "sn") (v "ov")) .ret .skip,
    .assign "ov" (v "sn")])])

def walkProg : List Instr := compile tryGet 0

theorem walk_cas (seen actual : Nat) (live : seen ≠ 0)
    (won : actual = seen) : actual > 0 ∧ seen + 1 = actual + 1 := by omega

/-- `mm_put(mm)`: one fewer. The last puts the detached
space and mappings before dropping the optional executable. -/
def put : Stmt := .block (seqs [
  decr (refsOf (v "mm")),
  .ite (.ne (v "ov") (.lit 1)) .ret .skip,
  .xchg "ex" (exeOf (v "mm")) NONE,
  .xchg "sp" (spaceOf (v "mm")) NONE,
  .call "mm_release_space(mm, sp)" (.xchg "_" (sliveOf (v "sp")) (.lit 0)),
  .ite (.ne (v "ex") NONE) (imagePut "ex") .skip,
  freeBody "mm"])

/-! ## The test: the callers -/

/-- An image's executable vnode (optional: 0 for init's bootstrap mm),
space and mm (proc_start_init; exec): `n`, or NULL with nothing kept
(space or mm allocation failure returns all caller-held
references). The early failure choice models giving up before
mm_new. After mm_new the mm owns both references. -/
def newImage : Stmt := seqs [
  .choose "E" (.lit (NV + 1)),
  .ite (.ne (v "E") NONE) (.fetchAdd "_" (vcntOf (v "E")) (.lit 1)) .skip,
  .call "S = space_create()" (spaceBody "S"),
  .assign "n" NONE,
  .ite (.ne (v "S") NONE)
    (seqs [.choose "ef" (.lit 2),
           .ite (.eq (v "ef") (.lit 0)) (.call "n = mm_new(S, E)" new) .skip,
           .ite (.eq (v "n") NONE) (spacePut "S") .skip])
    .skip,
  .ite (.and (.eq (v "n") NONE) (.ne (v "E") NONE)) (imagePut "E") .skip]

/-- Another holder in the kernel takes a reference to a vnode (open
file, cwd/root, mount, walk): `vcnt` and `vext` both go up by one. -/
def extGet : Stmt := seqs [
  .choose "ev" (.lit (NV + 1)),
  .ite (.ne (v "ev") NONE)
    (seqs [.fetchAdd "_" (vcntOf (v "ev")) (.lit 1),
           .fetchAdd "_" (vextOf (v "ev")) (.lit 1)])
    .skip]

/-- Another holder drops one of its own references (never taking `vcnt`
below what it holds). -/
def extPut : Stmt := seqs [
  .choose "ev" (.lit (NV + 1)),
  .ite (.ne (v "ev") NONE)
    (seqs [.load "eo" (vextOf (v "ev")),
           .ite (.ne (v "eo") (.lit 0))
             (seqs [.cas "es" (vextOf (v "ev")) (v "eo") (.sub (v "eo") (.lit 1)),
                    .ite (.eq (v "es") (v "eo")) (vnodePut "ev") .skip])
             .skip])
    .skip]

/-- proc_new over the mm in `n`: a group record nobody names takes the
reference and is entered with one thread to come (`cg`); or there is
no record, and the reference is the caller's to put. -/
def procNew : Stmt := seqs [
  .choose "cg" (.lit NG),
  .assign "cg" (.add (v "cg") (.lit 1)),
  .cas "ok" (gmmOf (v "cg")) NONE (v "n"),
  .ite (.eq (v "ok") NONE)
    (.call "proc_tree_enter(p, parent)" (.fetchAdd "_" (gntOf (v "cg")) (.lit 1)))
    (seqs [.assign "pt" (v "n"), .assign "cg" (.lit 0)])]

/-- A memory call: proc/sys.c's mm_lock and mm_unlock around a call. -/
def memCall (acq rel : Stmt) : Stmt := seqs [
  .load "mm" (gmmOf (v "g")),
  lockOn "mm" acq,
  .label "mm_call",
  unlockOn "mm" rel]

/-- clone: `op` 1 with CLONE_THREAD, 2 with CLONE_VM alone, 3 with
neither. -/
def clone (acq rel : Stmt) : Stmt := seqs [
  .cas "bx" boxR (.lit 0) RSV,
  .ite (.eq (v "bx") (.lit 0))
    (seqs [
      .ite (.eq (v "op") (.lit 1))
        (seqs [.assign "cg" (v "g"),
               .call "proc_tree_thread_in(p)" (.fetchAdd "_" (gntOf (v "cg")) (.lit 1))])
        (seqs [
          .load "mm" (gmmOf (v "g")),
          .ite (.eq (v "op") (.lit 2))
            (seqs [.call "mm_get(mm)" get, .assign "n" (v "mm")])
            (.call "n = mm_fork(mm)" (fork acq rel)),
          .assign "cg" (.lit 0),
          .ite (.ne (v "n") NONE)
            (seqs [
              .choose "fl" (.lit 2),
              .ite (.ne (v "fl") (.lit 0)) (.assign "pt" (v "n")) procNew])
            .skip]),
      .xchg "_" boxR (v "cg")])
    .skip]

/-- exec: the image's mm first; then the point of no return
(proc_exec_sole_thread): the group's mark taken, or, the mark another
thread's, the new mm to put and nothing changed (the thread leaves by
its own exit, as every thread but the mark's does); with the mark,
the wait until the group has one thread, the mark cleared, the
switch, the old mm to put. -/
def exec : Stmt := seqs [
  newImage,
  .ite (.ne (v "n") NONE)
    (seqs [
      .cas "ok" (gexOf (v "g")) (.lit 0) (.lit 1),
      .ite (.eq (v "ok") (.lit 0))
        (seqs [
          .load "nt" (gntOf (v "g")),
          .«while» (.ne (v "nt") (.lit 1)) (.load "nt" (gntOf (v "g"))),
          .xchg "_" (gexOf (v "g")) (.lit 0),
          .xchg "pt" (gmmOf (v "g")) (v "n")])
        (.assign "pt" (v "n"))])
    .skip]

/-- exit: one thread fewer; the last takes the mm off the group. -/
def exit : Stmt := seqs [
  .call "nt = proc_tree_thread_out(p)" (decr (gntOf (v "g"))),
  .ite (.eq (v "ov") (.lit 1)) (.xchg "pt" (gmmOf (v "g")) NONE) .skip,
  .assign "g" (.lit 0)]

/-- What every CPU in the proof runs, forever (the header's list). -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (seqs [
    .choose "op" (.lit 8),
    .ite (.eq (v "g") (.lit 0))
      (.ite (.and (.eq .cpu (.lit 0)) (.eq (v "bt") (.lit 0)))
        -- the kernel starts init
        (seqs [
          newImage,
          .ite (.ne (v "n") NONE)
            (seqs [procNew,
                   .ite (.ne (v "cg") (.lit 0)) (seqs [.assign "bt" (.lit 1), .assign "g" (v "cg")]) .skip])
            .skip])
        -- take up a thread made runnable
        (seqs [
          .load "a" boxR,
          .ite (.and (.ne (v "a") (.lit 0)) (.ne (v "a") RSV))
            (seqs [.cas "bx" boxR (v "a") (.lit 0),
                   .ite (.eq (v "bx") (v "a")) (.assign "g" (v "a")) .skip])
            .skip]))
      -- a thread of group `g`
      (.ite (.eq (v "op") (.lit 0)) (memCall acq rel)
      (.ite (.eq (v "op") (.lit 4)) exec
      (.ite (.eq (v "op") (.lit 5)) exit
      (.ite (.eq (v "op") (.lit 6)) extGet
      (.ite (.eq (v "op") (.lit 7)) extPut
        (clone acq rel)))))),
    -- the round's put
    .ite (.ne (v "pt") NONE)
      (seqs [.assign "mm" (v "pt"), .call "mm_put(mm)" put, .assign "pt" NONE])
      .skip]))

/-- The program the proof is over, the lock's specification inlined. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

variable {n : Nat}

set_option maxRecDepth 16000 in
/-- The program as a literal; the pcs are what the invariant names. -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 271,   -- 2
      .choose "op" (.lit 8),   -- 3
      .br (.eq (.var "g") (.lit 0)) 69,   -- 4
      .br (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) 61,   -- 5
      .choose "E" (.lit 3),   -- 6
      .br (.ne (.var "E") (.sym "NULL" 0)) 10,   -- 7
      .fetchAdd "_" (Ref.at "vcnt" (.var "E")) (.lit 1),   -- 8
      .jmp 10,   -- 9
      .choose "S" (.lit 4),   -- 10
      .br (.ne (.var "S") (.lit 0)) 17,   -- 11
      .cas "ok" (Ref.at "slive" (.var "S")) (.lit 0) (.lit 1),   -- 12
      .br (.ne (.var "ok") (.lit 0)) 16,   -- 13
      .assign "S" (.lit 0),   -- 14
      .jmp 16,   -- 15
      .jmp 17,   -- 16
      .assign "n" (.sym "NULL" 0),   -- 17
      .br (.ne (.var "S") (.sym "NULL" 0)) 38,   -- 18
      .choose "ef" (.lit 2),   -- 19
      .br (.eq (.var "ef") (.lit 0)) 34,   -- 20
      .choose "n" (.lit 4),   -- 21
      .br (.ne (.var "n") (.lit 0)) 29,   -- 22
      .cas "ok" (Ref.at "mlive" (.var "n")) (.lit 0) (.lit 1),   -- 23
      .br (.eq (.var "ok") (.lit 0)) 27,   -- 24
      .xchg "_" (Ref.at "refs" (.var "n")) (.lit 1),   -- 25
      .jmp 28,   -- 26
      .assign "n" (.lit 0),   -- 27
      .jmp 29,   -- 28
      .br (.ne (.var "n") (.sym "NULL" 0)) 33,   -- 29
      .xchg "_" (Ref.at "mexe" (.var "n")) (.var "E"),   -- 30
      .xchg "_" (Ref.at "mspace" (.var "n")) (.var "S"),   -- 31
      .jmp 33,   -- 32
      .jmp 34,   -- 33
      .br (.eq (.var "n") (.sym "NULL" 0)) 37,   -- 34
      .xchg "_" (Ref.at "slive" (.var "S")) (.lit 0),   -- 35
      .jmp 37,   -- 36
      .jmp 38,   -- 37
      .br (.and (.eq (.var "n") (.sym "NULL" 0)) (.ne (.var "E") (.sym "NULL" 0))) 46,   -- 38
      .load "ov" (Ref.at "vcnt" (.var "E")),   -- 39
      .cas "sn" (Ref.at "vcnt" (.var "E")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 40
      .br (.ne (.var "sn") (.var "ov")) 45,   -- 41
      .assign "ov" (.var "sn"),   -- 42
      .cas "sn" (Ref.at "vcnt" (.var "E")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 43
      .jmp 41,   -- 44
      .jmp 46,   -- 45
      .br (.ne (.var "n") (.sym "NULL" 0)) 60,   -- 46
      .choose "cg" (.lit 3),   -- 47
      .assign "cg" (.add (.var "cg") (.lit 1)),   -- 48
      .cas "ok" (Ref.at "gmm" (.var "cg")) (.sym "NULL" 0) (.var "n"),   -- 49
      .br (.eq (.var "ok") (.sym "NULL" 0)) 53,   -- 50
      .fetchAdd "_" (Ref.at "gnt" (.var "cg")) (.lit 1),   -- 51
      .jmp 55,   -- 52
      .assign "pt" (.var "n"),   -- 53
      .assign "cg" (.lit 0),   -- 54
      .br (.ne (.var "cg") (.lit 0)) 59,   -- 55
      .assign "bt" (.lit 1),   -- 56
      .assign "g" (.var "cg"),   -- 57
      .jmp 59,   -- 58
      .jmp 60,   -- 59
      .jmp 68,   -- 60
      .load "a" (Ref.scalar "tbox"),   -- 61
      .br (.and (.ne (.var "a") (.lit 0)) (.ne (.var "a") (.lit 4))) 68,   -- 62
      .cas "bx" (Ref.scalar "tbox") (.var "a") (.lit 0),   -- 63
      .br (.eq (.var "bx") (.var "a")) 67,   -- 64
      .assign "g" (.var "a"),   -- 65
      .jmp 67,   -- 66
      .jmp 68,   -- 67
      .jmp 244,   -- 68
      .br (.eq (.var "op") (.lit 0)) 83,   -- 69
      .load "mm" (Ref.at "gmm" (.var "g")),   -- 70
      .assign "l" (.var "mm"),   -- 71
      .assign "me" .cpu,   -- 72
      .load "self" (Ref.at "current" (.var "me")),   -- 73
      .br .tt 80,   -- 74
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 75
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 79,   -- 76
      .jmp 80,   -- 77
      .jmp 79,   -- 78
      .jmp 74,   -- 79
      .label "mm_call",   -- 80
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 81
      .jmp 244,   -- 82
      .br (.eq (.var "op") (.lit 4)) 137,   -- 83
      .choose "E" (.lit 3),   -- 84
      .br (.ne (.var "E") (.sym "NULL" 0)) 88,   -- 85
      .fetchAdd "_" (Ref.at "vcnt" (.var "E")) (.lit 1),   -- 86
      .jmp 88,   -- 87
      .choose "S" (.lit 4),   -- 88
      .br (.ne (.var "S") (.lit 0)) 95,   -- 89
      .cas "ok" (Ref.at "slive" (.var "S")) (.lit 0) (.lit 1),   -- 90
      .br (.ne (.var "ok") (.lit 0)) 94,   -- 91
      .assign "S" (.lit 0),   -- 92
      .jmp 94,   -- 93
      .jmp 95,   -- 94
      .assign "n" (.sym "NULL" 0),   -- 95
      .br (.ne (.var "S") (.sym "NULL" 0)) 116,   -- 96
      .choose "ef" (.lit 2),   -- 97
      .br (.eq (.var "ef") (.lit 0)) 112,   -- 98
      .choose "n" (.lit 4),   -- 99
      .br (.ne (.var "n") (.lit 0)) 107,   -- 100
      .cas "ok" (Ref.at "mlive" (.var "n")) (.lit 0) (.lit 1),   -- 101
      .br (.eq (.var "ok") (.lit 0)) 105,   -- 102
      .xchg "_" (Ref.at "refs" (.var "n")) (.lit 1),   -- 103
      .jmp 106,   -- 104
      .assign "n" (.lit 0),   -- 105
      .jmp 107,   -- 106
      .br (.ne (.var "n") (.sym "NULL" 0)) 111,   -- 107
      .xchg "_" (Ref.at "mexe" (.var "n")) (.var "E"),   -- 108
      .xchg "_" (Ref.at "mspace" (.var "n")) (.var "S"),   -- 109
      .jmp 111,   -- 110
      .jmp 112,   -- 111
      .br (.eq (.var "n") (.sym "NULL" 0)) 115,   -- 112
      .xchg "_" (Ref.at "slive" (.var "S")) (.lit 0),   -- 113
      .jmp 115,   -- 114
      .jmp 116,   -- 115
      .br (.and (.eq (.var "n") (.sym "NULL" 0)) (.ne (.var "E") (.sym "NULL" 0))) 124,   -- 116
      .load "ov" (Ref.at "vcnt" (.var "E")),   -- 117
      .cas "sn" (Ref.at "vcnt" (.var "E")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 118
      .br (.ne (.var "sn") (.var "ov")) 123,   -- 119
      .assign "ov" (.var "sn"),   -- 120
      .cas "sn" (Ref.at "vcnt" (.var "E")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 121
      .jmp 119,   -- 122
      .jmp 124,   -- 123
      .br (.ne (.var "n") (.sym "NULL" 0)) 136,   -- 124
      .cas "ok" (Ref.at "gex" (.var "g")) (.lit 0) (.lit 1),   -- 125
      .br (.eq (.var "ok") (.lit 0)) 134,   -- 126
      .load "nt" (Ref.at "gnt" (.var "g")),   -- 127
      .br (.ne (.var "nt") (.lit 1)) 131,   -- 128
      .load "nt" (Ref.at "gnt" (.var "g")),   -- 129
      .jmp 128,   -- 130
      .xchg "_" (Ref.at "gex" (.var "g")) (.lit 0),   -- 131
      .xchg "pt" (Ref.at "gmm" (.var "g")) (.var "n"),   -- 132
      .jmp 135,   -- 133
      .assign "pt" (.var "n"),   -- 134
      .jmp 136,   -- 135
      .jmp 244,   -- 136
      .br (.eq (.var "op") (.lit 5)) 149,   -- 137
      .load "ov" (Ref.at "gnt" (.var "g")),   -- 138
      .cas "sn" (Ref.at "gnt" (.var "g")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 139
      .br (.ne (.var "sn") (.var "ov")) 144,   -- 140
      .assign "ov" (.var "sn"),   -- 141
      .cas "sn" (Ref.at "gnt" (.var "g")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 142
      .jmp 140,   -- 143
      .br (.eq (.var "ov") (.lit 1)) 147,   -- 144
      .xchg "pt" (Ref.at "gmm" (.var "g")) (.sym "NULL" 0),   -- 145
      .jmp 147,   -- 146
      .assign "g" (.lit 0),   -- 147
      .jmp 244,   -- 148
      .br (.eq (.var "op") (.lit 6)) 156,   -- 149
      .choose "ev" (.lit 3),   -- 150
      .br (.ne (.var "ev") (.sym "NULL" 0)) 155,   -- 151
      .fetchAdd "_" (Ref.at "vcnt" (.var "ev")) (.lit 1),   -- 152
      .fetchAdd "_" (Ref.at "vext" (.var "ev")) (.lit 1),   -- 153
      .jmp 155,   -- 154
      .jmp 244,   -- 155
      .br (.eq (.var "op") (.lit 7)) 173,   -- 156
      .choose "ev" (.lit 3),   -- 157
      .br (.ne (.var "ev") (.sym "NULL" 0)) 172,   -- 158
      .load "eo" (Ref.at "vext" (.var "ev")),   -- 159
      .br (.ne (.var "eo") (.lit 0)) 171,   -- 160
      .cas "es" (Ref.at "vext" (.var "ev")) (.var "eo") (.sub (.var "eo") (.lit 1)),   -- 161
      .br (.eq (.var "es") (.var "eo")) 170,   -- 162
      .load "ov" (Ref.at "vcnt" (.var "ev")),   -- 163
      .cas "sn" (Ref.at "vcnt" (.var "ev")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 164
      .br (.ne (.var "sn") (.var "ov")) 169,   -- 165
      .assign "ov" (.var "sn"),   -- 166
      .cas "sn" (Ref.at "vcnt" (.var "ev")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 167
      .jmp 165,   -- 168
      .jmp 170,   -- 169
      .jmp 171,   -- 170
      .jmp 172,   -- 171
      .jmp 244,   -- 172
      .cas "bx" (Ref.scalar "tbox") (.lit 0) (.lit 4),   -- 173
      .br (.eq (.var "bx") (.lit 0)) 244,   -- 174
      .br (.eq (.var "op") (.lit 1)) 179,   -- 175
      .assign "cg" (.var "g"),   -- 176
      .fetchAdd "_" (Ref.at "gnt" (.var "cg")) (.lit 1),   -- 177
      .jmp 242,   -- 178
      .load "mm" (Ref.at "gmm" (.var "g")),   -- 179
      .br (.eq (.var "op") (.lit 2)) 184,   -- 180
      .fetchAdd "_" (Ref.at "refs" (.var "mm")) (.lit 1),   -- 181
      .assign "n" (.var "mm"),   -- 182
      .jmp 227,   -- 183
      .choose "n" (.lit 4),   -- 184
      .br (.ne (.var "n") (.lit 0)) 192,   -- 185
      .cas "ok" (Ref.at "mlive" (.var "n")) (.lit 0) (.lit 1),   -- 186
      .br (.eq (.var "ok") (.lit 0)) 190,   -- 187
      .xchg "_" (Ref.at "refs" (.var "n")) (.lit 1),   -- 188
      .jmp 191,   -- 189
      .assign "n" (.lit 0),   -- 190
      .jmp 192,   -- 191
      .br (.eq (.var "n") (.sym "NULL" 0)) 195,   -- 192
      .jmp 227,   -- 193
      .jmp 195,   -- 194
      .assign "l" (.var "mm"),   -- 195
      .assign "me" .cpu,   -- 196
      .load "self" (Ref.at "current" (.var "me")),   -- 197
      .br .tt 204,   -- 198
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 199
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 203,   -- 200
      .jmp 204,   -- 201
      .jmp 203,   -- 202
      .jmp 198,   -- 203
      .load "sp" (Ref.at "mspace" (.var "mm")),   -- 204
      .choose "ns" (.lit 4),   -- 205
      .br (.ne (.var "ns") (.lit 0)) 212,   -- 206
      .cas "ok" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 207
      .br (.ne (.var "ok") (.lit 0)) 211,   -- 208
      .assign "ns" (.lit 0),   -- 209
      .jmp 211,   -- 210
      .jmp 212,   -- 211
      .br (.ne (.var "ns") (.sym "NULL" 0)) 221,   -- 212
      .load "ex" (Ref.at "mexe" (.var "mm")),   -- 213
      .br (.ne (.var "ex") (.sym "NULL" 0)) 218,   -- 214
      .fetchAdd "_" (Ref.at "vcnt" (.var "ex")) (.lit 1),   -- 215
      .xchg "_" (Ref.at "mexe" (.var "n")) (.var "ex"),   -- 216
      .jmp 218,   -- 217
      .xchg "_" (Ref.at "mspace" (.var "n")) (.var "ns"),   -- 218
      .label "account_copy",   -- 219
      .jmp 221,   -- 220
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 221
      .br (.eq (.var "ns") (.sym "NULL" 0)) 227,   -- 222
      .xchg "_" (Ref.at "refs" (.var "n")) (.lit 0),   -- 223
      .xchg "_" (Ref.at "mlive" (.var "n")) (.lit 0),   -- 224
      .assign "n" (.sym "NULL" 0),   -- 225
      .jmp 227,   -- 226
      .assign "cg" (.lit 0),   -- 227
      .br (.ne (.var "n") (.sym "NULL" 0)) 242,   -- 228
      .choose "fl" (.lit 2),   -- 229
      .br (.ne (.var "fl") (.lit 0)) 233,   -- 230
      .assign "pt" (.var "n"),   -- 231
      .jmp 241,   -- 232
      .choose "cg" (.lit 3),   -- 233
      .assign "cg" (.add (.var "cg") (.lit 1)),   -- 234
      .cas "ok" (Ref.at "gmm" (.var "cg")) (.sym "NULL" 0) (.var "n"),   -- 235
      .br (.eq (.var "ok") (.sym "NULL" 0)) 239,   -- 236
      .fetchAdd "_" (Ref.at "gnt" (.var "cg")) (.lit 1),   -- 237
      .jmp 241,   -- 238
      .assign "pt" (.var "n"),   -- 239
      .assign "cg" (.lit 0),   -- 240
      .jmp 242,   -- 241
      .xchg "_" (Ref.scalar "tbox") (.var "cg"),   -- 242
      .jmp 244,   -- 243
      .br (.ne (.var "pt") (.sym "NULL" 0)) 270,   -- 244
      .assign "mm" (.var "pt"),   -- 245
      .load "ov" (Ref.at "refs" (.var "mm")),   -- 246
      .cas "sn" (Ref.at "refs" (.var "mm")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 247
      .br (.ne (.var "sn") (.var "ov")) 252,   -- 248
      .assign "ov" (.var "sn"),   -- 249
      .cas "sn" (Ref.at "refs" (.var "mm")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 250
      .jmp 248,   -- 251
      .br (.ne (.var "ov") (.lit 1)) 255,   -- 252
      .jmp 268,   -- 253
      .jmp 255,   -- 254
      .xchg "ex" (Ref.at "mexe" (.var "mm")) (.sym "NULL" 0),   -- 255
      .xchg "sp" (Ref.at "mspace" (.var "mm")) (.sym "NULL" 0),   -- 256
      .xchg "_" (Ref.at "slive" (.var "sp")) (.lit 0),   -- 257
      .br (.ne (.var "ex") (.sym "NULL" 0)) 266,   -- 258
      .load "ov" (Ref.at "vcnt" (.var "ex")),   -- 259
      .cas "sn" (Ref.at "vcnt" (.var "ex")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 260
      .br (.ne (.var "sn") (.var "ov")) 265,   -- 261
      .assign "ov" (.var "sn"),   -- 262
      .cas "sn" (Ref.at "vcnt" (.var "ex")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 263
      .jmp 261,   -- 264
      .jmp 266,   -- 265
      .xchg "_" (Ref.at "refs" (.var "mm")) (.lit 0),   -- 266
      .xchg "_" (Ref.at "mlive" (.var "mm")) (.lit 0),   -- 267
      .assign "pt" (.sym "NULL" 0),   -- 268
      .jmp 270,   -- 269
      .jmp 2   -- 270
    ] := by
  decide

end Proc.Mm
