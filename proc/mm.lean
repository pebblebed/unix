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

    mm_new(S)     a record from the allocator, one reference, over
                  space S, whose one reference becomes the mm's.
    mm_fork(mm)   a record from the allocator; then, in one section
                  of mm's lock, a space that shares mm's pages
                  (space_fork) and mm's bookkeeping copied; the
                  record freed again if no space was to be had.
    mm_get(mm)    one more reference.
    mm_put(mm)    one fewer; the put that finds one takes the space
                  out of the record, puts it and frees the record.

What the module calls and does not emit, each a contract, the file
that implements it trusted (arch/x86_64/INVARIANTS.md,
"proc/mm_alloc.c"): `mm_alloc` (a record nobody names, allocated,
with no space, its lock free, one reference; or none) and `mm_free`
(the record given back; in the model its count is cleared too, a
dead record reading zero where the C's memory is not read at all);
`mm_account_copy` (the bookkeeping's words, source to copy: a label
in the model, which has no such words); vm/space.h's `space_fork`
(a new space with one reference, or none), `space_put` (the last
reference: the space is gone) and, in the test, `space_create`. The
lock is the adaptive lock through its specification
(concurrency/adaptive_spec.lean): `l` is the mm, by a ghost
assignment.

The model's words: `refs`, `mspace` (`mm->space`) and `mlive` (the
allocator's view: 1 while allocated) per mm; `slive` per space (1
while it has its reference); and the callers': `gmm` (`p->mm`) and
`gnt` (`p->nthreads`) per group, and `tbox`, the one thread record
of the test. Mms are 1..NM, spaces 1..NS, groups 1..NG. And `gex` per group, the
mark of an exec past its point of no return (`p->exec_pending`).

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
  nothing changed if either is not to be had; then its point of no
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

/-- Mms are 1..NM in the test, spaces 1..NS, groups 1..NG. -/
def NM : Nat := 3
def NS : Nat := 3
def NG : Nat := 3

def NONE : Expr := .sym "NULL" 0
/-- `tbox` reserved: a thread record had from thread_alloc and not
yet a thread. -/
def RSV : Expr := .lit (NG + 1)

/-- An mm's count of references: the groups that share it. -/
def refsOf (m : Expr) : Ref := Ref.at "refs" m
/-- An mm's space (`mm->space`), and its reference to it. -/
def spaceOf (m : Expr) : Ref := Ref.at "mspace" m
/-- The allocator's view of an mm: 1 while it is allocated. -/
def mliveOf (m : Expr) : Ref := Ref.at "mlive" m
/-- A space: 1 while it has its one reference. -/
def sliveOf (s : Expr) : Ref := Ref.at "slive" s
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

/-- `n = mm_new(S)`: a new mm over `S`, whose reference becomes the
mm's; NULL with nothing kept, and `S` still the caller's. -/
def new : Stmt := seqs [
  .call "n = mm_alloc()" allocBody,
  .ite (.ne (v "n") NONE) (.xchg "_" (spaceOf (v "n")) (v "S")) .skip]

/-- `n = mm_fork(mm)`: a copy of `mm`: a new space that shares its
pages and its bookkeeping as it stands, both in one section of `mm`'s
lock; NULL with nothing kept. -/
def fork (acq rel : Stmt) : Stmt := .block (seqs [
  .call "n = mm_alloc()" allocBody,
  .ite (.eq (v "n") NONE) .ret .skip,
  lockOn "mm" acq,
  .load "sp" (spaceOf (v "mm")),
  .call "ns = space_fork(sp)" (spaceBody "ns"),
  .ite (.ne (v "ns") NONE)
    (seqs [.xchg "_" (spaceOf (v "n")) (v "ns"),
           .call "mm_account_copy(n, mm)" (.label "account_copy")])
    .skip,
  unlockOn "mm" rel,
  .ite (.eq (v "ns") NONE) (seqs [freeBody "n", .assign "n" NONE]) .skip])

/-- `mm_get(mm)`: one more reference. -/
def get : Stmt := .fetchAdd "_" (refsOf (v "mm")) (.lit 1)

/-- `mm_put(mm)`: one fewer; the last takes the space out of the
record, puts it and frees the record. -/
def put : Stmt := .block (seqs [
  decr (refsOf (v "mm")),
  .ite (.ne (v "ov") (.lit 1)) .ret .skip,
  .xchg "sp" (spaceOf (v "mm")) NONE,
  spacePut "sp",
  freeBody "mm"])

/-! ## The test: the callers -/

/-- An image's space and its mm (proc_start_init; exec): `n`, or NULL
with nothing kept. -/
def newImage : Stmt := seqs [
  .call "S = space_create()" (spaceBody "S"),
  .ite (.ne (v "S") NONE)
    (seqs [.call "n = mm_new(S)" new,
           .ite (.eq (v "n") NONE) (spacePut "S") .skip])
    (.assign "n" NONE)]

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
    .choose "op" (.lit 6),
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
        (clone acq rel)))),
    -- the round's put
    .ite (.ne (v "pt") NONE)
      (seqs [.assign "mm" (v "pt"), .call "mm_put(mm)" put, .assign "pt" NONE])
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
      .br .tt 201,   -- 2
      .choose "op" (.lit 6),   -- 3
      .br (.eq (.var "g") (.lit 0)) 53,   -- 4
      .br (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) 45,   -- 5
      .choose "S" (.lit 4),   -- 6
      .br (.ne (.var "S") (.lit 0)) 13,   -- 7
      .cas "ok" (Ref.at "slive" (.var "S")) (.lit 0) (.lit 1),   -- 8
      .br (.ne (.var "ok") (.lit 0)) 12,   -- 9
      .assign "S" (.lit 0),   -- 10
      .jmp 12,   -- 11
      .jmp 13,   -- 12
      .br (.ne (.var "S") (.sym "NULL" 0)) 29,   -- 13
      .choose "n" (.lit 4),   -- 14
      .br (.ne (.var "n") (.lit 0)) 22,   -- 15
      .cas "ok" (Ref.at "mlive" (.var "n")) (.lit 0) (.lit 1),   -- 16
      .br (.eq (.var "ok") (.lit 0)) 20,   -- 17
      .xchg "_" (Ref.at "refs" (.var "n")) (.lit 1),   -- 18
      .jmp 21,   -- 19
      .assign "n" (.lit 0),   -- 20
      .jmp 22,   -- 21
      .br (.ne (.var "n") (.sym "NULL" 0)) 25,   -- 22
      .xchg "_" (Ref.at "mspace" (.var "n")) (.var "S"),   -- 23
      .jmp 25,   -- 24
      .br (.eq (.var "n") (.sym "NULL" 0)) 28,   -- 25
      .xchg "_" (Ref.at "slive" (.var "S")) (.lit 0),   -- 26
      .jmp 28,   -- 27
      .jmp 30,   -- 28
      .assign "n" (.sym "NULL" 0),   -- 29
      .br (.ne (.var "n") (.sym "NULL" 0)) 44,   -- 30
      .choose "cg" (.lit 3),   -- 31
      .assign "cg" (.add (.var "cg") (.lit 1)),   -- 32
      .cas "ok" (Ref.at "gmm" (.var "cg")) (.sym "NULL" 0) (.var "n"),   -- 33
      .br (.eq (.var "ok") (.sym "NULL" 0)) 37,   -- 34
      .fetchAdd "_" (Ref.at "gnt" (.var "cg")) (.lit 1),   -- 35
      .jmp 39,   -- 36
      .assign "pt" (.var "n"),   -- 37
      .assign "cg" (.lit 0),   -- 38
      .br (.ne (.var "cg") (.lit 0)) 43,   -- 39
      .assign "bt" (.lit 1),   -- 40
      .assign "g" (.var "cg"),   -- 41
      .jmp 43,   -- 42
      .jmp 44,   -- 43
      .jmp 52,   -- 44
      .load "a" (Ref.scalar "tbox"),   -- 45
      .br (.and (.ne (.var "a") (.lit 0)) (.ne (.var "a") (.lit 4))) 52,   -- 46
      .cas "bx" (Ref.scalar "tbox") (.var "a") (.lit 0),   -- 47
      .br (.eq (.var "bx") (.var "a")) 51,   -- 48
      .assign "g" (.var "a"),   -- 49
      .jmp 51,   -- 50
      .jmp 52,   -- 51
      .jmp 183,   -- 52
      .br (.eq (.var "op") (.lit 0)) 67,   -- 53
      .load "mm" (Ref.at "gmm" (.var "g")),   -- 54
      .assign "l" (.var "mm"),   -- 55
      .assign "me" .cpu,   -- 56
      .load "self" (Ref.at "current" (.var "me")),   -- 57
      .br .tt 64,   -- 58
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 59
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 63,   -- 60
      .jmp 64,   -- 61
      .jmp 63,   -- 62
      .jmp 58,   -- 63
      .label "mm_call",   -- 64
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 65
      .jmp 183,   -- 66
      .br (.eq (.var "op") (.lit 4)) 105,   -- 67
      .choose "S" (.lit 4),   -- 68
      .br (.ne (.var "S") (.lit 0)) 75,   -- 69
      .cas "ok" (Ref.at "slive" (.var "S")) (.lit 0) (.lit 1),   -- 70
      .br (.ne (.var "ok") (.lit 0)) 74,   -- 71
      .assign "S" (.lit 0),   -- 72
      .jmp 74,   -- 73
      .jmp 75,   -- 74
      .br (.ne (.var "S") (.sym "NULL" 0)) 91,   -- 75
      .choose "n" (.lit 4),   -- 76
      .br (.ne (.var "n") (.lit 0)) 84,   -- 77
      .cas "ok" (Ref.at "mlive" (.var "n")) (.lit 0) (.lit 1),   -- 78
      .br (.eq (.var "ok") (.lit 0)) 82,   -- 79
      .xchg "_" (Ref.at "refs" (.var "n")) (.lit 1),   -- 80
      .jmp 83,   -- 81
      .assign "n" (.lit 0),   -- 82
      .jmp 84,   -- 83
      .br (.ne (.var "n") (.sym "NULL" 0)) 87,   -- 84
      .xchg "_" (Ref.at "mspace" (.var "n")) (.var "S"),   -- 85
      .jmp 87,   -- 86
      .br (.eq (.var "n") (.sym "NULL" 0)) 90,   -- 87
      .xchg "_" (Ref.at "slive" (.var "S")) (.lit 0),   -- 88
      .jmp 90,   -- 89
      .jmp 92,   -- 90
      .assign "n" (.sym "NULL" 0),   -- 91
      .br (.ne (.var "n") (.sym "NULL" 0)) 104,   -- 92
      .cas "ok" (Ref.at "gex" (.var "g")) (.lit 0) (.lit 1),   -- 93
      .br (.eq (.var "ok") (.lit 0)) 102,   -- 94
      .load "nt" (Ref.at "gnt" (.var "g")),   -- 95
      .br (.ne (.var "nt") (.lit 1)) 99,   -- 96
      .load "nt" (Ref.at "gnt" (.var "g")),   -- 97
      .jmp 96,   -- 98
      .xchg "_" (Ref.at "gex" (.var "g")) (.lit 0),   -- 99
      .xchg "pt" (Ref.at "gmm" (.var "g")) (.var "n"),   -- 100
      .jmp 103,   -- 101
      .assign "pt" (.var "n"),   -- 102
      .jmp 104,   -- 103
      .jmp 183,   -- 104
      .br (.eq (.var "op") (.lit 5)) 117,   -- 105
      .load "ov" (Ref.at "gnt" (.var "g")),   -- 106
      .cas "sn" (Ref.at "gnt" (.var "g")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 107
      .br (.ne (.var "sn") (.var "ov")) 112,   -- 108
      .assign "ov" (.var "sn"),   -- 109
      .cas "sn" (Ref.at "gnt" (.var "g")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 110
      .jmp 108,   -- 111
      .br (.eq (.var "ov") (.lit 1)) 115,   -- 112
      .xchg "pt" (Ref.at "gmm" (.var "g")) (.sym "NULL" 0),   -- 113
      .jmp 115,   -- 114
      .assign "g" (.lit 0),   -- 115
      .jmp 183,   -- 116
      .cas "bx" (Ref.scalar "tbox") (.lit 0) (.lit 4),   -- 117
      .br (.eq (.var "bx") (.lit 0)) 183,   -- 118
      .br (.eq (.var "op") (.lit 1)) 123,   -- 119
      .assign "cg" (.var "g"),   -- 120
      .fetchAdd "_" (Ref.at "gnt" (.var "cg")) (.lit 1),   -- 121
      .jmp 181,   -- 122
      .load "mm" (Ref.at "gmm" (.var "g")),   -- 123
      .br (.eq (.var "op") (.lit 2)) 128,   -- 124
      .fetchAdd "_" (Ref.at "refs" (.var "mm")) (.lit 1),   -- 125
      .assign "n" (.var "mm"),   -- 126
      .jmp 166,   -- 127
      .choose "n" (.lit 4),   -- 128
      .br (.ne (.var "n") (.lit 0)) 136,   -- 129
      .cas "ok" (Ref.at "mlive" (.var "n")) (.lit 0) (.lit 1),   -- 130
      .br (.eq (.var "ok") (.lit 0)) 134,   -- 131
      .xchg "_" (Ref.at "refs" (.var "n")) (.lit 1),   -- 132
      .jmp 135,   -- 133
      .assign "n" (.lit 0),   -- 134
      .jmp 136,   -- 135
      .br (.eq (.var "n") (.sym "NULL" 0)) 139,   -- 136
      .jmp 166,   -- 137
      .jmp 139,   -- 138
      .assign "l" (.var "mm"),   -- 139
      .assign "me" .cpu,   -- 140
      .load "self" (Ref.at "current" (.var "me")),   -- 141
      .br .tt 148,   -- 142
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 143
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 147,   -- 144
      .jmp 148,   -- 145
      .jmp 147,   -- 146
      .jmp 142,   -- 147
      .load "sp" (Ref.at "mspace" (.var "mm")),   -- 148
      .choose "ns" (.lit 4),   -- 149
      .br (.ne (.var "ns") (.lit 0)) 156,   -- 150
      .cas "ok" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 151
      .br (.ne (.var "ok") (.lit 0)) 155,   -- 152
      .assign "ns" (.lit 0),   -- 153
      .jmp 155,   -- 154
      .jmp 156,   -- 155
      .br (.ne (.var "ns") (.sym "NULL" 0)) 160,   -- 156
      .xchg "_" (Ref.at "mspace" (.var "n")) (.var "ns"),   -- 157
      .label "account_copy",   -- 158
      .jmp 160,   -- 159
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 160
      .br (.eq (.var "ns") (.sym "NULL" 0)) 166,   -- 161
      .xchg "_" (Ref.at "refs" (.var "n")) (.lit 0),   -- 162
      .xchg "_" (Ref.at "mlive" (.var "n")) (.lit 0),   -- 163
      .assign "n" (.sym "NULL" 0),   -- 164
      .jmp 166,   -- 165
      .assign "cg" (.lit 0),   -- 166
      .br (.ne (.var "n") (.sym "NULL" 0)) 181,   -- 167
      .choose "fl" (.lit 2),   -- 168
      .br (.ne (.var "fl") (.lit 0)) 172,   -- 169
      .assign "pt" (.var "n"),   -- 170
      .jmp 180,   -- 171
      .choose "cg" (.lit 3),   -- 172
      .assign "cg" (.add (.var "cg") (.lit 1)),   -- 173
      .cas "ok" (Ref.at "gmm" (.var "cg")) (.sym "NULL" 0) (.var "n"),   -- 174
      .br (.eq (.var "ok") (.sym "NULL" 0)) 178,   -- 175
      .fetchAdd "_" (Ref.at "gnt" (.var "cg")) (.lit 1),   -- 176
      .jmp 180,   -- 177
      .assign "pt" (.var "n"),   -- 178
      .assign "cg" (.lit 0),   -- 179
      .jmp 181,   -- 180
      .xchg "_" (Ref.scalar "tbox") (.var "cg"),   -- 181
      .jmp 183,   -- 182
      .br (.ne (.var "pt") (.sym "NULL" 0)) 200,   -- 183
      .assign "mm" (.var "pt"),   -- 184
      .load "ov" (Ref.at "refs" (.var "mm")),   -- 185
      .cas "sn" (Ref.at "refs" (.var "mm")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 186
      .br (.ne (.var "sn") (.var "ov")) 191,   -- 187
      .assign "ov" (.var "sn"),   -- 188
      .cas "sn" (Ref.at "refs" (.var "mm")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 189
      .jmp 187,   -- 190
      .br (.ne (.var "ov") (.lit 1)) 194,   -- 191
      .jmp 198,   -- 192
      .jmp 194,   -- 193
      .xchg "sp" (Ref.at "mspace" (.var "mm")) (.sym "NULL" 0),   -- 194
      .xchg "_" (Ref.at "slive" (.var "sp")) (.lit 0),   -- 195
      .xchg "_" (Ref.at "refs" (.var "mm")) (.lit 0),   -- 196
      .xchg "_" (Ref.at "mlive" (.var "mm")) (.lit 0),   -- 197
      .assign "pt" (.sym "NULL" 0),   -- 198
      .jmp 200,   -- 199
      .jmp 2   -- 200
    ] := by
  decide

end Proc.Mm
