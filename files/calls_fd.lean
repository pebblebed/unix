-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fd
import files.fdcall

/-!
# files/calls_fd.lean

The descriptor calls joined to the descriptor table's program
(PLAN.md, grain c10): a test whose operations are the call layer's
statements with the primitives that touch a count given the bodies
files/fd.lean proves, so that a CPU inside a call is a CPU of a
program the table's invariant can be carried to
(files/calls_fd_sim.lean has the simulation and the theorems).

## The operations

files/fdcall.lean's statements are taken as they are, not written
again: `shape i` and `shape2 i`, the text files/fdcall.c is printed
from, with two changes that `linked` makes and nothing else.

* `link` replaces the body of a call by the callee's own statement,
  by the call's text. `f = fd_file(fd)` is fd.lean's `lookup` on the
  caller's table (fdcall_prims.h: the calling thread's table's
  fd_lookup; the table is in `fdt`, put there by the test as fd.lean's
  own sixth operation puts it). `file_put(f)` is fd.lean's model of
  the put, the compare-and-swap decrement of the file's count. Every
  other call keeps the body fdcall.lean gave it, a load of an answer
  word the program never writes: the O_PATH test, the check, the
  position lock, the use. So what those answer is anything, and that
  they write no word the table's invariant reads is the text's, where
  fdcall.lean left it to fdcall_prims.h's contracts: the simulation
  checks it of each instruction (`stutterOK`).
* `rnS` renames two of the caller's locals, `r` to `cr` and `ok` to
  `cok`. fd.lean's operations have locals of those names (a result,
  an exchange's answer); the C's are each function's own, and the
  model has one namespace for a CPU (files/vcount_c.lean's `rnS`, for
  the same reason). The texts of the calls are not renamed: they are
  the C's.

`calls_texts` says the calls each operation's text makes are those of
fdcall.lean's `calls_eq`, unchanged by the two.

Two ghost statements stand in the linked bodies, proof-only and never
printed: after the lookup, `pf = f`, and after the put, `pf = 0` with
three assignments to a local nothing reads. They are fd.lean's test's
own bookkeeping (`pf` is the file its round has yet to put) made at
the places this text gets and puts; no word and no local of the C is
written by them.

## The test

Every CPU runs, forever: any number of descriptor calls (`arm`: with
a table, one of the six, on a descriptor the environment picks), then
one round of fd.lean's own test, whole (`fdRound`: a table made,
copied, shared through the box, taken, left; fd.lean's twelve
operations on it; the round's drops). The round is what the callers
the call layer does not have do (clone, exec, exit in proc.c), and
what the calls not yet joined do, as fd.lean models them. A call by a
CPU with no table is not run: its own theorem (`shape_tr`) says it
touches nothing.

## Which calls are in, and which cannot be

In: sys_read, sys_write, sys_getdents64, sys_lseek, sys_fstat and
sys_ioctl, fdcall.lean's two shapes.

Not in, and not for want of time: fd.lean's test has no run for them
to be simulated onto, so they wait for operations of that test
(PLAN.md, c10's paragraph, says which).

* sys_dup, and sys_fcntl's F_DUPFD and F_DUPFD_CLOEXEC, hand a file
  got by fd_lookup to fd_install. fd.lean's test installs only a file
  it has just made (operation 5), and a file it looks up goes nowhere
  but to the round's put (operation 6).
* sys_fcntl's F_GETFD and F_SETFD hold the file got across a second
  section of the table's lock. fd.lean's test puts a looked-up file
  before its next operation begins.
* sys_pipe2 holds two files at once, made before either slot is
  reserved, and on three of its ways out puts a file it made while or
  after a slot was reserved. fd.lean's operation 11 makes one file at
  a time, after the reserve, and commits every file it makes.

Not yet in, with a run to simulate onto: sys_close (operation 7),
sys_dup2 and sys_dup3 (6 and 8), sys_openat (5).
-/

set_option warningAsError true

namespace Files.CallsFd
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## The caller's locals, apart from the callee's -/

def rn (x : String) : String := if x = "r" then "cr" else if x = "ok" then "cok" else x
def rnE : Expr → Expr
  | .var x => .var (rn x)
  | .add a b => .add (rnE a) (rnE b)
  | .mul a b => .mul (rnE a) (rnE b)
  | .mod a b => .mod (rnE a) (rnE b)
  | .sub a b => .sub (rnE a) (rnE b)
  | e => e
def rnR (r : Ref) : Ref := { r with idx := r.idx.map rnE }
def rnC : Cond → Cond
  | .eq a b => .eq (rnE a) (rnE b)
  | .ne a b => .ne (rnE a) (rnE b)
  | .lt a b => .lt (rnE a) (rnE b)
  | .and a b => .and (rnC a) (rnC b)
  | .or a b => .or (rnC a) (rnC b)
  | .tt => .tt
def rnS : Stmt → Stmt
  | .seq a b => .seq (rnS a) (rnS b)
  | .assign x e => .assign (rn x) (rnE e)
  | .load x r => .load (rn x) (rnR r)
  | .store r e => .store (rnR r) (rnE e)
  | .fetchAdd x r e => .fetchAdd (rn x) (rnR r) (rnE e)
  | .cas x r a b => .cas (rn x) (rnR r) (rnE a) (rnE b)
  | .xchg x r e => .xchg (rn x) (rnR r) (rnE e)
  | .choose x b => .choose (rn x) (rnE b)
  | .ite c t e => .ite (rnC c) (rnS t) (rnS e)
  | .«while» c b => .«while» (rnC c) (rnS b)
  | .call t b => .call t (rnS b)
  | .ghost b => .ghost (rnS b)
  | .block b => .block (rnS b)
  | s => s

/-! ## The callees' bodies -/

/-- A ghost assignment to a local nothing reads. -/
def nop : Stmt := .ghost (.assign "g_" (.lit 0))

/-- `f = fd_file(fd)`: fd.lean's lookup in the caller's table; the
test's record of the file now to be put. -/
def getLinked (acq rel : Stmt) : Stmt :=
  .seq (Fd.lookup acq rel) (.ghost (.assign "pf" (.var "f")))

/-- `file_put(f)`: fd.lean's model of the put (`Fd.filePut`'s body);
the test's record cleared. -/
def putLinked : Stmt :=
  Fd.seqs [Fd.decr (Fd.fcntOf (.var "f")), .ghost (.assign "pf" (.lit 0)), nop, nop, nop]

/-- Each call that touches a count given its callee's statement, by
the call's text; every other call as it was. -/
def link (acq rel : Stmt) : Stmt → Stmt
  | .call t b =>
      if t = FdCall.getCall then .call t (getLinked acq rel)
      else if t = FdCall.putCall then .call t putLinked
      else .call t b
  | .seq a b => .seq (link acq rel a) (link acq rel b)
  | .ite c t e => .ite c (link acq rel t) (link acq rel e)
  | .«while» c b => .«while» c (link acq rel b)
  | .ghost b => .ghost (link acq rel b)
  | .block b => .block (link acq rel b)
  | s => s

/-- A call layer's statement as the joined program has it. -/
def linked (acq rel : Stmt) (s : Stmt) : Stmt := link acq rel (rnS s)

/-! ## The test -/

/-- The six calls, fdcall.lean's statements. -/
def shapes : List Stmt :=
  [FdCall.shape FdCall.readI, FdCall.shape FdCall.writeI, FdCall.shape FdCall.getdentsI,
   FdCall.shape FdCall.lseekI, FdCall.shape2 FdCall.fstatI, FdCall.shape2 FdCall.ioctlI]

/-- An `if` chain on `x`. -/
def chain (x : String) : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (.var x) (.lit k)) s (chain x (k + 1) r)

/-- One descriptor call by a CPU with a table: one of the six, on a
descriptor the environment picks. `op` is fd.lean's test's local, set
as its sixth operation has it (a ghost: the test's, not the C's). -/
def arm (acq rel : Stmt) : Stmt :=
  .seq (.ghost (.assign "op" (.lit 6)))
    (.ite (.ne (.var "tab") (.lit 0))
      (Fd.seqs [.assign "fdt" (.var "tab"),
                .choose "fd" (.lit (Fd.FDMAX + 1)),
                .choose "which" (.lit 6),
                chain "which" 0 (shapes.map (linked acq rel))])
      .skip)

/-- One round of fd.lean's test: the body of its loop. -/
def fdRound (acq rel : Stmt) : Stmt :=
  match Fd.test acq rel with
  | .seq _ (.«while» _ b) => b
  | _ => .skip

/-- What every CPU of the joined program runs, forever: any number of
descriptor calls, then a round of fd.lean's test. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (Fd.seqs [
    .choose "again" (.lit 2),
    .«while» (.ne (.var "again") (.lit 0)) (.seq (arm acq rel) (.choose "again" (.lit 2))),
    fdRound acq rel]))

/-- The joined program, over the lock's specification (as fd.lean's
`progA`, which the simulation is onto). -/
def prog : List Instr := compile (test absAcquire absRelease) 0

/-- fd.lean's test is its prologue and its round, forever: `fdRound`
is the round. -/
theorem fdRound_eq (acq rel : Stmt) :
    Fd.test acq rel = .seq initCpu (.«while» .tt (fdRound acq rel)) := rfl

/-- The calls each operation's text makes are fdcall.lean's
(`FdCall.calls_eq`): linking and renaming change no call's text. -/
theorem calls_texts (acq rel : Stmt) :
    (shapes.map (linked acq rel)).map FdCall.callTexts = shapes.map FdCall.callTexts := by
  simp [shapes, linked, link, rnS, FdCall.shape, FdCall.shape2, FdCall.path2, FdCall.callTexts,
    FdCall.fstatI, FdCall.ioctlI, FdCall.getCall, FdCall.putCall, FdCall.pathCall, FdCall.lockCall,
    FdCall.unlockCall, FdCall.readI, FdCall.writeI, FdCall.getdentsI, FdCall.lseekI]

/-! ## The pc map

Where fd.lean's program stands while the joined one is at each of its
instructions: computed here from the statement, printed as a literal
in files/calls_fd_sim.lean. A call's instructions stand at the
abstract program's `choose` of its operation (3) until the operation
is known, at the lookup's own instructions (128 to 145) through the
get, at the round's put (450 to 456) from the test for a file to the
put's end, and at 3 again after. -/

def ramp (a k : Nat) : List Nat := (List.range k).map (· + a)

def phiS : Stmt → Nat → List Nat × Nat
  | .skip, a => ([], a)
  | .seq x y, a =>
      let r1 := phiS x a
      let r2 := phiS y r1.2
      (r1.1 ++ r2.1, r2.2)
  | .ite c t e, a =>
      if c == .eq (.var "f") FdCall.NONE && a == 146 then
        ([146] ++ (phiS t 3).1 ++ [3] ++ (phiS e 450).1, 3)
      else
        let rt := phiS t a
        ([a] ++ rt.1 ++ [rt.2] ++ (phiS e a).1, rt.2)
  | .«while» _ b, a => ([a] ++ (phiS b a).1 ++ [a], a)
  | .call t b, a =>
      if t = FdCall.getCall then (ramp 128 18, 146)
      else if t = FdCall.putCall then (ramp 450 7 ++ [457, 458, 2], 3)
      else phiS b a
  | .ghost b, a => phiS b a
  | .block b, a => phiS b a
  | _, a => ([a], a)

/-- The arm: the ghost at 3, the test for a table at 125, the two
assignments at 126 and 127, the calls from 128. -/
def phiArm : List Nat :=
  [3, 125, 126, 127, 128] ++
    (phiS (chain "which" 0 (shapes.map (linked absAcquire absRelease))) 128).1 ++ [3]

def phiAll : List Nat :=
  [0, 1, 2, 3, 3] ++ phiArm ++ [3, 3] ++ ramp 3 (fdRound absAcquire absRelease).size ++ [458]

end Files.CallsFd
