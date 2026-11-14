-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fd
import files.fdcall
import files.fdtab
import files.fcntl
import files.pipe2call
import files.opencall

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
from, and files/fdtab.lean's `closeS`, with two changes that `linked`
and `closeLinkedS` make and nothing else.

* `link` replaces the body of a call by the callee's own statement,
  by the call's text. `f = fd_file(fd)` is fd.lean's `lookup` on the
  caller's table (fdcall_prims.h: the calling thread's table's
  fd_lookup; the table is in `fdt`, put there by the test as fd.lean's
  own sixth operation puts it). `file_put(f)` is fd.lean's model of
  the put, the compare-and-swap decrement of the file's count. Every
  other call keeps the body fdcall.lean gave it, a load of an answer
  word the program never writes: the O_PATH test, the check, the
  position lock, the use. So what those answer is anything, and that
  they write no word the table's invariant reads is checked of each
  instruction of those bodies (`stutterOK`), where fdcall.lean had it
  from nowhere; that calls.c's functions are those bodies is still
  fdcall_prims.h's contract. For sys_close,
  `t = fd_table()` is the test's `tab` (fdtab_prims.h: the calling
  thread's table) and `r = fd_close(t, fd)` is fd.lean's `close`.
* `rnS` renames the caller's locals that a callee has too: `r` to
  `cr` and `ok` to `cok` (fd.lean's operations have a result and an
  exchange's answer by those names), and for fdtab.lean `t` to `fdt`,
  the name fd.c's every operation takes its table by. The C's locals
  are each function's own, and the model has one namespace for a CPU
  (files/vcount_c.lean's `rnS`, for the same reason). The texts of
  the calls are not renamed: they are the C's.

`calls_texts` says the calls each operation's text makes are those of
fdcall.lean's and fdtab.lean's `calls_eq`, unchanged by the two.

Two ghost statements stand in the linked bodies, proof-only and never
printed: after the lookup, `pf = f`, and after the put, `pf = 0` with
three assignments to a local nothing reads; after fd.lean's close,
one such assignment. They are fd.lean's test's own bookkeeping (`pf`
is the file its round has yet to put) made at the places this text
gets and puts; no word and no local of the C is written by them.

## sys_dup, sys_fcntl and sys_pipe2's three (grain c16)

files/fdtab.lean's `dupS`, files/fcntl.lean's `fcntlS` and
files/pipe2call.lean's `whole` (sys_pipe2, then by its result and
the dispatcher's copy one of sys_pipe2_abort and sys_pipe2_commit),
taken the same way (`dupL`, `fcntlL`, `armB`), onto the two
operations fd.lean's test has in these texts' own shapes (its `opA`
and `opB`).

* `linkD` gives the table's calls fd.lean's statements, by the
  call's text: the lookup (its file then into the caller's own
  local), `fd_install`, `fd_get_cloexec` and `fd_set_cloexec` (each
  result then into the caller's), and `file_put` the decrement.
  `linkP` likewise: `pipe_create` is fd.lean's `makeTwo` (two files
  made with one reference each, or none: files/pipe.h's contract,
  as a body), each `fd_reserve` its reserve from slot 0, each
  `fd_commit` and `fd_unreserve` fd.lean's on the slot and the file
  the text names, each `file_put` the decrement. pipe2_keep and
  pipe2_kept keep the bodies pipe2call.lean gave them, the record
  in five locals, which fd.lean's operation has too.
* Three primitives that answer a test are given a `choose` for
  body, in the place of the load of an answer word their module
  gave them: `file_is_path` in sys_fcntl, `pipe2_flags_ok`, and the
  dispatcher's copy (zero for every byte moved). The model of them
  is the same (any answer, nothing written); as a `choose` it is
  the instruction fd.lean's operation has there, and the text's
  test of the answer is that operation's test.
* `rnD` and `rnP` rename the caller's locals a callee has too (the
  result; `ok`), and give those the operation has by another name
  its name: the table is `fdt`; the file sys_dup and sys_fcntl hold
  is `hf` (the callees use `f`); sys_pipe2's slots are `ra` and
  `rb`, its files `fa` and `fb`, its result `pr`, its flag test's
  answer `fl` and the copy's `go`.
* What the environment picks, it picks before the call, as
  fd.lean's operation does: the descriptor, the install's flag and
  lowest slot, the flag to set, sys_fcntl's request (`armA`). So
  the arguments the texts pass (`false, 0`; `cmd ==
  F_DUPFD_CLOEXEC, (uint32_t)arg`; `(arg & FD_CLOEXEC) != 0`;
  `cx != 0`) are any the environment picks, the texts' own among
  them.

Two ghosts stand in sys_dup, which fd.lean's operation takes as
sys_fcntl's F_DUPFD arm: `cmd = 0` before the call (the request)
and `rf = 0` at its install (the file refuses nothing), where that
operation makes those two choices. sys_dup's put has one ghost
after it, where the operation has a jump this text has not.

## sys_dup2 and sys_dup3 (grain c17)

files/fdtab.lean's `dup2S`, onto fd.lean's sixth operation when its
two descriptors are equal (a lookup and a put) and its eighth when
they differ (fd_dup2). Which is known only after the text has
compared them, so the test picks them into locals of its own (`xo`,
`xn`; `rnX`), the text takes its table into a local of its own
(`dt`), and fd.lean's operation is chosen at the first call on the
table (`walk`, a ghost): `linkX` gives the lookup the choice, the
table, the descriptor handed over (`fd = xo`, answered by fd.lean's
choice of `fd` with that value) and fd.lean's lookup; fd_dup2 the
choice, the table, both descriptors handed over, its flag any (the
text's `false` among them) and fd.lean's dup2; `file_put` the six
calls' put. sys_dup3 is fdtab.lean's `dup3S` the same way: its
refusals touch nothing, and its fd_dup2 is sys_dup2's.

## sys_openat (grain c17)

files/opencall.lean's `openS`, onto fd.lean's fifth operation (a file
made and installed; on the install's failure the round drops it).
The text takes its table, its tests' answer and its file before that
operation is chosen, so into locals of its own (`rnO`: `ot`, `cok`,
`ff`); the resolve and the five tests are a choice of their answer
(any vnode or none and any error; yes or no), so that every way out
is in the program, and each of them touches nothing fd.lean's
program has. `linkO` makes file_open_vnode the operation's making of
a file (`openX`: the operation chosen, a file of the test's taken
from count 0 to 1 or none made, the answer 0 or ENFILE as a function
of the exchange, `enfE`), fd_install the operation's install on the
caller's table and that file (`installO`), and the put after a failed
install the round's drop (`fputO`: the test's record, then the six
calls' put).

## The test

Every CPU runs, forever: any number of descriptor calls (`arms`: with a
table, one of the six of fdcall.lean, sys_close, sys_dup2, sys_dup3 or
sys_openat, on a descriptor the environment picks as fd.lean's test
picks its own, FD_MAX standing for every descriptor out of range), then
the first part of a round of fd.lean's own test, whole (`Fd.roundHead`:
a table made, copied, shared through the box, taken, left; fd.lean's
twelve operations on it; the round's drops), then, where that round ends
with one of its last two operations or neither, by the same choice
sys_dup or sys_fcntl (`armA`), sys_pipe2 with its second half (`armB`),
or nothing. The round's first part is what the callers the call layer
does not have do (clone, exec, exit in proc.c), and what the calls not
yet joined do, as fd.lean models them. A call by a CPU with no table is
not run where its own theorem (`shape_tr`) says it touches nothing; the
branch for no table of sys_close, sys_dup and sys_fcntl is in the
program, never taken by the first (files/calls_fd_sim.lean, `glue_dead`)
and the operation's own branch for the other two and for sys_pipe2.

## Which calls are in

sys_read, sys_write, sys_getdents64, sys_lseek, sys_fstat and
sys_ioctl, fdcall.lean's two shapes, onto fd.lean's sixth operation;
sys_close, fdtab.lean's, onto its seventh; sys_dup2 onto its sixth or
eighth; sys_dup3 onto its eighth; sys_openat onto its fifth; sys_dup
and sys_fcntl onto its
thirteenth; sys_pipe2, sys_pipe2_commit and sys_pipe2_abort onto its
fourteenth, the dispatcher's copy between the halves.

Every call c10's paragraph listed as having a run in fd.lean's test
is in (grain c17).
-/

set_option warningAsError true

namespace Files.CallsFd
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## The caller's locals, apart from the callee's -/

/-- fdcall.lean's statements: the result and the check's answer. -/
def rn (x : String) : String := if x = "r" then "cr" else if x = "ok" then "cok" else x
/-- fdtab.lean's: the result, and the table, which is the callee's
`fdt` (the one argument every call of fd.c's takes by that name). -/
def rnT (x : String) : String := if x = "r" then "cr" else if x = "t" then "fdt" else x

def rnE (ρ : String → String) : Expr → Expr
  | .var x => .var (ρ x)
  | .add a b => .add (rnE ρ a) (rnE ρ b)
  | .mul a b => .mul (rnE ρ a) (rnE ρ b)
  | .mod a b => .mod (rnE ρ a) (rnE ρ b)
  | .sub a b => .sub (rnE ρ a) (rnE ρ b)
  | e => e
def rnR (ρ : String → String) (r : Ref) : Ref := { r with idx := r.idx.map (rnE ρ) }
def rnC (ρ : String → String) : Cond → Cond
  | .eq a b => .eq (rnE ρ a) (rnE ρ b)
  | .ne a b => .ne (rnE ρ a) (rnE ρ b)
  | .lt a b => .lt (rnE ρ a) (rnE ρ b)
  | .and a b => .and (rnC ρ a) (rnC ρ b)
  | .or a b => .or (rnC ρ a) (rnC ρ b)
  | .tt => .tt
def rnS (ρ : String → String) : Stmt → Stmt
  | .seq a b => .seq (rnS ρ a) (rnS ρ b)
  | .assign x e => .assign (ρ x) (rnE ρ e)
  | .load x r => .load (ρ x) (rnR ρ r)
  | .store r e => .store (rnR ρ r) (rnE ρ e)
  | .fetchAdd x r e => .fetchAdd (ρ x) (rnR ρ r) (rnE ρ e)
  | .cas x r a b => .cas (ρ x) (rnR ρ r) (rnE ρ a) (rnE ρ b)
  | .xchg x r e => .xchg (ρ x) (rnR ρ r) (rnE ρ e)
  | .choose x b => .choose (ρ x) (rnE ρ b)
  | .ite c t e => .ite (rnC ρ c) (rnS ρ t) (rnS ρ e)
  | .«while» c b => .«while» (rnC ρ c) (rnS ρ b)
  | .call t b => .call t (rnS ρ b)
  | .ghost b => .ghost (rnS ρ b)
  | .block b => .block (rnS ρ b)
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

/-- `t = fd_table()`: the calling thread's table (fdtab_prims.h),
which is the test's `tab`. -/
def tabLinked : Stmt := .assign "fdt" (.var "tab")

/-- `r = fd_close(t, fd)`: fd.lean's close, its result into the
caller's local, and a ghost where fd.lean's round ends. -/
def closeLinked (acq rel : Stmt) : Stmt :=
  Fd.seqs [Fd.close acq rel, .assign "cr" (.var "r"), nop]

/-- Each call that touches a count or the table given its callee's
statement, by the call's text; every other call as it was. -/
def link (acq rel : Stmt) : Stmt → Stmt
  | .call t b =>
      if t = FdCall.getCall then .call t (getLinked acq rel)
      else if t = FdCall.putCall then .call t putLinked
      else if t = FdTab.tabCall then .call t tabLinked
      else if t = FdTab.closeCall then .call t (closeLinked acq rel)
      else .call t b
  | .seq a b => .seq (link acq rel a) (link acq rel b)
  | .ite c t e => .ite c (link acq rel t) (link acq rel e)
  | .«while» c b => .«while» c (link acq rel b)
  | .ghost b => .ghost (link acq rel b)
  | .block b => .block (link acq rel b)
  | s => s

/-- A statement of fdcall.lean's as the joined program has it. -/
def linked (acq rel : Stmt) (s : Stmt) : Stmt := link acq rel (rnS rn s)

/-- sys_close, fdtab.lean's statement, as the joined program has it. -/
def closeLinkedS (acq rel : Stmt) : Stmt := link acq rel (rnS rnT FdTab.closeS)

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

/-- sys_close by a CPU with a table, on a descriptor the environment
picks. The table is put in `fdt` and the descriptor chosen as
fd.lean's seventh operation has them, before the call; the call's own
`t = fd_table()` then assigns the same table again. -/
def armClose (acq rel : Stmt) : Stmt :=
  .seq (.ghost (.assign "op" (.lit 7)))
    (.ite (.ne (.var "tab") (.lit 0))
      (Fd.seqs [.assign "fdt" (.var "tab"),
                .choose "fd" (.lit (Fd.FDMAX + 1)),
                closeLinkedS acq rel])
      .skip)

/-! ## sys_dup2 and sys_dup3, onto fd.lean's sixth and eighth
operations (grain c17) -/

/-- fdtab.lean's locals in dup2 and dup3: the result; the table,
which these texts take before fd.lean's operation is known, so into a
local of their own (`dt`); the two descriptors, which the test picks
into locals of its own (`xo`, `xn`) and the call hands over. -/
def rnX (x : String) : String :=
  if x = "r" then "cr" else if x = "t" then "dt" else if x = "oldfd" then "xo"
  else if x = "newfd" then "xn" else x

/-- Where fd.lean's program chooses its operation `k`: a ghost in the
call, at the first call that touches the table. -/
def walk (k : Nat) : Stmt := .ghost (.assign "op" (.lit k))

/-- `f = fd_lookup(t, oldfd)`: fd.lean's sixth operation chosen, its
table the caller's (`tab`, fd_table's answer), its descriptor the one
the call compared (`xo`), its lookup, and the test's record of the
file now to be put. -/
def lookupX (acq rel : Stmt) : Stmt :=
  Fd.seqs [walk 6, .assign "fdt" (.var "tab"), .assign "fd" (.var "xo"), Fd.lookup acq rel,
           .ghost (.assign "pf" (.var "f"))]

/-- `r = fd_dup2(t, oldfd, newfd, ...)`: fd.lean's eighth operation
chosen, its table the caller's, its descriptors the two the call
compared, its flag any (dup2's `false` and dup3's among them), its
dup2, the result into the caller's, and a ghost where fd.lean's round
ends. -/
def dup2X (acq rel : Stmt) : Stmt :=
  Fd.seqs [walk 8, .assign "fdt" (.var "tab"), .assign "oldfd" (.var "xo"),
           .assign "newfd" (.var "xn"), .choose "cloexec" (.lit 2), Fd.dup2 acq rel,
           .assign "cr" (.var "r"), nop]

/-- Each call of sys_dup2's and sys_dup3's that touches the table or
a count given fd.lean's statement, by the call's text. -/
def linkX (acq rel : Stmt) : Stmt → Stmt
  | .call t b =>
      if t = FdTab.tabCall then .call t (.assign "dt" (.var "tab"))
      else if t = FdTab.lookupCall "oldfd" then .call t (lookupX acq rel)
      else if t = FdCall.putCall then .call t putLinked
      else if t = FdTab.dup2Call ∨ t = FdTab.dup3Call then .call t (dup2X acq rel)
      else .call t b
  | .seq a b => .seq (linkX acq rel a) (linkX acq rel b)
  | .ite c t e => .ite c (linkX acq rel t) (linkX acq rel e)
  | .«while» c b => .«while» c (linkX acq rel b)
  | .ghost b => .ghost (linkX acq rel b)
  | .block b => .block (linkX acq rel b)
  | s => s

/-- sys_dup2, fdtab.lean's statement, as the joined program has it. -/
def dup2L (acq rel : Stmt) : Stmt := linkX acq rel (rnS rnX FdTab.dup2S)

/-- sys_dup2 by a CPU with a table, on two descriptors the
environment picks into the test's own locals. -/
def armDup2 (acq rel : Stmt) : Stmt :=
  Fd.seqs [.choose "xo" (.lit (Fd.FDMAX + 1)), .choose "xn" (.lit (Fd.FDMAX + 1)),
           .ite (.ne (.var "tab") (.lit 0)) (dup2L acq rel) .skip]

/-- sys_dup3, fdtab.lean's statement, as the joined program has it. -/
def dup3L (acq rel : Stmt) : Stmt := linkX acq rel (rnS rnX FdTab.dup3S)

/-- sys_dup3 by a CPU with a table, on two descriptors as sys_dup2's
and a flag word the environment picks (below O_CLOEXEC + 1: the two
the text accepts, 0 and O_CLOEXEC, and refusals). -/
def armDup3 (acq rel : Stmt) : Stmt :=
  Fd.seqs [.choose "xo" (.lit (Fd.FDMAX + 1)), .choose "xn" (.lit (Fd.FDMAX + 1)),
           .choose "flags" (.lit 524289),
           .ite (.ne (.var "tab") (.lit 0)) (dup3L acq rel) .skip]

/-! ## sys_openat, onto fd.lean's fifth operation (grain c17) -/

/-- opencall.lean's locals: the result; the table, the check's
answer and the file, which the text has before fd.lean's operation
is chosen, so in locals of its own (`ot`, `cok`, `ff`). -/
def rnO (x : String) : String :=
  if x = "r" then "cr" else if x = "t" then "ot" else if x = "ok" then "cok"
  else if x = "f" then "ff" else x

/-- The open's answer as a function of the making's exchange: 0 when
the file was made (`ok` 0), ENFILE when it was not (`ok` the count
found, not 0), with natural subtraction (`1 - (1 - ok)` is 0 or 1),
one assignment so that the answer is a function of `ok` wherever
the text tests it. -/
def enfE : Expr :=
  .mul (.sym "ERR(ENFILE)" (2 ^ 64 - 23)) (.sub (.lit 1) (.sub (.lit 1) (.var "ok")))

/-- `r = file_open_vnode(v, ..., &f)`: fd.lean's fifth operation
chosen and its making of a file (a file of the test's with no
reference takes one, or none is made: fd.lean's `nf`, `ok`), the
answer, and the file into the caller's `f` when one was made. -/
def openX : Stmt :=
  Fd.seqs [walk 5, .choose "nf" (.lit Fd.NF), .assign "nf" (.add (.var "nf") (.lit 1)),
           .cas "ok" (Fd.fcntOf (.var "nf")) (.lit 0) (.lit 1), .assign "cr" enfE,
           .ite (.eq (.var "ok") (.lit 0)) (.assign "ff" (.var "nf")) .skip]

/-- `r = fd_install(t, f, ..., 0)`: fd.lean's install on the caller's
table (`tab`) and the file the open made (`nf`, which the caller's
`f` holds), its flag and lowest slot any (the text's among them), the
result into the caller's. -/
def installO (acq rel : Stmt) : Stmt :=
  Fd.seqs [.assign "fdt" (.var "tab"), .assign "f" (.var "nf"), .choose "cloexec" (.lit 2),
           .choose "minfd" (.lit (Fd.FDMAX + 1)), Fd.install acq rel, .assign "cr" (.var "r")]

/-- `file_put(f)` after an install that failed: the test's record of
the file to drop (fd.lean's `pf = f`), a ghost where fd.lean's round
walks to its drop, and the six calls' put. -/
def fputO : Stmt := Fd.seqs [.ghost (.assign "pf" (.var "f")), nop, putLinked]

/-- Each call of sys_openat's given its model, by the call's text: the
table's and the count's calls fd.lean's statements, the tests a
choice of their answer (`vn_resolve` any vnode or none and any
error), `vnode_put` the body its module gave it. -/
def linkO (acq rel : Stmt) : Stmt → Stmt
  | .call t b =>
      if t = OpenCall.filesCall then .call t (.assign "ot" (.var "tab"))
      else if t = OpenCall.resolveCall then
        .call t (.seq (.choose "v" (.lit 2)) (.choose "cr" (.lit (2 ^ 64))))
      else if t = OpenCall.creatCall ∨ t = OpenCall.exclCall ∨ t = OpenCall.notDirCall ∨
          t = OpenCall.truncCall ∨ t = OpenCall.truncDirCall then .call t (.choose "cok" (.lit 2))
      else if t = OpenCall.openCall then .call t openX
      else if t = OpenCall.installCall then .call t (installO acq rel)
      else if t = OpenCall.fputCall then .call t fputO
      else .call t b
  | .seq a b => .seq (linkO acq rel a) (linkO acq rel b)
  | .ite c t e => .ite c (linkO acq rel t) (linkO acq rel e)
  | .«while» c b => .«while» c (linkO acq rel b)
  | .ghost b => .ghost (linkO acq rel b)
  | .block b => .block (linkO acq rel b)
  | s => s

/-- sys_openat, opencall.lean's statement, as the joined program has
it. -/
def openL (acq rel : Stmt) : Stmt := linkO acq rel (rnS rnO OpenCall.openS)

/-- sys_openat by a CPU with a table. -/
def armOpen (acq rel : Stmt) : Stmt := .ite (.ne (.var "tab") (.lit 0)) (openL acq rel) .skip

/-- One call: one of the six, sys_close, sys_dup2, sys_dup3 or
sys_openat. -/
def arms (acq rel : Stmt) : Stmt :=
  .seq (.choose "kind" (.lit 5))
    (chain "kind" 0
      [arm acq rel, armClose acq rel, armDup2 acq rel, armDup3 acq rel, armOpen acq rel])

/-! ## sys_dup and sys_fcntl, onto fd.lean's thirteenth operation -/

/-- fdtab.lean's and fcntl.lean's locals: the result; the table, the
callee's `fdt`; the file, which the caller holds as fd.lean's `hf`
while the table's own calls use `f`; and the O_PATH test's answer,
fd.lean's `rf` (apart from the six calls' `pa`, which fd.lean's
program has not). -/
def rnD (x : String) : String :=
  if x = "r" then "cr" else if x = "t" then "fdt" else if x = "f" then "hf"
  else if x = "pa" then "rf" else x

/-- Each call of sys_dup's and sys_fcntl's that touches the table or
a count given fd.lean's statement, by the call's text: the lookup
(its file into the caller's `hf`), the install, the flag's read and
set (each result into the caller's), the put (with one ghost after
it, where fd.lean's operation has a jump this text has not). The
install's flag and lowest slot, and the flag set, are the
environment's (`armA`). -/
def linkD (dup : Bool) (acq rel : Stmt) : Stmt → Stmt
  | .call t b =>
      if t = FdTab.tabCall then .call t tabLinked
      else if t = FdTab.lookupCall "fd" then
        .call t (.seq (Fd.lookup acq rel) (.assign "hf" (.var "f")))
      else if t = FdTab.installCall then
        .call t (Fd.seqs [.ghost (.assign "rf" (.lit 0)), Fd.install acq rel, .assign "cr" (.var "r")])
      else if t = Fcntl.installCall then
        .call t (.seq (Fd.install acq rel) (.assign "cr" (.var "r")))
      else if t = Fcntl.getfdCall then .call t (.seq (Fd.getCl acq rel) (.assign "cr" (.var "r")))
      else if t = Fcntl.setfdCall then .call t (.seq (Fd.setCl acq rel) (.assign "cr" (.var "r")))
      else if t = FdCall.pathCall then .call t (.choose "rf" (.lit 2))
      else if t = FdCall.putCall then
        .call t (if dup then .seq (Fd.decr (Fd.fcntOf (.var "hf"))) nop
                 else Fd.decr (Fd.fcntOf (.var "hf")))
      else .call t b
  | .seq a b => .seq (linkD dup acq rel a) (linkD dup acq rel b)
  | .ite c t e => .ite c (linkD dup acq rel t) (linkD dup acq rel e)
  | .«while» c b => .«while» c (linkD dup acq rel b)
  | .ghost b => .ghost (linkD dup acq rel b)
  | .block b => .block (linkD dup acq rel b)
  | s => s

/-- sys_dup and sys_fcntl, fdtab.lean's and fcntl.lean's statements,
as the joined program has them. -/
def dupL (acq rel : Stmt) : Stmt := linkD true acq rel (rnS rnD FdTab.dupS)
def fcntlL (acq rel : Stmt) : Stmt := linkD false acq rel (rnS rnD Fcntl.fcntlS)

/-- sys_dup or sys_fcntl, on a descriptor, a request and arguments
the environment picks: the descriptor, the install's flag and lowest
slot and the flag to set as fd.lean's thirteenth operation picks its
own, before the call; the request any of fcntl's six and others. -/
def armA (acq rel : Stmt) : Stmt :=
  Fd.seqs [.choose "fd" (.lit (Fd.FDMAX + 1)),
           .choose "cloexec" (.lit 2),
           .choose "minfd" (.lit (Fd.FDMAX + 1)),
           .choose "on" (.lit 2),
           .choose "kind" (.lit 2),
           .ite (.eq (.var "kind") (.lit 0))
             (.seq (.ghost (.assign "cmd" (.lit 0))) (dupL acq rel))
             (.seq (.choose "cmd" (.lit 1031)) (fcntlL acq rel))]

/-! ## sys_pipe2's three, onto fd.lean's fourteenth operation -/

/-- pipe2call.lean's locals, each by the name fd.lean's fourteenth
operation has for it: the result, the table, the two slots, the two
files; and the flag test's answer apart from the callee's `ok`. -/
def rnP (x : String) : String :=
  if x = "r" then "pr" else if x = "t" then "fdt" else if x = "ok" then "fl"
  else if x = "a" then "ra" else if x = "b" then "rb"
  else if x = "rd" then "fa" else if x = "wr" then "fb" else if x = "left" then "go" else x

/-- Each call of sys_pipe2's three that touches the table or a count
given fd.lean's statement, by the call's text. pipe2_flags_ok,
pipe2_keep, pipe2_kept and the dispatcher's copy keep the bodies
pipe2call.lean gave them. -/
def linkP (acq rel : Stmt) : Stmt → Stmt
  | .call t b =>
      if t = Pipe2Call.filesCall then .call t tabLinked
      else if t = Pipe2Call.flagsCall then .call t (.choose "fl" (.lit 2))
      else if t = Pipe2Call.copyCall then .call t (.choose "go" (.lit 2))
      else if t = Pipe2Call.createCall then .call t Fd.makeTwo
      else if t = Pipe2Call.rsACall then .call t (Fd.rsvTo "ra" acq rel)
      else if t = Pipe2Call.rsBCall then .call t (Fd.rsvTo "rb" acq rel)
      else if t = Pipe2Call.cmACall then .call t (Fd.cmtOf "ra" "fa" acq rel)
      else if t = Pipe2Call.cmBCall then .call t (Fd.cmtOf "rb" "fb" acq rel)
      else if t = Pipe2Call.unACall then .call t (Fd.unrOf "ra" acq rel)
      else if t = Pipe2Call.unBCall then .call t (Fd.unrOf "rb" acq rel)
      else if t = Pipe2Call.putRdCall then .call t (Fd.decr (Fd.fcntOf (.var "fa")))
      else if t = Pipe2Call.putWrCall then .call t (Fd.decr (Fd.fcntOf (.var "fb")))
      else .call t b
  | .seq a b => .seq (linkP acq rel a) (linkP acq rel b)
  | .ite c t e => .ite c (linkP acq rel t) (linkP acq rel e)
  | .«while» c b => .«while» c (linkP acq rel b)
  | .ghost b => .ghost (linkP acq rel b)
  | .block b => .block (linkP acq rel b)
  | s => s

/-- What the dispatcher runs for pipe2 (pipe2call.lean's `whole`:
sys_pipe2, and when it answered no error the copy and one of
sys_pipe2_abort and sys_pipe2_commit), as the joined program has it. -/
def armB (acq rel : Stmt) : Stmt := linkP acq rel (rnS rnP Pipe2Call.whole)

/-- What every CPU of the joined program runs, forever: any number of
descriptor calls, then a round of fd.lean's test. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (Fd.seqs [
    .choose "again" (.lit 2),
    .«while» (.ne (.var "again") (.lit 0)) (.seq (arms acq rel) (.choose "again" (.lit 2))),
    Fd.roundHead acq rel,
    .choose "op" (.lit 16),
    .ite (.eq (.var "op") (.lit 13)) (armA acq rel)
      (.ite (.eq (.var "op") (.lit 14)) (armB acq rel) .skip)]))

/-- The joined program, over the lock's specification (as fd.lean's
`progA`, which the simulation is onto). -/
def prog : List Instr := compile (test absAcquire absRelease) 0

/-- fd.lean's test is its prologue and its round's two halves,
forever; the joined test has the first whole and the arms in the
second's place. -/
theorem round_eq (acq rel : Stmt) :
    Fd.test acq rel =
      .seq initCpu (.«while» .tt (.seq (Fd.roundHead acq rel) (Fd.roundTail acq rel))) := rfl

/-- The calls each operation's text makes are fdcall.lean's
(`FdCall.calls_eq`): linking and renaming change no call's text. -/
theorem calls_texts (acq rel : Stmt) :
    (shapes.map (linked acq rel)).map FdCall.callTexts = shapes.map FdCall.callTexts ∧
    FdCall.callTexts (closeLinkedS acq rel) = FdCall.callTexts FdTab.closeS := by
  simp [shapes, linked, closeLinkedS, link, rnS, FdCall.shape, FdTab.closeS, FdTab.withTab,
    FdTab.tabCall, FdTab.closeCall, FdCall.shape2, FdCall.path2, FdCall.callTexts,
    FdCall.fstatI, FdCall.ioctlI, FdCall.getCall, FdCall.putCall, FdCall.pathCall, FdCall.lockCall,
    FdCall.unlockCall, FdCall.readI, FdCall.writeI, FdCall.getdentsI, FdCall.lseekI]

/-- The same of sys_dup2, sys_dup3, sys_openat, sys_dup, sys_fcntl and
sys_pipe2's three. -/
theorem calls_texts2 (acq rel : Stmt) :
    FdCall.callTexts (dup2L acq rel) = FdCall.callTexts FdTab.dup2S ∧
    FdCall.callTexts (dup3L acq rel) = FdCall.callTexts FdTab.dup3S ∧
    FdCall.callTexts (openL acq rel) = FdCall.callTexts OpenCall.openS ∧
    FdCall.callTexts (dupL acq rel) = FdCall.callTexts FdTab.dupS ∧
    FdCall.callTexts (fcntlL acq rel) = FdCall.callTexts Fcntl.fcntlS ∧
    FdCall.callTexts (armB acq rel) = FdCall.callTexts Pipe2Call.whole := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-! ## The pc map

Where fd.lean's program stands while the joined one is at each of its
instructions: computed here from the statement, printed as a literal
in files/calls_fd_sim.lean. A call's instructions stand at the
abstract program's `choose` of its operation (3) until the operation
is known, at the lookup's own instructions (128 to 145) through the
get, at the round's put (450 to 456) from the test for a file to the
put's end, and at 3 again after. The arms on the round's end stand
at the operation's own instructions (`phiTail`). -/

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
      else if c == .lt (.sym "ERR_FIRST - 1" (2 ^ 64 - 4096)) (.var "cr") && a == 118 then
        ([118] ++ (phiS t 120).1 ++ [3] ++ (phiS e 3).1, 3)
      else
        let rt := phiS t a
        ([a] ++ rt.1 ++ [rt.2] ++ (phiS e a).1, rt.2)
  | .«while» _ b, a => ([a] ++ (phiS b a).1 ++ [a], a)
  | .call t b, a =>
      if t = FdCall.getCall then (ramp 128 18, 146)
      else if t = OpenCall.fputCall ∧ a = 120 then
        ([120, 121] ++ ramp 450 7 ++ [457, 458, 2], 3)
      else if t = FdCall.putCall then (ramp 450 7 ++ [457, 458, 2], 3)
      else if t = FdTab.lookupCall "oldfd" then ([3, 126, 127] ++ ramp 128 18, 146)
      else if t = FdTab.dup2Call ∨ t = FdTab.dup3Call then
        ([3, 181, 182, 183, 184] ++ ramp 185 40 ++ [225, 225], 3)
      else if t = OpenCall.openCall then ([3, 83, 84, 85, 86, 86, 86, 86], 86)
      else if t = OpenCall.installCall then ([87, 88, 89, 90] ++ ramp 91 27 ++ [118], 118)
      else phiS b a
  | .ghost b, a => phiS b a
  | .block b, a => phiS b a
  | _, a => ([a], a)

/-- The arm: the ghost at 3, the test for a table at 125, the two
assignments at 126 and 127, the calls from 128. -/
def phiArm : List Nat :=
  [3, 125, 126, 127, 128] ++
    (phiS (chain "which" 0 (shapes.map (linked absAcquire absRelease))) 128).1 ++ [3]

/-- sys_close's arm: the ghost at 3, the test for a table at 149, the
two assignments at 150 and 151; the call's own assignment of the
table and its test of it at 152, the branch that test never takes at
30 (a place fd.lean's program is never at), fd.lean's close from 152,
its result and the round's end at 177. -/
def phiClose : List Nat :=
  [3, 149, 150, 151, 152, 152, 30, 30] ++ ramp 152 25 ++ [177, 177, 3]

/-- The arms on the round's end, from its second choice (458): each
instruction at fd.lean's own, or beside it where it writes nothing
fd.lean's program has. Computed by files/calls_fd_phi.py from the two
programs' listings, walked together; files/calls_fd_tab.lean checks
it of every instruction. -/
def phiTail : List Nat :=
  [458, 459, 460, 461, 462, 463, 464, 464, 464, 465, 466, 467, 467, 468, 469, 470, 471, 472, 473,
   474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 487, 488, 498, 499, 500,
   501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519,
   520, 521, 522, 523, 524, 525, 525, 526, 527, 528, 529, 530, 531, 532, 533, 583, 464, 465, 466,
   467, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484,
   485, 486, 487, 487, 488, 489, 490, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501,
   502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520,
   521, 522, 523, 524, 525, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538,
   539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 552, 553, 554, 555, 556,
   557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 572, 573, 574,
   574, 575, 576, 576, 576, 576, 577, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588,
   589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607,
   608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626,
   627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645,
   646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664,
   665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683,
   684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702,
   703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721,
   722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740,
   741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759,
   760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778,
   779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797,
   798, 799, 800, 801, 802, 803, 804, 805]

/-- sys_dup2's arm: the test's two choices and its test for a table at
3; in the call, everything at 3 but the calls on the table: the
lookup at fd.lean's sixth operation (its choice at the ghost, the
table, the descriptor, the lookup), then the put as the six calls',
or fd_dup2 at its eighth (the choice, the table, the descriptors,
the flag, the dup2) and the round's end after it. -/
def phiArmD2 : List Nat := (phiS (armDup2 absAcquire absRelease) 3).1

/-- sys_dup3's arm: everything at 3 but fd_dup2, as in sys_dup2's. -/
def phiArmD3 : List Nat := (phiS (armDup3 absAcquire absRelease) 3).1

/-- sys_openat's arm: everything at 3 but the open, at fd.lean's fifth
operation's choice and making of a file (the answer, the file and the
vnode's put beside its test of the exchange, 86), the install
(87 to 118), and on the install's failure the put (from 120, the
round's drop). -/
def phiOpen : List Nat := (phiS (armOpen absAcquire absRelease) 3).1

/-- An `if` chain's places, every test and jump at 3. -/
def phiChain : List (List Nat) → List Nat
  | [] => []
  | [p] => p
  | p :: r => [3] ++ p ++ [3] ++ phiChain r

def phiAll : List Nat :=
  [0, 1, 2, 3, 3, 3] ++ phiChain [phiArm, phiClose, phiArmD2, phiArmD3, phiOpen] ++ [3, 3] ++
    ramp 3 (Fd.roundHead absAcquire absRelease).size ++ phiTail

end Files.CallsFd
