-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode_inv
import files.resolve
import files.vncall
import files.cwdcall
import files.opencall

/-!
# files/calls_vn.lean

The calls that take a vnode joined to the vnode count's program
(PLAN.md, grains c22 and c23, by c10's construction;
files/calls_fdg.lean is the descriptor side's): a test whose operations are the call layer's
statements with every callee that touches a count given the text
files/vnode.lean's test has for it, so that a CPU inside a call is a
CPU of a program that module's invariant can be carried to
(files/calls_vn_sim.lean has the simulation and the theorems,
files/calls_vn_tab.lean the program and the pc map as literals and
the checks of them).

## The operations

The call modules' statements are taken as they are, not written
again: files/vncall.lean's `atS statAt`, `atS accessAt` and
`readlinkS`, with files/resolve.lean's `resolveS` for the body of
`vn_resolve` and its `startDirS` for the body of `start_dir`, as the
C calls them. Two changes are made, and `calls_texts` says no call's
text is among them.

* `rnS rn` renames the callers' locals that vnode.lean's program has
  too (`e`, `r`, `v`, `f`, `ok`: one namespace for a CPU, where the C
  has scopes), and names resolve's `start` `ls`, the name the test's
  lookup has for the start its caller hands it.
* `link` gives each call a body, by its text.

  What a CPU holds is in the test's two hands, as vnode.lean's
  operations leave it there: a call is made by a CPU with both hands
  empty (`arm`), the vnode a call holds is the hand's (`hv`) and the
  file it holds is the hand's (`hf`), and the callers' own names for
  them (`cv`, `cf`) are assigned from the hands. So `*start = v` and
  `*out = v` assign nothing: the vnode is in the hand already, and the
  hand is what the lookup takes for its start and what the call's
  result is read from. `*start = NULL` likewise: the hand is empty
  (`hand_empty`, files/calls_vn_sim.lean, has that it is).

  `f = fd_file(dirfd)` is the test's seventh operation and then its
  sixth: a descriptor's reference into the hand, and then another
  reference to that file given to a descriptor, which is what a
  lookup in a table is to a module that keeps the descriptors'
  references as a number (`fext`; files/fdg.lean has the table).
  `v = file_vnode_get(f)` is the ninth, `vnode_put(v)` the third,
  `file_put(f)` the eighth: vnode.c's own functions, on the hand.

  `r = vfs_path_of(...)`, sys_getcwd's use, is the fifteenth
  (`pathL`): vfs.c's function by its references, on the hand's vnode
  (`Vn.pathOf`: the root from the context, a reference of its own to
  the vnode, and one more a step up its loop of `vfs_step`, each put),
  then any result, by a choice of its own text so that its place is
  told from the other uses'.

  `r = vfs_lookup(...)` is the thirteenth, vfs.c's lookup by its
  references (`Vn.lkHead`: the root from the context, a reference to
  the start or the working directory, the walk, the root put), with
  the choice of which lookup made by the text (`lkPick`: it is
  vfs_lookup). The caller's `vnode_put(start)` is that operation's
  drop of the start, and the result's way into the hand its last
  instruction, a ghost here: where resolve hands a start in, after
  the start's put; where it hands none, at the lookup's end.

  Every other call answers a test or uses the vnode, and is a choice
  of its answer (`resolve_path_empty`, `resolve_at_empty`,
  `resolve_path_absolute`, `cwd_is_dir`, `vn_stat_flags_ok`, `vn_access_mode_ok`; the
  uses `file_stat`, `file_access`, `vn_stat`, `vn_access`, `vn_readlink`, any result): the
  module's own model of them was a load of an answer word, which in
  one program from one initial state would answer zero for ever.
  That they write no word and no local vnode.lean's program has is
  checked of each instruction (files/calls_vn_tab.lean); that
  calls.c's functions are such bodies is vncall_prims.h's and
  resolve_prims.h's contract still.

`go j` is where the test's program chooses its operation `j` and
walks its chain of tests (a ghost: the test's `op`), `home` the three
jumps that take it back to its loop's top.

## The test

Every CPU runs, forever: any number of calls, then a round of
vnode.lean's own test, whole. A call is made with both hands empty,
on a descriptor, flags and a mode the environment picks. The round
is what the rest of the kernel does with vnodes and files (the
filesystems, the descriptors, the mounts, the contexts' words as
`ext`), as vnode.lean models it.

## Which calls are in

sys_stat, sys_faccessat and sys_readlinkat (files/vncall.lean), with
resolve and start_dir (files/resolve.lean) inside each; sys_chdir
(files/cwdcall.lean): its lookup is the test's, from no start, and
`fscontext_set_cwd` is `setCwdL`, a context's taking of the hand's
reference and its drop of the one it had as this module sees a
context (the count `ext`); sys_openat (files/opencall.lean), its
vnode half: the resolve, the tests, `file_open_vnode` (vnode.c's
own, the test's fourth operation: the file's reference to the vnode
taken and stored, the file put if its open refuses), the vnode's
put, and the install as `installL`; sys_getcwd (files/cwdcall.lean):
`fscontext_cwd` is `cwdL`, a context's reference into the hand and
another to that vnode given back, `vfs_path_of` the test's fifteenth
operation, the put the hand's, and `clamp_len` its own statement (files/pack.lean's, on the
caller's locals).

## The one plain store

sys_getcwd stores twice to `*len`, the caller's own word (the
dispatcher's local; the model's word `len`): `*len = 0` first and the
path's length on success. They are the joined program's only plain
stores, and no instruction of it loads or exchanges that word
(`prog_dead`, files/calls_vn_sim.lean). So the program is not
store-free, and its x86-TSO theorems are by model/Erase.lean's
`ReachT_dead` instead of `ReachT_storeFree`: every state it reaches
under x86-TSO has, off `len`, the CPUs and the memory of a state it
reaches under SC, and every theorem here reads the CPUs and the
counts' words only.

## One sys_openat, two joins

files/calls_fdg.lean has the same statement joined to the descriptor
table's program: there the resolve is a choice of its answer, the
open is fdg.lean's making of a file and the install fdg.lean's own
instructions; here the resolve and the open are vnode.c's and the
install is a choice. They meet at `file_open_vnode` and
`fd_install`: each program proves its own module's count across the
call and takes the other module's steps as any answer. They are two
programs, not one: a single program with both modules' instructions
is a join of the two modules first (as files/vcount.lean joins
vnode.lean and fscontext.lean), and is owed.
-/

set_option warningAsError true

namespace Files.CallsVn
open Model

/-! ## The callers' locals, apart from the test's -/

/-- The call modules' locals that vnode.lean's program has too, each
under a name of the caller's own; and resolve's `start`, which is the
lookup's `ls`. -/
def rn (x : String) : String :=
  if x = "e" then "ce" else if x = "r" then "cr" else if x = "v" then "cv"
  else if x = "f" then "cf" else if x = "ok" then "cok" else if x = "start" then "ls" else x

/-- A statement with its locals renamed (files/calls_fdg.lean's
`rnS`, written again so that this side builds without the
descriptor table's family). A call's text is not renamed: it is the
C's. -/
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

/-- An `if` chain on `x`. -/
def chain (x : String) : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (.var x) (.lit k)) s (chain x (k + 1) r)

/-! ## The callees' bodies -/

/-- Where the test's program chooses its operation `j`. -/
def go (j : Nat) : Stmt := .ghost (.assign "op" (.lit j))

/-- A ghost where the test's program makes a jump this text has not. -/
def hm : Stmt := .ghost (.assign "h_" (.lit 0))

/-- A ghost assignment to a local nothing reads. -/
def nop : Stmt := .ghost (.assign "g_" (.lit 0))

/-- The test's operation `j`, by its own text, and the three jumps
back to the loop's top. -/
def run (j : Nat) : Stmt := Vn.seqs [go j, Vn.ops.getD j .skip, hm, hm, hm]

/-- The lookup is vfs_lookup: the choice the test's operation makes,
made by the text. -/
def lkPick : Stmt := .ghost (.assign "lk" (.lit 0))

/-- An answer of the test's program as the caller reads it: that
program has of an error only that there is one (its `r` is 0 or 1),
and the callers test for errors by their values. -/
def errOf (x : String) : Expr := .mul (.var x) (.sym "ERR(ENOENT)" (2 ^ 64 - 2))

/-- `r = vfs_lookup(start, ...)`: the test's lookup to the root's
put, and its answer into the caller's. The start's put and the
result's way into the hand follow in the caller's text (`link`). -/
def lookupL : Stmt := Vn.seqs [go 13, Vn.lkHead lkPick, .assign "cr" (errOf "r")]

/-- Where the test's program tests for a start it was not handed. -/
def noStart : Stmt := .ghost (.assign "t_" (.lit 0))

/-- `r = vfs_lookup(NULL, ...)`: the same with no start, so with
nothing to put after it: the result into the hand, and the three
jumps home. -/
def lookupNullL : Stmt :=
  Vn.seqs [go 13, Vn.lkHead lkPick, .assign "cr" (errOf "r"), noStart, Vn.lkRes, hm, hm, hm]

/-- A choice of a yes or a no, or of any value. -/
def pick (x : String) : Stmt := .choose x (.lit 2)
def any (x : String) : Stmt := .choose x (.lit (2 ^ 64))

/-- `r = file_open_vnode(v, ..., &f)`: the test's fourth operation
(vnode.c's own function on the hand's vnode, the file made into the
file hand), the file into the caller's `f`, and the answer: no error
exactly when there is a file. -/
def openL : Stmt :=
  Vn.seqs [run 4, .assign "cf" (.var "hf"),
           .assign "cr" (.mul (.sym "ERR(ENFILE)" (2 ^ 64 - 23)) (.sub (.lit 1) (.var "hf")))]

/-- `r = fd_install(t, f, ...)`, as this module sees a descriptor
table: it takes the file's reference over or answers an error and
takes nothing (fd.h; files/fdg.lean proves the install, and
files/calls_fdg.lean has this call's instructions on that side). A
descriptor's reference is the count `fext` here, so taking the
reference over is the test's sixth operation and its eighth:
another reference given to a descriptor, and the hand's put. -/
def installL : Stmt :=
  Vn.seqs [pick "ci", .ite (.eq (.var "ci") (.lit 0)) (Vn.seqs [run 6, run 8]) .skip,
           .assign "cr" (.mul (.var "ci") (.sym "ERR(EMFILE)" (2 ^ 64 - 24)))]

/-- `cwd = fscontext_cwd(fs)`, as this module sees a context: a
reference kept elsewhere taken into the hand and another to that
vnode given back (the test's second operation and its first), or
none where the test's choice finds none kept. The C always finds
one (files/fscontext.lean, `never_null`): the model has more runs. -/
def cwdL : Stmt := Vn.seqs [run 2, run 1, .assign "cwd" (.var "hv")]

/-- `fscontext_set_cwd(fs, v)`, likewise: the context takes the
caller's reference over (a reference to the hand's vnode kept
elsewhere and the hand's put: the first operation and the third) and
drops the one it had (one kept elsewhere taken and put: the second
and the third). -/
def setCwdL : Stmt := Vn.seqs [run 1, run 3, run 2, run 3]

/-- `r = vfs_path_of(cwd, cwd_scratch(), n)`: the test's fifteenth
operation, vfs.c's function by its references (`Vn.pathOf`: the root
from the context, a reference of its own to the hand's vnode, one
more up each step of its loop, every one put), and then any result:
the model has of the path only that references are taken and put.
The choice is into a local of its own, so that the instruction is
not the other uses' (`useI`, files/calls_vn_tab.lean): what is known
at this use is less, the vnode may be none (`cwdL`), and then the
operation does nothing. The operation is the test's last, so two
jumps take it home where the others have three. -/
def pathL : Stmt :=
  Vn.seqs [go 14, Vn.ops.getD 14 .skip, hm, hm, any "cp", .assign "cr" (.var "cp")]

/-- Each call given its body, by its text. -/
def link : Stmt → Stmt
  | .call t b =>
      if t = "*start = NULL" ∨ t = "*start = v" ∨ t = "*out = v" then .call t nop
      else if t = "f = fd_file(dirfd)" then
        .call t (Vn.seqs [run 7, run 6, .assign "cf" (.var "hf")])
      else if t = "v = file_vnode_get(f)" then .call t (Vn.seqs [run 9, .assign "cv" (.var "hv")])
      else if t = "vnode_put(v)" then .call t (run 3)
      else if t = "file_put(f)" then .call t (run 8)
      else if t = Resolve.lookCall then .call t lookupL
      else if t = Resolve.lookNullCall then .call t lookupNullL
      else if t = CwdCall.lookCall ∨ t = "r = cwd_lookup(true, &v)" then
        .call t (.seq lookupNullL (.assign "cv" (.var "hv")))
      else if t = "cwd = fscontext_cwd(fs)" then .call t cwdL
      else if t = "vnode_put(cwd)" then .call t (run 3)
      else if t = "fscontext_set_cwd(fs, v)" then .call t setCwdL
      else if t = "r = vfs_path_of(cwd, cwd_scratch(), n)" then .call t pathL
      else if t = "fs = cwd_fs()" then .call t (pick "fs")
      else if t = "ok = cwd_is_dir(v)" then .call t (pick "cok")
      else if t = "t = fd_table()" then .call t (pick "t")
      else if t = OpenCall.exclCall ∨ t = OpenCall.notDirCall ∨ t = OpenCall.truncCall ∨
          t = OpenCall.truncDirCall ∨ t = OpenCall.creatCall then .call t (pick "cok")
      else if t = OpenCall.openCall then .call t openL
      else if t = OpenCall.installCall then .call t installL
      else if t = "vnode_put(start)" then .call t Vn.dropHand
      else if t = "r = start_dir(dirfd, &start)" then .call t (link b)
      else if t = "e = resolve_path_empty()" then .call t (pick "ce")
      else if t = "a = resolve_at_empty(atflags)" then .call t (pick "a")
      else if t = "b = resolve_path_absolute()" then .call t (pick "b")
      else if t = "d = cwd_is_dir(v)" then .call t (pick "d")
      else if t = "ok = vn_access_mode_ok(mode)" ∨ t = "ok = vn_stat_flags_ok(atflags)" then
        .call t (pick "cok")
      else if t = "r = file_stat(f)" ∨ t = "r = file_access(f, mode, atflags)" then
        -- A file use, distinct from the vnode uses marked by choose "cr".
        .call t (.seq (any "fr") (.assign "cr" (.var "fr")))
      else if t = "r = vn_stat(v)" ∨ t = "r = vn_access(v, mode, atflags)" ∨ t = "r = vn_readlink(v)" then
        .call t (any "cr")
      else .call t b
  | .seq a b => .seq (link a) (link b)
  | .ite c t e =>
      if c == .ne (.var "ls") Vn.NONE then Vn.seqs [.ite c (link t) (link e), Vn.lkRes, hm, hm, hm]
      else .ite c (link t) (link e)
  | .«while» c b => .«while» c (link b)
  | .ghost b => .ghost (link b)
  | .block b => .block (link b)
  | s => s

/-- resolve, files/resolve.lean's statement, as the joined program
has it. -/
def resolveL : Stmt := link (rnS rn Resolve.resolveS)

/-- `v = vn_resolve(dirfd, atflags, &r)` (calls.c): resolve, and its
vnode or NULL, which is the hand. -/
def vnResolveL : Stmt := .seq resolveL (.assign "cv" (.var "hv"))

/-- The callers of vn_resolve: its body given, then `link`. -/
def linkV : Stmt → Stmt
  | .call t b =>
      if t = "v = vn_resolve(dirfd, atflags, &r)" ∨
          t = "v = access_resolve(dirfd, atflags, &r)" ∨ t = VnCall.rlGetCall ∨
          t = OpenCall.resolveCall then
        .call t vnResolveL
      else link (.call t b)
  | .seq a b => .seq (linkV a) (linkV b)
  | .ite c t e => .ite c (linkV t) (linkV e)
  | .«while» c b => .«while» c (linkV b)
  | .ghost b => .ghost (linkV b)
  | .block b => .block (linkV b)
  | s => s

/-- A statement of files/vncall.lean's as the joined program has it. -/
def linked (s : Stmt) : Stmt := linkV (rnS rn s)

/-! ## The test -/

/-- The calls, the call modules' statements. -/
def calls : List Stmt :=
  [VnCall.atS VnCall.statAt, VnCall.atS VnCall.accessAt, VnCall.readlinkS, CwdCall.chdirS,
   OpenCall.openS, CwdCall.getcwdS]

/-- One call by a CPU with both hands empty, on a descriptor, flags
and a mode the environment picks. -/
def arm : Stmt :=
  .ite (.and (.eq (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0)))
    (Vn.seqs [any "dirfd", any "atflags", any "mode", any "flags", any "n",
              .choose "kind" (.lit calls.length),
              chain "kind" 0 (calls.map linked)])
    .skip

/-- What every CPU of the joined program runs, forever: any number of
calls, then a round of vnode.lean's test. -/
def test : Stmt :=
  .«while» .tt (Vn.seqs [
    .choose "again" (.lit 2),
    .«while» (.ne (.var "again") (.lit 0)) (.seq arm (.choose "again" (.lit 2))),
    .choose "op" (.lit 15), Vn.opChain 0 Vn.ops])

/-- The joined program. -/
def prog : List Instr := compile test 0

set_option maxRecDepth 4096 in
/-- The calls each statement's text makes are its module's
(`VnCall.calls_eq`, `Resolve.calls_eq`): linking and renaming change
no call's text, in the callers, in resolve or in start_dir. -/
theorem calls_texts :
    (calls.map linked).map VnCall.callTexts = calls.map VnCall.callTexts ∧
    VnCall.callTexts resolveL = VnCall.callTexts Resolve.resolveS ∧
    VnCall.callTexts (link (rnS rn Resolve.startDirS)) =
      VnCall.callTexts Resolve.startDirS := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Files.CallsVn
