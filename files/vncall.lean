-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# files/vncall.lean

The vnode calls' one shape, get, use, put (PLAN.md, F1b's g9 as the
owner decided it on 2026-11-13; grain c5, by imitation of
files/fdcall.lean, grain c1), and its instances, emitted as
files/vncall.c by vncall_gen.lean in place of files/calls.c's
hand-written sys_stat, sys_faccessat and sys_readlinkat, and
sys_statfs (u1e2):

    [ok = <the instance's check>(arg);  -- before the get, nothing got
     if (ok == 0) {
         r = <the instance's errno>;
     } else {]
         v = vn_resolve(dirfd, a, &r);  -- get: a vnode with a reference,
                                        -- or NULL and the error in r
         if (v != NULL) {
             r = <the instance's use>;  -- reads the vnode
             vnode_put(v);              -- put: the one drop
         }
     [}]
    return r;

    instance         check                    errno         get's a      use
    sys_stat         vn_stat_flags_ok(atflags) ERR(EINVAL)  atflags      vn_stat(v)
    sys_faccessat    vn_access_mode_ok(mode)  ERR(EINVAL)   atflags      vn_access(v, mode, atflags)
    sys_readlinkat   (none)                                 (below)      vn_readlink(v)
    sys_statfs       (none)                                 0            vn_statfs(v)

    (below): AT_SYMLINK_NOFOLLOW

The get's `a` is resolve's atflags, and with it the follow flag of
the path's last component (files/resolve.lean, `resolve_follows`;
grain F4f): stat follows a last symbolic link unless its atflags
hold AT_SYMLINK_NOFOLLOW (lstat's and newfstatat's, from the
dispatcher), faccessat takes the same flag from faccessat2
(zero for access and faccessat), and
readlinkat does not, as Linux's do_readlinkat looks its path up with
no LOOKUP_FOLLOW, and statfs follows (Linux's user_statfs looks up
with LOOKUP_FOLLOW; the dispatcher passes AT_FDCWD as dirfd). The flag is the text of the get's call, pinned by
`calls_eq`; the model's get answers anything whatever it is.

For sys_stat and sys_faccessat, atS runs the check and takes a
flagged empty path on a descriptor through fd_file, file_stat or
file_access, and file_put. The vnode arm above covers every other
path. at_tr proves the result, the choice of arm and the single use
and matching put for either kind of reference.

sys_readlinkat takes the empty path first, before resolve is asked
(grain c15; Linux's do_readlinkat looks it up from dirfd, as if
AT_EMPTY_PATH were given, and answers ENOENT for what is no link):

    e = resolve_path_empty();
    if (e != 0) {
        if (dirfd == AT_FDCWD) {
            r = ERR(ENOENT);             -- the cwd: a directory
        } else {
            f = fd_file(dirfd);          -- get: the file, a reference
            if (f == NULL) {
                r = ERR(EBADF);
            } else {
                v = file_vnode_get(f);   -- get: its vnode, a reference
                if (v == NULL) {
                    r = ERR(ENOENT);     -- no vnode (a pipe): no link
                } else {
                    r = vn_readlink(v);
                    if (r == ERR(EINVAL)) {
                        r = ERR(ENOENT); -- not a link
                    }
                    vnode_put(v);
                }
                file_put(f);             -- the file's one put
            }
        }
    } else {
        <get, use, put, as above>
    }

The get is calls.c's `resolve` (the path buffer against the dirfd,
AT_EMPTY_PATH honoured), which stays hand-written there (grain c9
proves it); here it is the primitive `vn_resolve`, whose answer is
the vnode or NULL with the error in `r`. `resolve` answers 0 with a
vnode or an error with none (vfs_walk, files/vnode.c, returns 0 only
with `*out` set; start_dir likewise), so `v != NULL` is the C's
`!IS_ERR(r)` and the paths are the hand-written C's, errno for errno.

## Adding an instance

A call of this shape is one `Inst` (the C name, the check before the
get if any, the get's call text, the use's call text), one `fnOf` of
it in vncall_gen.lean's list, and its theorems are `shape_tr` at that
`Inst`, one line (`statfs_tr` below), and its calls spelled out in
`calls_eq`, one conjunct. The check and the use are named by the
text of their calls: their primitives go in vncall_prims.h with their
contracts, and a use must touch no count (`shape_calls` lists what is
called). `shape_tr` is proved once, for every `Inst`.

## The model

Each primitive is a `call` whose text is printed and whose body the
proof runs (model/Seq.lean). A body reads the primitive's answer from
a word of its own that the program never writes, and the theorems
are stated for every memory, so they hold whatever each primitive
answers:

* the check: `achk` at its argument, zero or not.
* `vn_resolve(dirfd, a, &r)`: the words `avn` and `aerr` at `dirfd`,
  the vnode (NULL or not) and the error. A vnode comes with one
  reference for the caller; the ghost `gets` counts it.
* the use: `ause` at the vnode, the result; the ghost `used` records
  that it ran.
* `vnode_put(v)`: the ghosts `puts` and `putv` count the put and name
  its vnode.

## What is proved

Of every instance, from every memory and from locals with the ghosts
at zero, the call runs, in at most `(shape i).size` instructions, to
(`shape_tr`, the structure `Post`):

* the result: the check's errno when it fails (nothing got), else the
  get's error when it answers no vnode, else what the use returned;
* the reference: a run that got a vnode puts it exactly once, and
  that vnode (`gets` is 1 and `puts` is 1 with `putv` the vnode; both
  0 with none); and the calls the text makes are the check, the get,
  the use and the put in order and no other (`shape_calls`,
  `calls_eq`), of which only the get and the put touch a count by
  their contracts (vncall_prims.h);
* the use runs exactly when the check passed and a vnode was got;
* memory is as it was: the program stores nothing.

Of readlinkat (`readlink_tr`, the structure `RPost`): the result
errno for errno as above (`rlR`); resolve asked exactly when the path
is not empty; the file got exactly when the empty path's dirfd names
one, put once; the vnode got (the descriptor's, or resolve's) put
once and used once; memory as it was.

As c1's, the reference theorem is the balance on the program's own
runs; the link to files/vnode.lean's invariant (that a CPU inside the
call is covered by vnode_count's equation) is the larger model's
(grain c10's kind) and is not claimed. That the check, the get's
other effects and the uses write no word that invariant reads is by
contract (vncall_prims.h); no proof reads it.

What is assumed beyond the model: the primitives' contracts
(vncall_prims.h; calls.c, trusted: `resolve`, `stat_of`, the mode
tests, and the path tests and fd_file, whose
contracts are resolve_prims.h's and fdcall_prims.h's); vnode_put,
file_vnode_get and file_put are files/vnode.lean's (emitted). The arguments
are uint64_t in C and naturals here; no arithmetic is done on them.
-/

set_option warningAsError true

namespace Files.VnCall
open Model Model.Seq

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0
def one (x : String) : Stmt := .ghost (.assign x (.add (v x) (.lit 1)))

def B : Bounds := fun _ _ => none

/-- A check made before the get: its call text (`ok = ...`), the
argument it reads, and the errno when it fails. -/
structure Pre where
  check : String
  arg : String
  errName : String
  errVal : Nat

/-- One call of the shape: its C name, its check if any, the get's
call text (`v = vn_resolve(...)`) and the use's (`r = ...`). -/
structure Inst where
  name : String
  pre : Option Pre
  get : String
  use : String

def putCall : String := "vnode_put(v)"

/-! ## The primitives' bodies, as the proof runs them -/

def checkBody (arg : String) : Stmt := .load "ok" (Ref.at "achk" (v arg))
def getBody : Stmt :=
  .seq (.load "v" (Ref.at "avn" (v "dirfd")))
    (.seq (.load "r" (Ref.at "aerr" (v "dirfd"))) (.ite (.ne (v "v") NONE) (one "gets") .skip))
def useBody : Stmt := .seq (one "used") (.load "r" (Ref.at "ause" (v "v")))
def putBody : Stmt := .seq (one "puts") (.ghost (.assign "putv" (v "v")))

/-! ## The shape -/

/-- get, use, put, with the get's body given. -/
def coreB (i : Inst) (gb : Stmt) : Stmt :=
  .seq (.call i.get gb)
    (.ite (.ne (v "v") NONE) (.seq (.call i.use useBody) (.call putCall putBody)) .skip)

/-- get, use, put. -/
def core (i : Inst) : Stmt := coreB i getBody

/-- The check, if any, then get, use, put. -/
def shape (i : Inst) : Stmt :=
  match i.pre with
  | none => core i
  | some p =>
    .seq (.call p.check (checkBody p.arg))
      (.ite (.eq (v "ok") (.lit 0)) (.assign "r" (.sym p.errName p.errVal)) (core i))

/-! ## The instances -/

/-- readlinkat's get: its last component is not followed. -/
def rlGetCall : String := "v = vn_resolve(dirfd, AT_SYMLINK_NOFOLLOW, &r)"
def readlinkI : Inst :=
  { name := "sys_readlinkat", pre := none, get := rlGetCall,
    use := "r = vn_readlink(v)" }
def statfsI : Inst :=
  { name := "sys_statfs", pre := none, get := "v = vn_resolve(dirfd, 0, &r)",
    use := "r = vn_statfs(v)" }

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "gets" = 0 ∧ l "puts" = 0 ∧ l "used" = 0

/-- Whether the check before the get passes (none passes). -/
def passes : Option Pre → Store → Loc → Bool
  | none, _, _ => true
  | some p, g, l => g "achk" (l p.arg) != 0

/-- The errno of a failed check. -/
def errOf : Option Pre → Nat
  | none => 0
  | some p => p.errVal

/-- What a run of instance `i` from memory `g0` and locals `l0` ends
in. The vnode the get answers is `g0 "avn" (l0 "dirfd")`. -/
structure Post (i : Inst) (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- A failed check: its errno, and nothing got. -/
  refused : passes i.pre g0 l0 = false → l "r" = errOf i.pre
  /-- No vnode: the get's error. -/
  noVnode : passes i.pre g0 l0 = true → g0 "avn" (l0 "dirfd") = 0 → l "r" = g0 "aerr" (l0 "dirfd")
  /-- A vnode: the use's result. -/
  result : passes i.pre g0 l0 = true → g0 "avn" (l0 "dirfd") ≠ 0 →
    l "r" = g0 "ause" (g0 "avn" (l0 "dirfd"))
  /-- One reference got with a vnode, none without. -/
  gets : l "gets" = if passes i.pre g0 l0 = true ∧ g0 "avn" (l0 "dirfd") ≠ 0 then 1 else 0
  /-- Put exactly as often as got. -/
  puts : l "puts" = l "gets"
  /-- The put is of the vnode got. -/
  putv : l "gets" ≠ 0 → l "putv" = g0 "avn" (l0 "dirfd")
  /-- The use ran exactly when a vnode was got. -/
  used : l "used" = l "gets"

variable {id : Nat}

/-- The shape, of every instance. -/
theorem shape_tr (i : Inst) (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape i).size (fun g l => g = g0 ∧ l = l0) (shape i) (Post i g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, hused⟩ := h0
    obtain ⟨name, pre, get, use⟩ := i
    cases pre with
    | none =>
      simp only [shape, core, coreB, getBody, useBody, putBody, one, wp, v, NONE, Ref.at, Ref.eval,
        Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq, ite_true, ite_false, true_and]
      by_cases hv : g "avn" (l "dirfd") = 0 <;>
      simp [hv, hgets, hputs, hused] <;>
      constructor <;> simp [passes, errOf, hv, hgets, hputs, hused]
    | some p =>
      simp only [shape, core, coreB, checkBody, getBody, useBody, putBody, one, wp, v, NONE, Ref.at,
        Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq, ite_true, ite_false,
        true_and]
      by_cases hk : g "achk" (l p.arg) = 0 <;>
      by_cases hv : g "avn" (l "dirfd") = 0 <;>
      simp [hk, hv, hgets, hputs, hused] <;>
      constructor <;> simp [passes, errOf, hk, hv, hgets, hputs, hused])

/-- The calls a statement's text makes, in order (a call's body is
the model of its callee and is not the caller's text). -/
def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The shape's calls: the check if any, the get, the use, the put,
and no other. -/
theorem shape_calls (i : Inst) :
    callTexts (shape i) = (i.pre.map (·.check)).toList ++ [i.get, i.use, putCall] := by
  obtain ⟨name, pre, get, use⟩ := i
  cases pre <;> simp [shape, core, coreB, callTexts]

/-! ## The instances' theorems -/

theorem statfs_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape statfsI).size (fun g l => g = g0 ∧ l = l0) (shape statfsI)
      (Post statfsI g0 l0) :=
  shape_tr statfsI g0 l0 h0

/-! ## readlinkat: the empty path looked up from dirfd itself

Linux's do_readlinkat looks its path up with LOOKUP_EMPTY, as if
AT_EMPTY_PATH were given, and answers ENOENT, not EINVAL, for an empty
path that names no link (grain c15). Here the empty path is taken
before resolve is asked: AT_FDCWD names the cwd, a directory, so
ENOENT; else the descriptor's file (EBADF with none) and its vnode
(ENOENT with none: a pipe is no link), vn_readlink's answer with its
EINVAL (not a link) read as ENOENT. Any other path is the shape's
get, use, put, with the ghost `asked` counting resolve's calls. -/

def atFdcwd : Nat := 2 ^ 64 - 100
def eBADF : Nat := 2 ^ 64 - 9
def eNOENT : Nat := 2 ^ 64 - 2
def eINVAL : Nat := 2 ^ 64 - 22

def fileGetBody : Stmt :=
  .seq (.load "f" (Ref.at "afile" (v "dirfd"))) (.ite (.ne (v "f") NONE) (one "fgets") .skip)
def vnGetBody : Stmt :=
  .seq (.load "v" (Ref.at "afv" (v "f"))) (.ite (.ne (v "v") NONE) (one "gets") .skip)
def filePutBody : Stmt := .seq (one "fputs") (.ghost (.assign "putf" (v "f")))
def askedBody : Stmt := .seq (one "asked") getBody

/-- The empty path: dirfd's own vnode, read as a link or ENOENT. -/
def emptyS : Stmt :=
  .ite (.eq (v "dirfd") (.sym "AT_FDCWD" atFdcwd)) (.assign "r" (.sym "ERR(ENOENT)" eNOENT))
    (.seq (.call "f = fd_file(dirfd)" fileGetBody)
      (.ite (.eq (v "f") NONE) (.assign "r" (.sym "ERR(EBADF)" eBADF))
        (.seq (.call "v = file_vnode_get(f)" vnGetBody)
          (.seq
            (.ite (.eq (v "v") NONE) (.assign "r" (.sym "ERR(ENOENT)" eNOENT))
              (.seq (.call readlinkI.use useBody)
                (.seq
                  (.ite (.eq (v "r") (.sym "ERR(EINVAL)" eINVAL))
                    (.assign "r" (.sym "ERR(ENOENT)" eNOENT)) .skip)
                  (.call putCall putBody))))
            (.call "file_put(f)" filePutBody)))))

/-- sys_readlinkat: the empty path first, else get, use, put. -/
def readlinkS : Stmt :=
  .seq (.call "e = resolve_path_empty()" (.load "e" (Ref.scalar "apempty")))
    (.ite (.ne (v "e") (.lit 0)) emptyS (coreB readlinkI askedBody))

/-- The ghosts at zero, at entry. -/
def RStart (l : Loc) : Prop :=
  Start l ∧ l "fgets" = 0 ∧ l "fputs" = 0 ∧ l "asked" = 0

/-- The path is empty, as answered; the file dirfd names and its vnode. -/
abbrev pathEmpty (g : Store) : Prop := g "apempty" 0 ≠ 0
def fileOf (g : Store) (l : Loc) : Nat := g "afile" (l "dirfd")
def vnOf (g : Store) (l : Loc) : Nat := g "afv" (fileOf g l)

/-- Whether a file was got: the empty path on a descriptor that names one. -/
abbrev gotFile (g : Store) (l : Loc) : Prop :=
  pathEmpty g ∧ l "dirfd" ≠ atFdcwd ∧ fileOf g l ≠ 0

/-- The vnode got, 0 for none: the descriptor's for the empty path,
resolve's for any other. -/
def rlV (g : Store) (l : Loc) : Nat :=
  if pathEmpty g then (if gotFile g l then vnOf g l else 0) else g "avn" (l "dirfd")

/-- readlinkat's result, errno for errno. -/
def rlR (g : Store) (l : Loc) : Nat :=
  if pathEmpty g then
    (if l "dirfd" = atFdcwd then eNOENT
     else if fileOf g l = 0 then eBADF
     else if vnOf g l = 0 then eNOENT
     else if g "ause" (vnOf g l) = eINVAL then eNOENT
     else g "ause" (vnOf g l))
  else if g "avn" (l "dirfd") = 0 then g "aerr" (l "dirfd")
  else g "ause" (g "avn" (l "dirfd"))

structure RPost (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  r : l "r" = rlR g0 l0
  /-- resolve is asked exactly when the path is not empty. -/
  asked : l "asked" = if pathEmpty g0 then 0 else 1
  /-- One file reference got exactly when the empty path's descriptor
  names a file, put exactly once, and the put is of that file. -/
  fgets : l "fgets" = if gotFile g0 l0 then 1 else 0
  fputs : l "fputs" = l "fgets"
  putf : l "fgets" ≠ 0 → l "putf" = fileOf g0 l0
  /-- One vnode reference got exactly when there is a vnode, put
  exactly once, and the put is of that vnode. -/
  gets : l "gets" = if rlV g0 l0 ≠ 0 then 1 else 0
  puts : l "puts" = l "gets"
  putv : l "gets" ≠ 0 → l "putv" = rlV g0 l0
  /-- The use ran exactly when a vnode was got. -/
  used : l "used" = l "gets"

theorem readlink_tr (g0 : Store) (l0 : Loc) (h0 : RStart l0) :
    Tr B id readlinkS.size (fun g l => g = g0 ∧ l = l0) readlinkS (RPost g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨⟨hgets, hputs, hused⟩, hfg, hfp, has⟩ := h0
    simp only [readlinkS, emptyS, coreB, readlinkI, askedBody, getBody, fileGetBody, vnGetBody,
      filePutBody, useBody, putBody, one, wp, v, NONE, Ref.at, Ref.scalar, Ref.eval, Expr.eval,
      Cond.eval, inB, B, upd_apply, String.reduceEq, ite_true, ite_false, true_and]
    by_cases hp : g "apempty" 0 = 0
    · by_cases hv : g "avn" (l "dirfd") = 0 <;>
      simp [hp, hv, hgets, hputs, hused, hfg, hfp, has] <;> constructor <;>
        simp [rlR, rlV, gotFile, pathEmpty, fileOf, hp, hv, hgets, hputs, hused, hfg, hfp]
    by_cases hc : l "dirfd" = atFdcwd
    · simp [hp, hc, hgets, hputs, hused, hfg, hfp, has] <;> constructor <;>
        simp [rlR, rlV, gotFile, pathEmpty, fileOf, hp, hc, hgets, hputs, hused, hfg, hfp, has]
    by_cases hf : g "afile" (l "dirfd") = 0
    · simp [hp, hc, hf, hgets, hputs, hused, hfg, hfp, has] <;> constructor <;>
        simp [rlR, rlV, gotFile, pathEmpty, fileOf, hp, hc, hf, hgets, hputs, hused, hfg, hfp, has]
    by_cases hv : g "afv" (g "afile" (l "dirfd")) = 0
    · simp [hp, hc, hf, hv, hgets, hputs, hused, hfg, hfp, has] <;> constructor <;>
        simp [rlR, rlV, gotFile, pathEmpty, fileOf, vnOf, hp, hc, hf, hv, hgets, hputs, hused,
          has]
    by_cases hu : g "ause" (g "afv" (g "afile" (l "dirfd"))) = eINVAL <;>
    simp [hp, hc, hf, hv, hu, hgets, hputs, hused, hfg, hfp, has] <;> constructor <;>
      simp [rlR, rlV, gotFile, pathEmpty, fileOf, vnOf, hp, hc, hf, hv, hu, has])

/-! ## stat and faccessat: an empty name can select the open file

The check runs before either get. Only a flagged empty path on a
descriptor bypasses resolve. The file use reads afuse at the file,
just as the vnode use reads ause at the vnode. -/

structure AtCall where
  inst : Inst
  check : String
  arg : String
  fileUse : String

def statAt : AtCall :=
  ⟨{ name := "sys_stat", pre := none, get := "v = vn_resolve(dirfd, atflags, &r)",
     use := "r = vn_stat(v)" },
   "ok = vn_stat_flags_ok(atflags)", "atflags", "r = file_stat(f)"⟩
def accessAt : AtCall :=
  ⟨{ name := "sys_faccessat", pre := none, get := "v = access_resolve(dirfd, atflags, &r)",
     use := "r = vn_access(v, mode, atflags)" },
   "ok = vn_access_mode_ok(mode)", "mode", "r = file_access(f, mode, atflags)"⟩

def atS (i : AtCall) : Stmt :=
  .seq (.call i.check (checkBody i.arg))
    (.ite (.eq (v "ok") (.lit 0)) (.assign "r" (.sym "ERR(EINVAL)" eINVAL))
      (.seq (.call "e = resolve_path_empty()" (.load "e" (Ref.scalar "apempty")))
        (.seq (.call "a = resolve_at_empty(atflags)" (.load "a" (Ref.at "aflag" (v "atflags"))))
          (.ite (.and (.ne (v "e") (.lit 0))
                  (.and (.ne (v "a") (.lit 0)) (.ne (v "dirfd") (.sym "AT_FDCWD" atFdcwd))))
            (.seq (.call "f = fd_file(dirfd)" fileGetBody)
              (.ite (.eq (v "f") NONE) (.assign "r" (.sym "ERR(EBADF)" eBADF))
                (.seq (.call i.fileUse (.seq (one "used") (.load "r" (Ref.at "afuse" (v "f")))))
                  (.call "file_put(f)" filePutBody))))
            (coreB i.inst askedBody)))))

abbrev direct (g : Store) (l : Loc) : Prop :=
  pathEmpty g ∧ g "aflag" (l "atflags") ≠ 0 ∧ l "dirfd" ≠ atFdcwd

def atResult (i : AtCall) (g : Store) (l : Loc) : Nat :=
  if g "achk" (l i.arg) = 0 then eINVAL
  else if direct g l then
    if fileOf g l = 0 then eBADF else g "afuse" (fileOf g l)
  else if g "avn" (l "dirfd") = 0 then g "aerr" (l "dirfd")
  else g "ause" (g "avn" (l "dirfd"))

structure AtPost (i : AtCall) (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  result : l "r" = atResult i g0 l0
  asked : l "asked" = if g0 "achk" (l0 i.arg) ≠ 0 ∧ ¬direct g0 l0 then 1 else 0
  fgets : l "fgets" = if g0 "achk" (l0 i.arg) ≠ 0 ∧ direct g0 l0 ∧ fileOf g0 l0 ≠ 0 then 1 else 0
  fputs : l "fputs" = l "fgets"
  putf : l "fgets" ≠ 0 → l "putf" = fileOf g0 l0
  gets : l "gets" = if l "asked" ≠ 0 ∧ g0 "avn" (l0 "dirfd") ≠ 0 then 1 else 0
  puts : l "puts" = l "gets"
  putv : l "gets" ≠ 0 → l "putv" = g0 "avn" (l0 "dirfd")
  used : l "used" = l "gets" + l "fgets"

theorem at_tr (i : AtCall) (g0 : Store) (l0 : Loc) (h0 : RStart l0) :
    Tr B id (atS i).size (fun g l => g = g0 ∧ l = l0) (atS i) (AtPost i g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨⟨hgets, hputs, hused⟩, hfg, hfp, has⟩ := h0
    simp only [atS, checkBody, coreB, askedBody, getBody, fileGetBody, filePutBody, useBody,
      putBody, one, wp, v, NONE, Ref.at, Ref.scalar, Ref.eval, Expr.eval, Cond.eval, inB, B,
      upd_apply, String.reduceEq, ite_true, ite_false, true_and]
    by_cases hk : g "achk" (l i.arg) = 0
    · simp [hk] <;> constructor <;> simp [atResult, hk, hgets, hputs, hused, hfg, hfp, has]
    by_cases hd : g "apempty" 0 ≠ 0 ∧ g "aflag" (l "atflags") ≠ 0 ∧ l "dirfd" ≠ atFdcwd
    · by_cases hf : g "afile" (l "dirfd") = 0 <;>
      simp [hk, hd, hf] <;> constructor <;>
        simp [atResult, direct, pathEmpty, fileOf, hk, hd, hf, hgets, hputs, hused, hfg, hfp, has]
    by_cases hv : g "avn" (l "dirfd") = 0 <;>
      simp [hk, hd, hv] <;> intro _ <;> constructor <;>
        simp [atResult, direct, pathEmpty, hk, hd, hv, hgets, hputs, hused, hfg, hfp, has])

theorem stat_tr (g0 : Store) (l0 : Loc) (h0 : RStart l0) :
    Tr B id (atS statAt).size (fun g l => g = g0 ∧ l = l0) (atS statAt) (AtPost statAt g0 l0) :=
  at_tr statAt g0 l0 h0
theorem access_tr (g0 : Store) (l0 : Loc) (h0 : RStart l0) :
    Tr B id (atS accessAt).size (fun g l => g = g0 ∧ l = l0) (atS accessAt) (AtPost accessAt g0 l0) :=
  at_tr accessAt g0 l0 h0

/-- info: 'Files.VnCall.at_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms at_tr

/-- The calls of the four, as the C has them. -/
theorem calls_eq :
    callTexts (atS statAt) = ["ok = vn_stat_flags_ok(atflags)", "e = resolve_path_empty()",
      "a = resolve_at_empty(atflags)", "f = fd_file(dirfd)", "r = file_stat(f)", "file_put(f)",
      "v = vn_resolve(dirfd, atflags, &r)", "r = vn_stat(v)",
      "vnode_put(v)"] ∧
    callTexts (atS accessAt) = ["ok = vn_access_mode_ok(mode)", "e = resolve_path_empty()",
      "a = resolve_at_empty(atflags)", "f = fd_file(dirfd)", "r = file_access(f, mode, atflags)", "file_put(f)",
      "v = access_resolve(dirfd, atflags, &r)", "r = vn_access(v, mode, atflags)", "vnode_put(v)"] ∧
    callTexts readlinkS = ["e = resolve_path_empty()", "f = fd_file(dirfd)",
      "v = file_vnode_get(f)", "r = vn_readlink(v)", "vnode_put(v)", "file_put(f)",
      "v = vn_resolve(dirfd, AT_SYMLINK_NOFOLLOW, &r)", "r = vn_readlink(v)",
      "vnode_put(v)"] ∧
    callTexts (shape statfsI) = ["v = vn_resolve(dirfd, 0, &r)", "r = vn_statfs(v)",
      "vnode_put(v)"] := by
  decide

/-- info: 'Files.VnCall.shape_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shape_tr

/-- info: 'Files.VnCall.readlink_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms readlink_tr

/-- info: 'Files.VnCall.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.VnCall
