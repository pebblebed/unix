-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq
import files.pack

/-!
# files/cwdcall.lean

The two calls on the working directory (PLAN.md, F1b's g9 as the owner
decided it on 2026-11-13; grain c6), emitted as files/cwdcall.c by
cwdcall_gen.lean in place of files/calls.c's hand-written sys_getcwd
and sys_chdir. They imitate files/fdcall.lean's form: each call is a
`Stmt` over answer words, ghost counts for what is got, put and
handed over, one triple by `Tr.wp`, and the calls the text makes
spelled out (`calls_eq`).

sys_getcwd, get, use, put:

    *len = 0;
    fs = cwd_fs();                          -- the caller's context, borrowed
    if (fs == NULL) {
        r = ERR(EPERM);
    } else {
        n = clamp_len(n, SCRATCH_LEN);      -- files/pack.lean's, emitted
        cwd = fscontext_cwd(fs);            -- get: the cwd, with a reference
        r = vfs_path_of(cwd, cwd_scratch(), n);  -- use
        vnode_put(cwd);                     -- put: the one drop
        if (r < ERR_FIRST) {
            *len = r;
            r = 0;
        }
    }
    return r;

sys_chdir, get, then hand over or put:

    fs = cwd_fs();
    if (fs == NULL) {
        r = ERR(EPERM);
    } else {
        r = vfs_lookup(NULL, cwd_path(), true, &v);  -- get: a vnode,
                                                     -- on success
        if (r < ERR_FIRST) {
            ok = cwd_is_dir(v);
            if (ok == 0) {
                vnode_put(v);                   -- put
                r = ERR(ENOTDIR);
            } else {
                fscontext_set_cwd(fs, v);       -- hand over: the context
                r = 0;                          --   takes the reference
            }
        }
    }
    return r;

They are the hand-written bodies with each early return made a branch
(model/Seq.lean's `wp` has no `ret`): errno for errno, and through
`*len` the same words, 0 first and the path's length on success.

## The model

As in files/fdcall.lean, each primitive is a `call` whose text is
printed and whose body the proof runs; a body reads its answer from a
word of its own the program never writes, and the theorems are stated
for every memory, so they hold whatever each primitive answers:

* `cwd_fs()`: the word `afs`, NULL or the calling group's context
  (calls.c: NULL for a thread with no group or a group with no
  context). Borrowed: the group holds it across the call.
* `clamp_len(n, SCRATCH_LEN)`: the body is files/pack.lean's
  `clampLenS` itself, the statement clamp_len is emitted from, with
  its two parameters set; so `n` is cut to SCRATCH_LEN.
* `fscontext_cwd(fs)`: the word `acwd` at the context, a vnode with
  one reference for the caller (files/fscontext.lean's program); the
  ghost `gets` counts it.
* `vfs_path_of(cwd, cwd_scratch(), n)`: the word `apath` at the vnode,
  the length with the NUL or an error; the ghosts `used`, `usedv`,
  `usedn` and `putsU` record that it ran, on which vnode, with which
  bound, and the puts made before it.
* `vfs_lookup(NULL, cwd_path(), true, &v)`: the word `alook`, the
  result, and on a result below ERR_FIRST the word `avn`, a vnode
  with one reference (`gets`); an error leaves none.
* `cwd_is_dir(v)`: the word `adir` at the vnode, zero or not.
* `vnode_put(x)`: the ghosts `puts` and `putv` count the put and name
  its vnode.
* `fscontext_set_cwd(fs, v)`: the ghosts `hands`, `handv` and
  `handfs` count the hand-over and name the vnode and the context.
* `*len`: the word `len`, the caller's (the dispatcher's local), the
  one word the programs store to.

## What is proved

From every memory and from locals with the ghosts at zero:

sys_getcwd (`getcwd_tr`, the structure `GPost`) runs in at most
`getcwdS.size` instructions to: the result EPERM with no context, else
0 when the path's answer is below ERR_FIRST and that answer otherwise;
`*len` that answer on success and 0 on every other path, no other word
written; one reference got with a context, none without, and put
exactly as often as got, the put of the vnode got; the use run exactly
when a context was, on the vnode got, with the reference still held
(`putsU` is 0) and the bound cut to SCRATCH_LEN.

sys_chdir (`chdir_tr`, the structure `CPost`) runs in at most
`chdirS.size` instructions to: the result EPERM with no context, the
lookup's error, ENOTDIR for a vnode that is not a directory, else 0;
memory as it was; a vnode got exactly when there is a context and the
lookup succeeded, and then exactly one of the two: put (not a
directory) or handed to the context (a directory), `puts + hands =
gets`, each naming the vnode got and the hand-over the context.

`calls_eq`: the calls each text makes, in order, and no other; of
them only the get, the put and the hand-over touch a count, by the
contracts (cwdcall_prims.h; vfs.h, fd.h).

## Not proved

The link to files/fscontext.lean's and files/vnode.lean's invariants
(that these steps are their operations' steps, so that vnode_count
covers a CPU inside the call) is not claimed; it is the kind of link
files/fdcall.lean's header says the tree lacks (grain c10). What is
proved is the balance on the program's own runs.

What is assumed beyond the model: the primitives' contracts
(cwdcall_prims.h, calls.c, trusted; vfs.c's vfs_lookup and
vfs_path_of, trusted; fscontext.c's fscontext_cwd and
fscontext_set_cwd and vnode.c's vnode_put, emitted and proved by
their own modules). `*len` is a plain store to the caller's word,
which no other CPU reads. The arguments are uint64_t in C and
naturals here; no arithmetic is done on them.
-/

set_option warningAsError true

namespace Files.CwdCall
open Model Model.Seq

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0
def one (x : String) : Stmt := .ghost (.assign x (.add (v x) (.lit 1)))

def B : Bounds := fun _ _ => none

def errEPERM : Expr := .sym "ERR(EPERM)" (2 ^ 64 - 1)
def errENOTDIR : Expr := .sym "ERR(ENOTDIR)" (2 ^ 64 - 20)
def errFirst : Expr := .sym "ERR_FIRST" (2 ^ 64 - 4095)
def scratchLen : Expr := .sym "SCRATCH_LEN" 512

def fsCall : String := "fs = cwd_fs()"
def clampCall : String := "n = clamp_len(n, SCRATCH_LEN)"
def cwdCall : String := "cwd = fscontext_cwd(fs)"
def pathCall : String := "r = vfs_path_of(cwd, cwd_scratch(), n)"
def putCwdCall : String := "vnode_put(cwd)"
/-- chdir's lookup follows a symbolic link that is the path's last
component (`true`, the walk's follow flag; grain F4f), as Linux's
chdir looks its path up with LOOKUP_FOLLOW: the directory is the
link's target. The model's lookup answers anything whatever the
flag; the literal is the text, pinned by `calls_eq`. -/
def lookCall : String := "r = vfs_lookup(NULL, cwd_path(), true, &v)"
def dirCall : String := "ok = cwd_is_dir(v)"
def putVCall : String := "vnode_put(v)"
def setCall : String := "fscontext_set_cwd(fs, v)"

/-! ## The primitives' bodies, as the proof runs them -/

def fsBody : Stmt := .load "fs" (Ref.scalar "afs")
/-- clamp_len's own statement (files/pack.lean), its parameters set. -/
def clampBody : Stmt :=
  .seq (.assign "lim" scratchLen) (.seq Files.Pack.clampLenS (.assign "n" (v "k")))
def cwdBody : Stmt := .seq (.load "cwd" (Ref.at "acwd" (v "fs"))) (one "gets")
def pathBody : Stmt :=
  .seq (.ghost (.seq (.assign "usedv" (v "cwd"))
      (.seq (.assign "usedn" (v "n")) (.assign "putsU" (v "puts")))))
    (.seq (one "used") (.load "r" (Ref.at "apath" (v "cwd"))))
def putBody (x : String) : Stmt := .seq (one "puts") (.ghost (.assign "putv" (v x)))
def lookBody : Stmt :=
  .seq (.load "r" (Ref.scalar "alook"))
    (.ite (.lt (v "r") errFirst) (.seq (.load "v" (Ref.scalar "avn")) (one "gets")) .skip)
def dirBody : Stmt := .load "ok" (Ref.at "adir" (v "v"))
def setBody : Stmt :=
  .seq (one "hands") (.ghost (.seq (.assign "handv" (v "v")) (.assign "handfs" (v "fs"))))

/-! ## The two calls -/

/-- sys_getcwd: get, use, put, and the length through `*len`. -/
def getcwdS : Stmt :=
  .seq (.store (Ref.scalar "len") (.lit 0))
    (.seq (.call fsCall fsBody)
      (.ite (.eq (v "fs") NONE) (.assign "r" errEPERM)
        (.seq (.call clampCall clampBody)
          (.seq (.call cwdCall cwdBody)
            (.seq (.call pathCall pathBody)
              (.seq (.call putCwdCall (putBody "cwd"))
                (.ite (.lt (v "r") errFirst)
                  (.seq (.store (Ref.scalar "len") (v "r")) (.assign "r" (.lit 0)))
                  .skip)))))))

/-- sys_chdir: get, then the vnode handed to the context or put. -/
def changeDir (lookup install : String) : Stmt :=
  .seq (.call fsCall fsBody)
    (.ite (.eq (v "fs") NONE) (.assign "r" errEPERM)
      (.seq (.call lookup lookBody)
        (.ite (.lt (v "r") errFirst)
          (.seq (.call dirCall dirBody)
            (.ite (.eq (v "ok") (.lit 0))
              (.seq (.call putVCall (putBody "v")) (.assign "r" errENOTDIR))
              (.seq (.call install setBody) (.assign "r" (.lit 0)))))
          .skip)))

def chdirS := changeDir lookCall setCall
def fchdirS := changeDir "r = cwd_fd(fd, &v)" setCall
def chrootS := changeDir lookCall "fscontext_set_root(fs, v)"

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "gets" = 0 ∧ l "puts" = 0 ∧ l "hands" = 0 ∧ l "used" = 0

/-- What a run of sys_getcwd from memory `g0` and locals `l0` ends in.
The context is `g0 "afs" 0`, its cwd `g0 "acwd" fs`, the path's answer
`g0 "apath" cwd`. -/
structure GPost (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  /-- No word but `*len` is written. -/
  frame : ∀ x i, ¬(x = "len" ∧ i = 0) → g x i = g0 x i
  /-- `*len`: the path's length on success, else 0. -/
  len : g "len" 0 = if g0 "afs" 0 ≠ 0 ∧ g0 "apath" (g0 "acwd" (g0 "afs" 0)) < 2 ^ 64 - 4095
                    then g0 "apath" (g0 "acwd" (g0 "afs" 0)) else 0
  /-- The result: EPERM with no context, 0 on success, else the
  path's error. -/
  result : l "r" = if g0 "afs" 0 = 0 then 2 ^ 64 - 1
                   else if g0 "apath" (g0 "acwd" (g0 "afs" 0)) < 2 ^ 64 - 4095 then 0
                   else g0 "apath" (g0 "acwd" (g0 "afs" 0))
  /-- One reference got with a context, none without. -/
  gets : l "gets" = if g0 "afs" 0 = 0 then 0 else 1
  /-- Put exactly as often as got. -/
  puts : l "puts" = l "gets"
  /-- The put is of the vnode got. -/
  putv : g0 "afs" 0 ≠ 0 → l "putv" = g0 "acwd" (g0 "afs" 0)
  /-- The use ran exactly when a vnode was got. -/
  used : l "used" = l "gets"
  /-- The use was of the vnode got, before its put, with the bound
  cut to SCRATCH_LEN. -/
  usedv : l "used" ≠ 0 → l "usedv" = g0 "acwd" (g0 "afs" 0) ∧ l "putsU" = 0 ∧
    l "usedn" = (if 512 < l0 "n" then 512 else l0 "n")

/-- What a run of sys_chdir ends in. The context is `g0 "afs" 0`, the
lookup's result `g0 "alook" 0` and vnode `g0 "avn" 0`. -/
structure CPost (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- The result: EPERM with no context, the lookup's error, ENOTDIR
  for a vnode not a directory, else 0. -/
  result : l "r" = if g0 "afs" 0 = 0 then 2 ^ 64 - 1
                   else if ¬ g0 "alook" 0 < 2 ^ 64 - 4095 then g0 "alook" 0
                   else if g0 "adir" (g0 "avn" 0) = 0 then 2 ^ 64 - 20
                   else 0
  /-- A vnode got exactly when there is a context and the lookup
  succeeded. -/
  gets : l "gets" = if g0 "afs" 0 ≠ 0 ∧ g0 "alook" 0 < 2 ^ 64 - 4095 then 1 else 0
  /-- Exactly one of the two: put or handed over. -/
  once : l "puts" + l "hands" = l "gets"
  /-- Put when it is not a directory. -/
  puts : l "puts" = if g0 "afs" 0 ≠ 0 ∧ g0 "alook" 0 < 2 ^ 64 - 4095 ∧ g0 "adir" (g0 "avn" 0) = 0
                    then 1 else 0
  /-- The put is of the vnode got. -/
  putv : l "puts" ≠ 0 → l "putv" = g0 "avn" 0
  /-- The hand-over is of the vnode got, to the caller's context. -/
  hand : l "hands" ≠ 0 → l "handv" = g0 "avn" 0 ∧ l "handfs" = g0 "afs" 0

variable {id : Nat}

/-- sys_getcwd. -/
theorem getcwd_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id getcwdS.size (fun g l => g = g0 ∧ l = l0) getcwdS (GPost g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, _, hused⟩ := h0
    simp only [getcwdS, fsBody, clampBody, Files.Pack.clampLenS, Files.Pack.v, cwdBody, pathBody,
      putBody, one, wp, v, NONE, errEPERM, errFirst, scratchLen, Ref.scalar, Ref.at, Ref.eval,
      Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq, ite_true, ite_false, true_and]
    by_cases hf : g "afs" 0 = 0 <;>
    by_cases hn : 512 < l "n" <;>
    by_cases hr : g "apath" (g "acwd" (g "afs" 0)) < 2 ^ 64 - 4095 <;>
    simp [hf, hn, hr, hgets, hputs, hused] <;>
    constructor <;>
    first
    | (intro x i
       by_cases hx : x = "len" <;> by_cases hi : i = 0 <;> simp [hx, hi])
    | (simp [hf, hn, hr, hgets, hputs, hused] <;> omega))

/-- sys_chdir. -/
theorem change_tr (lookup install : String) (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (changeDir lookup install).size (fun g l => g = g0 ∧ l = l0) (changeDir lookup install) (CPost g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, hhands, _⟩ := h0
    simp only [changeDir, fsBody, lookBody, dirBody, putBody, setBody, one, wp, v, NONE, errEPERM,
      errENOTDIR, errFirst, Ref.scalar, Ref.at, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply,
      String.reduceEq, ite_true, ite_false, true_and]
    by_cases hf : g "afs" 0 = 0 <;>
    by_cases hr : g "alook" 0 < 2 ^ 64 - 4095 <;>
    by_cases hd : g "adir" (g "avn" 0) = 0 <;>
    simp [hf, hr, hd, hgets, hputs, hhands] <;>
    constructor <;> simp [hf, hr, hd, hgets, hputs, hhands])

theorem chdir_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id chdirS.size (fun g l => g = g0 ∧ l = l0) chdirS (CPost g0 l0) :=
  change_tr lookCall setCall g0 l0 h0

theorem fchdir_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id fchdirS.size (fun g l => g = g0 ∧ l = l0) fchdirS (CPost g0 l0) :=
  change_tr "r = cwd_fd(fd, &v)" setCall g0 l0 h0

theorem chroot_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id chrootS.size (fun g l => g = g0 ∧ l = l0) chrootS (CPost g0 l0) :=
  change_tr lookCall "fscontext_set_root(fs, v)" g0 l0 h0

/-- The calls a statement's text makes, in order (a call's body is
the model of its callee and is not the caller's text); files/fdcall.lean's
`callTexts`, repeated so the two modules stand apart. -/
def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The calls of the two, as the C has them, and no other. -/
theorem calls_eq :
    callTexts getcwdS = ["fs = cwd_fs()", "n = clamp_len(n, SCRATCH_LEN)",
      "cwd = fscontext_cwd(fs)", "r = vfs_path_of(cwd, cwd_scratch(), n)", "vnode_put(cwd)"] ∧
    callTexts fchdirS = ["fs = cwd_fs()", "r = cwd_fd(fd, &v)",
      "ok = cwd_is_dir(v)", "vnode_put(v)", "fscontext_set_cwd(fs, v)"] ∧
    callTexts chrootS = ["fs = cwd_fs()", "r = vfs_lookup(NULL, cwd_path(), true, &v)",
      "ok = cwd_is_dir(v)", "vnode_put(v)", "fscontext_set_root(fs, v)"] ∧
    callTexts chdirS = ["fs = cwd_fs()", "r = vfs_lookup(NULL, cwd_path(), true, &v)",
      "ok = cwd_is_dir(v)", "vnode_put(v)", "fscontext_set_cwd(fs, v)"] := by
  decide

/-- info: 'Files.CwdCall.getcwd_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms getcwd_tr

/-- info: 'Files.CwdCall.chdir_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chdir_tr

/-- info: 'Files.CwdCall.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.CwdCall
