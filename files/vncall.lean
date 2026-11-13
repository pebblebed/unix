-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# files/vncall.lean

The vnode calls' one shape, get, use, put (PLAN.md, F1b's g9 as the
owner decided it on 2026-11-13; grain c5, by imitation of
files/fdcall.lean, grain c1), and its three instances, emitted as
files/vncall.c by vncall_gen.lean in place of files/calls.c's
hand-written sys_stat, sys_faccessat and sys_readlinkat:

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
    sys_stat         (none)                                 atflags      vn_stat(v)
    sys_faccessat    vn_access_mode_ok(mode)  ERR(EINVAL)   atflags      vn_access(v, mode)
    sys_readlinkat   (none)                                 0            vn_readlink(v)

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
`Inst`, one line (`stat_tr` below), and its calls spelled out in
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

As c1's, the reference theorem is the balance on the program's own
runs; the link to files/vnode.lean's invariant (that a CPU inside the
call is covered by vnode_count's equation) is the larger model's
(grain c10's kind) and is not claimed. That the check, the get's
other effects and the uses write no word that invariant reads is by
contract (vncall_prims.h); no proof reads it.

What is assumed beyond the model: the primitives' contracts
(vncall_prims.h; calls.c, trusted: `resolve`, `stat_of`, the mode
tests); vnode_put is files/vnode.lean's put (emitted). The arguments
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

/-- get, use, put. -/
def core (i : Inst) : Stmt :=
  .seq (.call i.get getBody)
    (.ite (.ne (v "v") NONE) (.seq (.call i.use useBody) (.call putCall putBody)) .skip)

/-- The check, if any, then get, use, put. -/
def shape (i : Inst) : Stmt :=
  match i.pre with
  | none => core i
  | some p =>
    .seq (.call p.check (checkBody p.arg))
      (.ite (.eq (v "ok") (.lit 0)) (.assign "r" (.sym p.errName p.errVal)) (core i))

/-! ## The three instances -/

def statI : Inst :=
  { name := "sys_stat", pre := none, get := "v = vn_resolve(dirfd, atflags, &r)",
    use := "r = vn_stat(v)" }
def accessI : Inst :=
  { name := "sys_faccessat",
    pre := some { check := "ok = vn_access_mode_ok(mode)", arg := "mode",
                  errName := "ERR(EINVAL)", errVal := 2 ^ 64 - 22 },
    get := "v = vn_resolve(dirfd, atflags, &r)", use := "r = vn_access(v, mode)" }
def readlinkI : Inst :=
  { name := "sys_readlinkat", pre := none, get := "v = vn_resolve(dirfd, 0, &r)",
    use := "r = vn_readlink(v)" }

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
      simp only [shape, core, getBody, useBody, putBody, one, wp, v, NONE, Ref.at, Ref.eval,
        Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq, ite_true, ite_false, true_and]
      by_cases hv : g "avn" (l "dirfd") = 0 <;>
      simp [hv, hgets, hputs, hused] <;>
      constructor <;> simp [passes, errOf, hv, hgets, hputs, hused]
    | some p =>
      simp only [shape, core, checkBody, getBody, useBody, putBody, one, wp, v, NONE, Ref.at,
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
  cases pre <;> simp [shape, core, callTexts]

/-! ## The instances' theorems -/

theorem stat_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape statI).size (fun g l => g = g0 ∧ l = l0) (shape statI) (Post statI g0 l0) :=
  shape_tr statI g0 l0 h0
theorem access_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape accessI).size (fun g l => g = g0 ∧ l = l0) (shape accessI)
      (Post accessI g0 l0) :=
  shape_tr accessI g0 l0 h0
theorem readlink_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape readlinkI).size (fun g l => g = g0 ∧ l = l0) (shape readlinkI)
      (Post readlinkI g0 l0) :=
  shape_tr readlinkI g0 l0 h0

/-- The calls of the three, as the C has them. -/
theorem calls_eq :
    callTexts (shape statI) = ["v = vn_resolve(dirfd, atflags, &r)", "r = vn_stat(v)",
      "vnode_put(v)"] ∧
    callTexts (shape accessI) = ["ok = vn_access_mode_ok(mode)",
      "v = vn_resolve(dirfd, atflags, &r)", "r = vn_access(v, mode)", "vnode_put(v)"] ∧
    callTexts (shape readlinkI) = ["v = vn_resolve(dirfd, 0, &r)", "r = vn_readlink(v)",
      "vnode_put(v)"] := by
  decide

/-- info: 'Files.VnCall.shape_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shape_tr

/-- info: 'Files.VnCall.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.VnCall
