-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdcall

/-!
# files/opencall.lean

sys_openat as a statement over answer words (PLAN.md, F1b's g9; grain
c7), emitted as files/opencall.c by opencall_gen.lean in place of
files/calls.c's hand-written body. It imitates files/fdcall.lean's
form (read its header): the primitives are calls whose text is printed
and whose bodies the proof runs, each reading its answer from a word
of its own the program never writes; ghost counts record what is got,
put and handed to a slot; one triple by `Tr.wp`.

    (void)mode;
    t = fd_table();
    if (t == NULL) {
        r = ERR(EPERM);
    } else {
        v = open_resolve(dirfd, flags, mode, &r);   -- get: the vnode,
                                                -- with a reference,
        if (v != NULL) {                        -- or NULL and the error in r
            ok = open_excl(flags, r);
            if (ok != 0) { vnode_put(v); r = ERR(EEXIST); }
            else { ok = open_not_dir(flags, v);
            if (ok != 0) { vnode_put(v); r = ERR(ENOTDIR); }
            else { ok = open_truncates(flags, v);
            if (ok != 0) { vnode_put(v); r = ERR(EROFS); }
            else { ok = open_truncates_dir(flags, v);
            if (ok != 0) { vnode_put(v); r = ERR(EISDIR); }
            else {
                f = NULL;
                r = file_open_vnode(v, <the open's flags>, &f);   -- the second get
                vnode_put(v);
                if (r < ERR_FIRST) {
                    r = fd_install(t, f, <cloexec>, 0); -- the file is the slot's
                    if (IS_ERR(r)) file_put(f);      -- or put
                }
            } } } }
        } else if (r == ERR(ENOENT)) {
            ok = open_creates(flags);
            if (ok != 0) r = ERR(EROFS);         -- the filesystem makes nothing
        }
    }
    return r;

The hand-written body returned early at each refusal; the statement
has one return (model/Seq.lean's fragment has no early return), and
tests the same conditions in the same order, makes the same calls with
the same arguments and returns the same value on every path. Since
grain c12 (2026-11-13) O_TRUNC is refused as Linux refuses it on a
read-only filesystem, whatever the access mode (Linux's
build_open_flags adds MAY_WRITE for it): EROFS for a regular file,
`open_truncates`, and EISDIR for a directory, `open_truncates_dir`,
the check the hand-written body did not have. `IS_ERR(r)`
is printed `ERR_FIRST - 1 < r` and `!IS_ERR(r)` `r < ERR_FIRST`, the
same tests (syscall/syscall.h). The resolve is files/vncall.lean's
primitive `vn_resolve`, whose NULL is the hand-written `IS_ERR(r)` on
`resolve`'s answer (vncall_prims.h), so the first test is `v != NULL`
with its arms swapped, and the table is files/fdtab.lean's `fd_table`.

Since grain w2b (2026-11-16; doc/tmpfs-survey.md) a filesystem may
make a file and empty one. The statement is the one above, test for
test; three of its calls' texts changed, and what their primitives
answer (opencall_prims.h):

* the get is `open_resolve(dirfd, flags, mode, &r)`: `vn_resolve` as
  before, and for O_CREAT where the path names nothing, the file its
  directory's filesystem makes (vnode_ops.create), with `r`
  OPEN_MADE. It is still the one call that takes a vnode count, and
  still trusted; the parent directory is found by `vfs_lookup_parent`
  (PLAN.md's g6 states what that walk answers; files/INVARIANTS.md,
  "The tmpfs", says what rests on it);
* `open_excl(flags, r)` reads `r`, so that O_EXCL refuses a name
  that was there and not the file this call made;
* `open_creates(flags)` is yes only where the create found the
  directory and its filesystem makes nothing (the initramfs), so the
  failed resolve's EROFS is that case alone, and a missing parent
  stays ENOENT as on Linux;
* `open_truncates(flags, v)` is yes only for a file whose filesystem
  has no `open` operation, the read-only one; for any other the open
  is handed O_TRUNC (the mask in its call's text), and
  file_for_vnode (vfs.c, trusted) asks the filesystem to empty the
  file once the open file is made. `open_truncates_dir` answers
  O_CREAT on a directory too, EISDIR as Linux's do_open.

`(void)mode` is still the statement's first instruction, though the
get now reads `mode`: the statement's shape is what files/
calls_fdg.lean and calls_vn.lean join by, and it is
kept.

Symbolic links (grain F4f, PLAN.md): the resolve's atflags are
`open_atflags(flags)`, AT_SYMLINK_NOFOLLOW for O_NOFOLLOW or an
exclusive create (O_CREAT and O_EXCL without O_PATH). With a
trailing slash a create walks only to the parent (opencall_prims.h).
An exclusive create refuses a final link with EEXIST. Otherwise a
link resolved itself meets ENOTDIR for O_DIRECTORY (a link is no
directory) before anything of the link's own, and then the open,
whose file_for_vnode (vfs.c, trusted) answers ELOOP for a link
without O_PATH (Linux's may_open) and with O_PATH opens the link
itself. That order is the program's text and the trusted open's
contract; the model's resolve answers anything whatever the flags,
and `calls_eq` pins the text.

## The model

* `fd_table()`: the word `atab`, NULL or the calling thread's table
  (calls.c's `files()`; fdtab.lean's model).
* `open_resolve(dirfd, flags, mode, &r)`: `avn` at `dirfd`, the
  vnode or NULL, and `aerr` at `dirfd`, the error (or, with a vnode,
  0 or OPEN_MADE: the model's word is any); a vnode comes with one
  reference for the caller, counted by the ghost `vgets` (calls.c's
  `open_resolve` over `resolve` and vnode_ops.create, trusted;
  vncall.lean's model of `vn_resolve`).
* the five yes-or-no reads of the flags and the vnode's mode:
  `acreat` and `aexcl` at the flags, `anotdir`, `atrunc` and `atdir`
  at the vnode; their C expressions are opencall_prims.h's.
* `vnode_put(v)`: `vputs` counts it and `vputv` names its vnode.
* `file_open_vnode(v, ..., &f)`: `aopen` at the vnode, the result; when
  it is not an error, `f` is `afile` at the vnode, with one reference
  for the caller, counted by `fgets` (files/vnode.c, emitted; the file
  takes a vnode reference of its own, so ours is still ours to put).
* `fd_install(t, f, ..., 0)`: `ainst` at the file, the result; when it
  is not an error the table has taken the reference over, counted by
  `fslot` with `slotf` naming the file (files/fd.h's contract).
* `file_put(f)`: `fputs` counts it and `fputf` names its file.

## What is proved

From every memory and from locals with the ghosts at zero, the call
runs in at most `openS.size` instructions to (`open_tr`, `Post`):

* the result, `resultOf`: EPERM with no table; on a failed resolve,
  EROFS when it failed with ENOENT and `open_creates` says yes, else
  its error; then EEXIST, ENOTDIR, EROFS, EISDIR for the four refusals
  in that order; the open's error; else what the install returned;
* the vnode: a run that got one puts it exactly once, and that vnode
  (`vgets` 1, `vputs` 1, `vputv` it; both 0 with none), the five
  refusals and the open's failure among the paths;
* the file: got only when the open succeeded, and then either the
  slot's (the install succeeded) or put, exactly one of the two, and
  that file (`fslot + fputs = fgets`, `slotf`, `fputf`);
* memory is as it was: the program stores nothing.

`calls_eq` spells out the calls the text makes, in text order.

What is not proved: the link to files/fdg.lean's and files/vnode.lean's
invariants (grain c10; fdcall.lean's header says what such a link
lacks), and the primitives' contracts (opencall_prims.h; calls.c,
trusted).
-/

set_option warningAsError true

namespace Files.OpenCall
open Model Model.Seq
open Files.FdCall (v NONE one B callTexts)

/-- `IS_ERR(r)`: `r >= ERR_FIRST`, written as the one comparison the
model has. -/
def isErr : Cond := .lt (.sym "ERR_FIRST - 1" (2 ^ 64 - 4096)) (v "r")
/-- `!IS_ERR(r)`: `r < ERR_FIRST`. -/
def notErr : Cond := .lt (v "r") (.sym "ERR_FIRST" (2 ^ 64 - 4095))

def errEPERM : Expr := .sym "ERR(EPERM)" (2 ^ 64 - 1)
def errENOENT : Expr := .sym "ERR(ENOENT)" (2 ^ 64 - 2)
def errEEXIST : Expr := .sym "ERR(EEXIST)" (2 ^ 64 - 17)
def errENOTDIR : Expr := .sym "ERR(ENOTDIR)" (2 ^ 64 - 20)
def errEROFS : Expr := .sym "ERR(EROFS)" (2 ^ 64 - 30)
def errEISDIR : Expr := .sym "ERR(EISDIR)" (2 ^ 64 - 21)

def filesCall : String := "t = fd_table()"
def resolveCall : String := "v = open_resolve(dirfd, flags, mode, &r)"
def creatCall : String := "ok = open_creates(flags)"
def exclCall : String := "ok = open_excl(flags, r)"
def notDirCall : String := "ok = open_not_dir(flags, v)"
def truncCall : String := "ok = open_truncates(flags, v)"
def truncDirCall : String := "ok = open_truncates_dir(flags, v)"
def vputCall : String := "vnode_put(v)"
def openCall : String :=
  "r = file_open_vnode(v, flags & (O_ACCMODE | O_APPEND | O_NONBLOCK | O_NOATIME | O_PATH | O_NOCTTY | O_TRUNC), &f)"
def installCall : String := "r = fd_install(t, f, (flags & O_CLOEXEC) != 0, 0)"
def fputCall : String := "file_put(f)"

/-! ## The primitives' bodies, as the proof runs them -/

def filesBody : Stmt := .load "t" (Ref.scalar "atab")
def resolveBody : Stmt :=
  .seq (.load "v" (Ref.at "avn" (v "dirfd")))
    (.seq (.load "r" (Ref.at "aerr" (v "dirfd"))) (.ite (.ne (v "v") NONE) (one "vgets") .skip))
def creatBody : Stmt := .load "ok" (Ref.at "acreat" (v "flags"))
def exclBody : Stmt := .load "ok" (Ref.at "aexcl" (v "flags"))
def notDirBody : Stmt := .load "ok" (Ref.at "anotdir" (v "v"))
def truncBody : Stmt := .load "ok" (Ref.at "atrunc" (v "v"))
def truncDirBody : Stmt := .load "ok" (Ref.at "atdir" (v "v"))
def vputBody : Stmt := .seq (one "vputs") (.ghost (.assign "vputv" (v "v")))
def openBody : Stmt :=
  .seq (.load "r" (Ref.at "aopen" (v "v")))
    (.ite isErr .skip (.seq (.load "f" (Ref.at "afile" (v "v"))) (one "fgets")))
def installBody : Stmt :=
  .seq (.load "r" (Ref.at "ainst" (v "f")))
    (.ite isErr .skip (.ghost (.seq (.assign "fslot" (.add (v "fslot") (.lit 1)))
      (.assign "slotf" (v "f")))))
def fputBody : Stmt := .seq (one "fputs") (.ghost (.assign "fputf" (v "f")))

/-! ## The call -/

/-- A refusal after the get: the vnode put, then the errno. -/
def refuse (e : Expr) : Stmt := .seq (.call vputCall vputBody) (.assign "r" e)

/-- The open and the install, once the vnode has passed the checks. -/
def openTail : Stmt :=
  .seq (.assign "f" NONE)
    (.seq (.call openCall openBody)
      (.seq (.call vputCall vputBody)
        (.ite notErr
          (.seq (.call installCall installBody)
            (.ite isErr (.call fputCall fputBody) .skip)) .skip)))

/-- The checks on a resolved vnode, in the hand-written order. -/
def checks : Stmt :=
  .seq (.call exclCall exclBody)
    (.ite (.ne (v "ok") (.lit 0)) (refuse errEEXIST)
      (.seq (.call notDirCall notDirBody)
        (.ite (.ne (v "ok") (.lit 0)) (refuse errENOTDIR)
          (.seq (.call truncCall truncBody)
            (.ite (.ne (v "ok") (.lit 0)) (refuse errEROFS)
              (.seq (.call truncDirCall truncDirBody)
                (.ite (.ne (v "ok") (.lit 0)) (refuse errEISDIR) openTail)))))))

/-- A failed resolve: EROFS for a create of what is not there. -/
def failed : Stmt :=
  .ite (.eq (v "r") errENOENT)
    (.seq (.call creatCall creatBody) (.ite (.ne (v "ok") (.lit 0)) (.assign "r" errEROFS) .skip))
    .skip

def openS : Stmt :=
  .seq (.prim "(void)mode")
    (.seq (.call filesCall filesBody)
      (.ite (.eq (v "t") NONE) (.assign "r" errEPERM)
        (.seq (.call resolveCall resolveBody)
          (.ite (.ne (v "v") NONE) checks failed))))

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "vgets" = 0 ∧ l "vputs" = 0 ∧ l "fgets" = 0 ∧ l "fputs" = 0 ∧ l "fslot" = 0

section
variable (g0 : Store) (l0 : Loc)

/-- `IS_ERR` of a value. -/
abbrev Err (x : Nat) : Prop := 2 ^ 64 - 4096 < x

/-- The resolve's vnode (0 for NULL), and its error. -/
def vn : Nat := g0 "avn" (l0 "dirfd")
def res : Nat := g0 "aerr" (l0 "dirfd")
/-- The open's answer, and its file. -/
def opn : Nat := g0 "aopen" (vn g0 l0)
def fl : Nat := g0 "afile" (vn g0 l0)

/-- A table, a vnode resolved, and none of the four refusals. -/
abbrev Passed : Prop :=
  g0 "atab" 0 ≠ 0 ∧ vn g0 l0 ≠ 0 ∧ g0 "aexcl" (l0 "flags") = 0 ∧
    g0 "anotdir" (vn g0 l0) = 0 ∧ g0 "atrunc" (vn g0 l0) = 0 ∧ g0 "atdir" (vn g0 l0) = 0

/-- The vnode was got: a table and a resolve that did not fail. -/
abbrev GotV : Prop := g0 "atab" 0 ≠ 0 ∧ vn g0 l0 ≠ 0

/-- The file was got: the checks passed and the open did not fail. -/
abbrev GotF : Prop := Passed g0 l0 ∧ ¬ Err (opn g0 l0)

/-- What sys_openat returns. -/
def resultOf : Nat :=
  if g0 "atab" 0 = 0 then 2 ^ 64 - 1
  else if vn g0 l0 = 0 then
    (if res g0 l0 = 2 ^ 64 - 2 ∧ g0 "acreat" (l0 "flags") ≠ 0 then 2 ^ 64 - 30 else res g0 l0)
  else if g0 "aexcl" (l0 "flags") ≠ 0 then 2 ^ 64 - 17
  else if g0 "anotdir" (vn g0 l0) ≠ 0 then 2 ^ 64 - 20
  else if g0 "atrunc" (vn g0 l0) ≠ 0 then 2 ^ 64 - 30
  else if g0 "atdir" (vn g0 l0) ≠ 0 then 2 ^ 64 - 21
  else if Err (opn g0 l0) then opn g0 l0
  else g0 "ainst" (fl g0 l0)
end

/-- What a run from memory `g0` and locals `l0` ends in. -/
structure Post (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  result : l "r" = resultOf g0 l0
  /-- One vnode reference got exactly when the resolve was asked and
  answered one. -/
  vgets : l "vgets" = if GotV g0 l0 then 1 else 0
  /-- Put exactly as often as got, on every path. -/
  vputs : l "vputs" = l "vgets"
  /-- The put is of the vnode got. -/
  vputv : GotV g0 l0 → l "vputv" = vn g0 l0
  /-- One file reference got exactly when the open succeeded. -/
  fgets : l "fgets" = if GotF g0 l0 then 1 else 0
  /-- The file is the slot's or is put: exactly one of the two. -/
  fhand : l "fslot" + l "fputs" = l "fgets"
  /-- The slot's when the install succeeded. -/
  fslot : l "fslot" = if GotF g0 l0 ∧ ¬ Err (g0 "ainst" (fl g0 l0)) then 1 else 0
  /-- The slot and the put are of the file got. -/
  slotf : l "fslot" ≠ 0 → l "slotf" = fl g0 l0
  fputf : l "fputs" ≠ 0 → l "fputf" = fl g0 l0

variable {id : Nat}

/-- A test that failed, as `simp` reads it back from its normal form. -/
theorem lt_false {x N : Nat} (h : x ≤ N) : (N < x) = False := by
  simp only [eq_iff_iff, iff_false, Nat.not_lt]; exact h

/-- A leaf of the run: the post-state's fields, from the branch's facts. -/
local macro "fin" : tactic =>
  `(tactic| (constructor <;> simp_all [resultOf, res, vn, opn, fl, Err, lt_false]))

/-- sys_openat: its result, the vnode put once, the file the slot's
or put. -/
theorem open_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id openS.size (fun g l => g = g0 ∧ l = l0) openS (Post g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨h1, h2, h3, h4, h5⟩ := h0
    simp only [openS, failed, checks, openTail, refuse, filesBody, resolveBody, creatBody,
      exclBody, notDirBody, truncBody, truncDirBody, vputBody, openBody, installBody, fputBody, one, isErr,
      notErr, wp, v, NONE, errEPERM, errENOENT, errEEXIST, errENOTDIR, errEROFS, errEISDIR, Ref.at, Ref.eval,
      Ref.scalar, Expr.eval, Cond.eval, inB, B, upd_apply,
      String.reduceEq, ite_true, ite_false, true_and, decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases ht : g "atab" 0 = 0
    · simp [ht]; fin
    by_cases hr : g "avn" (l "dirfd") = 0
    · by_cases hn : g "aerr" (l "dirfd") = 2 ^ 64 - 2 <;>
      by_cases hc : g "acreat" (l "flags") = 0 <;>
      simp [ht, hr, hn, hc] <;> fin
    by_cases he : g "aexcl" (l "flags") = 0
    case neg => simp [ht, hr, he]; fin
    by_cases hd : g "anotdir" (g "avn" (l "dirfd")) = 0
    case neg => simp [ht, hr, he, hd]; fin
    by_cases hu : g "atrunc" (g "avn" (l "dirfd")) = 0
    case neg => simp [ht, hr, he, hd, hu]; fin
    by_cases hz : g "atdir" (g "avn" (l "dirfd")) = 0
    case neg => simp [ht, hr, he, hd, hu, hz]; fin
    by_cases ho : 2 ^ 64 - 4096 < g "aopen" (g "avn" (l "dirfd"))
    · have ho2 : ¬ g "aopen" (g "avn" (l "dirfd")) < 2 ^ 64 - 4095 := by omega
      simp [ht, hr, he, hd, hu, hz, ho, ho2]; fin
    have ho2 : g "aopen" (g "avn" (l "dirfd")) < 2 ^ 64 - 4095 := by omega
    by_cases hi : 2 ^ 64 - 4096 < g "ainst" (g "afile" (g "avn" (l "dirfd"))) <;>
    simp [ht, hr, he, hd, hu, hz, ho, ho2, hi] <;> fin)

/-- The calls the text makes, in text order. -/
theorem calls_eq :
    callTexts openS = ["t = fd_table()", "v = open_resolve(dirfd, flags, mode, &r)",
      "ok = open_excl(flags, r)", "vnode_put(v)",
      "ok = open_not_dir(flags, v)", "vnode_put(v)", "ok = open_truncates(flags, v)",
      "vnode_put(v)", "ok = open_truncates_dir(flags, v)", "vnode_put(v)",
      "r = file_open_vnode(v, flags & (O_ACCMODE | O_APPEND | O_NONBLOCK | O_NOATIME | O_PATH | O_NOCTTY | O_TRUNC), &f)",
      "vnode_put(v)", "r = fd_install(t, f, (flags & O_CLOEXEC) != 0, 0)", "file_put(f)",
      "ok = open_creates(flags)"] := by
  decide

/-- info: 'Files.OpenCall.open_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms open_tr

/-- info: 'Files.OpenCall.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.OpenCall
