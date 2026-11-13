-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq
import files.fdtab

/-!
# files/fcntl.lean

sys_fcntl (PLAN.md, F1b's g9, grain c4), emitted as files/fcntl.c by
fcntl_gen.lean in place of files/calls.c's hand-written one, in the
form files/fdcall.lean set and files/fdtab.lean followed: the
statement over answer words, ghost counts for what is got, put and
handed to a slot, one triple by `Tr.wp`, the calls the text makes
spelled out. A dispatch on the request into six arms, and EINVAL for
any other:

    t = fd_table();                               -- the caller's table
    if (t == NULL) r = ERR(EBADF);                --   (none is EBADF)
    else if (cmd == F_DUPFD || cmd == F_DUPFD_CLOEXEC) {
        f = fd_lookup(t, fd);                     -- get
        if (f == NULL) r = ERR(EBADF);
        else { r = fd_install(t, f, cmd == F_DUPFD_CLOEXEC, arg);
               if (ERR_FIRST - 1 < r) file_put(f); }   -- slot's, or put
    } else if (cmd == F_GETFD) r = fd_get_cloexec(t, fd);       -- the table's
    else if (cmd == F_SETFD) r = fd_set_cloexec(t, fd, (arg & FD_CLOEXEC) != 0);
    else if (cmd == F_GETFL) {
        f = fd_lookup(t, fd);                     -- get, use, put
        if (f == NULL) r = ERR(EBADF);
        else { r = file_status_flags(f); file_put(f); }
    } else if (cmd == F_SETFL) {
        f = fd_lookup(t, fd);                     -- get, use, put
        if (f == NULL) r = ERR(EBADF);
        else { file_set_status_flags(f, arg); file_put(f); r = 0; }
    } else r = ERR(EINVAL);

F_DUPFD and F_DUPFD_CLOEXEC are files/fdtab.lean's dup with the
minimum descriptor `arg` and the flag; the hand-written `switch` is the
`if` chain, case for case, and IS_ERR(r) is `ERR_FIRST - 1 < r` as in
fdtab.lean. F_GETFD's answer is FD_CLOEXEC (1) or 0, fd.c's.

## The model

As files/fdtab.lean's, whose primitives' bodies this module reuses:
each primitive is a `call` whose text is printed and whose body the
proof runs, reading its answer from a word of its own the program
never writes; the theorems hold for every memory, so whatever each
primitive answers.

* `fd_table()`, `fd_lookup(t, x)`, `fd_install(...)`, `file_put(f)`:
  fdtab.lean's (`atab`; `afile` and the ghost `gets`; `ainst` and the
  ghosts `handed`, `handf`; the ghosts `puts`, `putf`).
* `fd_get_cloexec(t, fd)`, `fd_set_cloexec(t, fd, on)`: `agetfd`,
  `asetfd` at `fd`; the ghost `tcall` counts the call. Each is the
  table's own operation under its lock (files/fd.lean, `getCl`,
  `setCl`, proved) and holds no reference after it.
* `file_status_flags(f)`: `aflags` at the file, the result (calls.c:
  `f->flags & (O_ACCMODE | O_APPEND | O_NONBLOCK | O_PATH)`).
* `file_set_status_flags(f, arg)`: the masked store of O_APPEND and
  O_NONBLOCK (calls.c, an atomic release store, as the hand-written C
  made it); the ghosts `sets` and `setf` count it and name its file.
  The word it writes is the file's and no proof here reads it.

## What is proved

From every memory and from locals with the ghosts at zero, the call
runs, in at most `fcntlS.size` instructions, to (`fcntl_tr`, the
structure `Post`):

* the result on each arm, errno for errno the hand-written C's: EBADF
  with no table; F_DUPFD and F_DUPFD_CLOEXEC EBADF with no file, else
  fd_install's answer; F_GETFD and F_SETFD the table's answer;
  F_GETFL EBADF with no file, else the file's status flags; F_SETFL
  EBADF with no file, else 0; any other request EINVAL;
* the reference: a file is got only by the four arms that look one
  up, and only with a table and a file; the file got is handed to a
  slot (fd_install answered a descriptor, the two dup arms) or put
  (every other way out), exactly one of the two on every run
  (`handed + puts = gets`), and the one is that file; F_GETFL and
  F_SETFL hand nothing to a slot; F_GETFD and F_SETFD get nothing and
  call the table exactly once;
* F_SETFL stores the flags exactly once, to the file got, and only
  there;
* the calls the text makes, in order, and no other (`calls_eq`);
* memory is as it was: the program stores nothing but through its
  primitives.

As files/fdcall.lean, the reference theorem is the balance on the
program's own runs; the link to files/fd.lean's invariant is grain
c10's (fdcall.lean's header, "What the link to files/fd.lean lacks",
applies here unchanged).

## Against Linux

Emitted as the hand-written C was (PLAN.md, c4's paragraph, says
these): Linux 6.12 looks the descriptor up before the request
(fdget_raw), so an unknown request on a bad descriptor is EBADF there
and EINVAL here; on an O_PATH file Linux refuses every request but
the dups, F_GETFD, F_SETFD and F_GETFL with EBADF (check_fcntl_cmd),
where here F_SETFL succeeds and an unknown request is EINVAL; and
F_DUPFD with a minimum at or above RLIMIT_NOFILE (FD_MAX) is EINVAL
there and fd_install's EMFILE here.

What is assumed beyond the model: the primitives' contracts
(fcntl_prims.h and fdtab_prims.h, calls.c, trusted; fd.h for the
table's calls, emitted from files/fd.lean). The arguments are uint64_t
in C and naturals here; no arithmetic is done on them.
-/

set_option warningAsError true

namespace Files.Fcntl
open Model Model.Seq
open Files.FdCall (v NONE one B errEBADF putCall putBody callTexts)
open Files.FdTab (errEINVAL isErr tabCall tabBody withTab lookupCall lookupBody installBody)

def fDupfd : Expr := .sym "F_DUPFD" 0
def fGetfd : Expr := .sym "F_GETFD" 1
def fSetfd : Expr := .sym "F_SETFD" 2
def fGetfl : Expr := .sym "F_GETFL" 3
def fSetfl : Expr := .sym "F_SETFL" 4
def fDupfdCloexec : Expr := .sym "F_DUPFD_CLOEXEC" 1030

def installCall : String := "r = fd_install(t, f, cmd == F_DUPFD_CLOEXEC, arg)"
def getfdCall : String := "r = fd_get_cloexec(t, fd)"
def setfdCall : String := "r = fd_set_cloexec(t, fd, (arg & FD_CLOEXEC) != 0)"
def getflCall : String := "r = file_status_flags(f)"
def setflCall : String := "file_set_status_flags(f, arg)"

/-! ## The primitives' bodies, as the proof runs them (the rest are fdtab.lean's) -/

def getfdBody : Stmt := .seq (one "tcall") (.load "r" (Ref.at "agetfd" (v "fd")))
def setfdBody : Stmt := .seq (one "tcall") (.load "r" (Ref.at "asetfd" (v "fd")))
def getflBody : Stmt := .load "r" (Ref.at "aflags" (v "f"))
def setflBody : Stmt := .seq (one "sets") (.ghost (.assign "setf" (v "f")))

/-! ## The six arms -/

/-- Get the file, EBADF with none, else `s`. -/
def withFile (s : Stmt) : Stmt :=
  .seq (.call (lookupCall "fd") (lookupBody "fd"))
    (.ite (.eq (v "f") NONE) (.assign "r" errEBADF) s)

/-- F_DUPFD, F_DUPFD_CLOEXEC: fdtab.lean's dup with `arg` and the flag. -/
def dupfdS : Stmt :=
  withFile (.seq (.call installCall installBody) (.ite (isErr "r") (.call putCall putBody) .skip))

def getflS : Stmt := withFile (.seq (.call getflCall getflBody) (.call putCall putBody))

def setflS : Stmt :=
  withFile (.seq (.call setflCall setflBody) (.seq (.call putCall putBody) (.assign "r" (.lit 0))))

def fcntlS : Stmt :=
  withTab
    (.ite (.or (.eq (v "cmd") fDupfd) (.eq (v "cmd") fDupfdCloexec)) dupfdS
    (.ite (.eq (v "cmd") fGetfd) (.call getfdCall getfdBody)
    (.ite (.eq (v "cmd") fSetfd) (.call setfdCall setfdBody)
    (.ite (.eq (v "cmd") fGetfl) getflS
    (.ite (.eq (v "cmd") fSetfl) setflS
      (.assign "r" errEINVAL))))))

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "gets" = 0 ∧ l "puts" = 0 ∧ l "handed" = 0 ∧ l "tcall" = 0 ∧ l "sets" = 0

structure Post (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- The result on each arm. -/
  result : l "r" =
    if g0 "atab" 0 = 0 then 2 ^ 64 - 9
    else if l0 "cmd" = 0 ∨ l0 "cmd" = 1030 then
      (if g0 "afile" (l0 "fd") = 0 then 2 ^ 64 - 9 else g0 "ainst" (g0 "afile" (l0 "fd")))
    else if l0 "cmd" = 1 then g0 "agetfd" (l0 "fd")
    else if l0 "cmd" = 2 then g0 "asetfd" (l0 "fd")
    else if l0 "cmd" = 3 then
      (if g0 "afile" (l0 "fd") = 0 then 2 ^ 64 - 9 else g0 "aflags" (g0 "afile" (l0 "fd")))
    else if l0 "cmd" = 4 then (if g0 "afile" (l0 "fd") = 0 then 2 ^ 64 - 9 else 0)
    else 2 ^ 64 - 22
  /-- One reference got by an arm that looks a file up (the two dups,
  F_GETFL, F_SETFL), with a table and a file; none otherwise. -/
  gets : l "gets" = if g0 "atab" 0 ≠ 0 ∧
                       (l0 "cmd" = 0 ∨ l0 "cmd" = 1030 ∨ l0 "cmd" = 3 ∨ l0 "cmd" = 4) ∧
                       g0 "afile" (l0 "fd") ≠ 0 then 1 else 0
  /-- The reference got is the slot's or is put: exactly one of the two. -/
  one : l "handed" + l "puts" = l "gets"
  /-- The slot's exactly on a dup arm whose fd_install answered a
  descriptor. -/
  handed : l "handed" = if l "gets" ≠ 0 ∧ (l0 "cmd" = 0 ∨ l0 "cmd" = 1030) ∧
                           g0 "ainst" (g0 "afile" (l0 "fd")) < 2 ^ 64 - 4095 then 1 else 0
  /-- Either way, of the file got. -/
  handf : l "handed" ≠ 0 → l "handf" = g0 "afile" (l0 "fd")
  putf : l "puts" ≠ 0 → l "putf" = g0 "afile" (l0 "fd")
  /-- The flags stored exactly once on F_SETFL with a file, to that file. -/
  sets : l "sets" = if l "gets" ≠ 0 ∧ l0 "cmd" = 4 then 1 else 0
  setf : l "sets" ≠ 0 → l "setf" = g0 "afile" (l0 "fd")
  /-- The table's F_GETFD or F_SETFD ran exactly once on those arms
  with a table, and never otherwise. -/
  tcall : l "tcall" = if g0 "atab" 0 ≠ 0 ∧ (l0 "cmd" = 1 ∨ l0 "cmd" = 2) then 1 else 0

variable {id : Nat}

theorem fcntl_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id fcntlS.size (fun g l => g = g0 ∧ l = l0) fcntlS (Post g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, hh, htc, hs⟩ := h0
    simp only [fcntlS, withTab, withFile, dupfdS, getflS, setflS, tabBody, lookupBody,
      installBody, getfdBody, setfdBody, getflBody, setflBody, putBody, isErr, one, wp, v,
      NONE, errEBADF, errEINVAL, fDupfd, fGetfd, fSetfd, fGetfl, fSetfl, fDupfdCloexec,
      Ref.at, Ref.scalar, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply,
      String.reduceEq, ite_true, ite_false, true_and]
    have hc : l "cmd" = 0 ∨ l "cmd" = 1030 ∨ l "cmd" = 1 ∨ l "cmd" = 2 ∨ l "cmd" = 3 ∨
        l "cmd" = 4 ∨ (l "cmd" ≠ 0 ∧ l "cmd" ≠ 1030 ∧ l "cmd" ≠ 1 ∧ l "cmd" ≠ 2 ∧
        l "cmd" ≠ 3 ∧ l "cmd" ≠ 4) := by omega
    by_cases ht : g "atab" 0 = 0 <;>
    by_cases hf : g "afile" (l "fd") = 0 <;>
    by_cases he : 2 ^ 64 - 4096 < g "ainst" (g "afile" (l "fd")) <;>
    rcases hc with hc | hc | hc | hc | hc | hc | hc <;>
    simp [ht, hf, he, hc] <;> constructor <;>
    simp [ht, hf, hc, hgets, hputs, hh, htc, hs] <;> omega)

/-- The calls of fcntl, as the C has them. -/
theorem calls_eq :
    callTexts fcntlS = ["t = fd_table()",
      "f = fd_lookup(t, fd)", "r = fd_install(t, f, cmd == F_DUPFD_CLOEXEC, arg)", "file_put(f)",
      "r = fd_get_cloexec(t, fd)",
      "r = fd_set_cloexec(t, fd, (arg & FD_CLOEXEC) != 0)",
      "f = fd_lookup(t, fd)", "r = file_status_flags(f)", "file_put(f)",
      "f = fd_lookup(t, fd)", "file_set_status_flags(f, arg)", "file_put(f)"] := by
  decide

/-- info: 'Files.Fcntl.fcntl_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fcntl_tr

/-- info: 'Files.Fcntl.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.Fcntl
