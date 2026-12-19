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
spelled out. The file is got first, whatever the request, as Linux's
fdget_raw gets it before do_fcntl, and an O_PATH file refuses all
but five requests, as check_fcntl_cmd does (grain c11); then a
dispatch on the request into six arms, and EINVAL for any other:

    t = fd_table();                               -- the caller's table
    if (t == NULL) r = ERR(EBADF);                --   (none is EBADF)
    else {
        f = fd_lookup(t, fd);                     -- get
        if (f == NULL) r = ERR(EBADF);
        else if ((pa = file_is_path(f)) != 0 && cmd != F_DUPFD && cmd != F_DUPFD_CLOEXEC
                 && cmd != F_GETFD && cmd != F_SETFD && cmd != F_GETFL) {
            r = ERR(EBADF); file_put(f);          -- refused on O_PATH, put
        } else if (cmd == F_DUPFD || cmd == F_DUPFD_CLOEXEC) {
            r = fd_install(t, f, cmd == F_DUPFD_CLOEXEC, (uint32_t)arg);
            if (ERR_FIRST - 1 < r) file_put(f);   -- slot's, or put
        } else {
            if (cmd == F_GETFD) r = fd_get_cloexec(t, fd);       -- the table's
            else if (cmd == F_SETFD) r = fd_set_cloexec(t, fd, (arg & FD_CLOEXEC) != 0);
            else if (cmd == F_GETFL) r = file_status_flags(f);
            else if (cmd == F_SETFL) { r = file_set_status_flags(f, arg); }
            else r = ERR(EINVAL);
            file_put(f);                          -- put
        }
    }

F_DUPFD and F_DUPFD_CLOEXEC are files/fdtab.lean's dup with the
minimum descriptor `arg`, cut to 32 bits as Linux's `int` argument
cuts it (grain c11), and the flag; IS_ERR(r) is `ERR_FIRST - 1 <
r` as in fdtab.lean. F_GETFD's answer is FD_CLOEXEC (1) or 0, fd.c's;
F_GETFD and F_SETFD hold the file's reference around the table's
call, which takes the table's lock and holds none after it.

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
  table's own operation under its lock (files/fdg.lean, `getCl`,
  `setCl`, proved) and holds no reference after it.
* `file_is_path(f)`: fdcall.lean's, `aopath` at the file (contract
  in fdcall_prims.h).
* `file_status_flags(f)`: `aflags` at the file. In calls.c the mask
  is `O_ACCMODE | O_APPEND | O_NONBLOCK | O_NOATIME | O_PATH`.
* `file_set_status_flags(f, arg)`: calls.c returns EPERM for a denied
  O_NOATIME addition, otherwise stores O_APPEND,
  O_NONBLOCK and O_NOATIME with one atomic release store.
  The ghosts `sets` and `setf` count the call and name its file.
  The word it writes is the file's and no proof here reads it.

## What is proved

From every memory and from locals with the ghosts at zero, the call
runs, in at most `fcntlS.size` instructions, to (`fcntl_tr`, the
structure `Post`):

* the result on each arm: EBADF with no table or no file, whatever
  the request, and on an O_PATH file for any request but the dups,
  F_GETFD, F_SETFD and F_GETFL; then F_DUPFD and F_DUPFD_CLOEXEC fd_install's answer;
  F_GETFD and F_SETFD the table's answer; F_GETFL the file's status
  flags; F_SETFL the setter’s result; any other request EINVAL;
* the reference: a file is got exactly when there are a table and a
  file; the file got is handed to a slot (fd_install answered a
  descriptor, the two dup arms) or put (every other way out), exactly
  one of the two on every run (`handed + puts = gets`), and the one is
  that file; no request but the dups hands it to a slot; F_GETFD and
  F_SETFD call the table exactly once, with the file held;
* F_SETFL calls the setter exactly once, to the file got when it is
  not O_PATH, and only there;
* the calls the text makes, in order, and no other (`calls_eq`);
* memory is as it was: the program stores nothing but through its
  primitives.

As files/fdcall.lean, the reference theorem is the balance on the
program's own runs; the link to files/fdg.lean's invariant is grain
c10's (fdcall.lean's header, "The link to files/fdg.lean",
applies here unchanged).

## Against Linux

Emitted as the hand-written C was (PLAN.md, c4's paragraph, says
these), less what grain c11 changed: the descriptor is looked up
before the request, as Linux's fdget_raw, so an unknown request on a
bad descriptor is EBADF in both; and an O_PATH file refuses every
request but the dups, F_GETFD, F_SETFD and F_GETFL with EBADF, as
check_fcntl_cmd; and F_DUPFD's minimum is cut to 32 bits, as Linux
cuts it. Linux's F_DUPFD is EINVAL with a minimum at or above
RLIMIT_NOFILE, and fd_install is EINVAL at or above FD_MAX, which is
what prlimit64 reports as that limit (PLAN.md, grain c19), so the two
agree.

What is assumed beyond the model: the primitives' contracts
(fcntl_prims.h, fdtab_prims.h and fdcall_prims.h, calls.c, trusted;
fd.h for the table's calls, emitted from files/fdg.lean). The arguments
are uint64_t in C and naturals here; no arithmetic is done on them but
the cut of F_DUPFD's `arg`, inside fd_install's call text, whose answer
the model reads as anything.
-/

set_option warningAsError true

namespace Files.Fcntl
open Model Model.Seq
open Files.FdCall (v NONE one B errEBADF putCall putBody pathCall pathBody callTexts)
open Files.FdTab (errEINVAL isErr tabCall tabBody withTab lookupCall lookupBody installBody)

def fDupfd : Expr := .sym "F_DUPFD" 0
def fGetfd : Expr := .sym "F_GETFD" 1
def fSetfd : Expr := .sym "F_SETFD" 2
def fGetfl : Expr := .sym "F_GETFL" 3
def fSetfl : Expr := .sym "F_SETFL" 4
def fDupfdCloexec : Expr := .sym "F_DUPFD_CLOEXEC" 1030

def installCall : String := "r = fd_install(t, f, cmd == F_DUPFD_CLOEXEC, (uint32_t)arg)"
def getfdCall : String := "r = fd_get_cloexec(t, fd)"
def setfdCall : String := "r = fd_set_cloexec(t, fd, (arg & FD_CLOEXEC) != 0)"
def getflCall : String := "r = file_status_flags(f)"
def setflCall : String := "r = file_set_status_flags(f, arg)"

/-! ## The primitives' bodies, as the proof runs them (the rest are fdtab.lean's) -/

def getfdBody : Stmt := .seq (one "tcall") (.load "r" (Ref.at "agetfd" (v "fd")))
def setfdBody : Stmt := .seq (one "tcall") (.load "r" (Ref.at "asetfd" (v "fd")))
def getflBody : Stmt := .load "r" (Ref.at "aflags" (v "f"))
def setflBody : Stmt := .seq (one "sets")
  (.seq (.ghost (.assign "setf" (v "f"))) (.load "r" (Ref.at "asetfl" (v "f"))))

/-! ## The six arms -/

/-- Get the file, EBADF with none, else `s`. -/
def withFile (s : Stmt) : Stmt :=
  .seq (.call (lookupCall "fd") (lookupBody "fd"))
    (.ite (.eq (v "f") NONE) (.assign "r" errEBADF) s)

/-- F_DUPFD, F_DUPFD_CLOEXEC: fdtab.lean's dup with `arg` and the flag;
the file is the slot's, or put. -/
def dupfdS : Stmt :=
  .seq (.call installCall installBody) (.ite (isErr "r") (.call putCall putBody) .skip)

/-- The other requests, with the file held; then the put. -/
def otherS : Stmt :=
  .seq
    (.ite (.eq (v "cmd") fGetfd) (.call getfdCall getfdBody)
    (.ite (.eq (v "cmd") fSetfd) (.call setfdCall setfdBody)
    (.ite (.eq (v "cmd") fGetfl) (.call getflCall getflBody)
    (.ite (.eq (v "cmd") fSetfl) (.call setflCall setflBody)
      (.assign "r" errEINVAL)))))
    (.call putCall putBody)

/-- Refused on an O_PATH file: every request but the dups, F_GETFD,
F_SETFD and F_GETFL (Linux's check_fcntl_cmd). -/
def refused : Cond :=
  .and (.ne (v "pa") (.lit 0))
    (.and (.ne (v "cmd") fDupfd) (.and (.ne (v "cmd") fDupfdCloexec)
      (.and (.ne (v "cmd") fGetfd) (.and (.ne (v "cmd") fSetfd) (.ne (v "cmd") fGetfl)))))

def fcntlS : Stmt :=
  withTab (withFile
    (.seq (.call pathCall pathBody)
      (.ite refused (.seq (.assign "r" errEBADF) (.call putCall putBody))
        (.ite (.or (.eq (v "cmd") fDupfd) (.eq (v "cmd") fDupfdCloexec)) dupfdS otherS))))

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "gets" = 0 ∧ l "puts" = 0 ∧ l "handed" = 0 ∧ l "tcall" = 0 ∧ l "sets" = 0

structure Post (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- The result on each arm. -/
  result : l "r" =
    if g0 "atab" 0 = 0 ∨ g0 "afile" (l0 "fd") = 0 then 2 ^ 64 - 9
    else if g0 "aopath" (g0 "afile" (l0 "fd")) ≠ 0 ∧ l0 "cmd" ≠ 0 ∧ l0 "cmd" ≠ 1030 ∧
      l0 "cmd" ≠ 1 ∧ l0 "cmd" ≠ 2 ∧ l0 "cmd" ≠ 3 then 2 ^ 64 - 9
    else if l0 "cmd" = 0 ∨ l0 "cmd" = 1030 then g0 "ainst" (g0 "afile" (l0 "fd"))
    else if l0 "cmd" = 1 then g0 "agetfd" (l0 "fd")
    else if l0 "cmd" = 2 then g0 "asetfd" (l0 "fd")
    else if l0 "cmd" = 3 then g0 "aflags" (g0 "afile" (l0 "fd"))
    else if l0 "cmd" = 4 then g0 "asetfl" (g0 "afile" (l0 "fd"))
    else 2 ^ 64 - 22
  /-- One reference got, whatever the request, with a table and a
  file; none otherwise. -/
  gets : l "gets" = if g0 "atab" 0 ≠ 0 ∧ g0 "afile" (l0 "fd") ≠ 0 then 1 else 0
  /-- The reference got is the slot's or is put: exactly one of the two. -/
  one : l "handed" + l "puts" = l "gets"
  /-- The slot's exactly on a dup arm whose fd_install answered a
  descriptor. -/
  handed : l "handed" = if l "gets" ≠ 0 ∧ (l0 "cmd" = 0 ∨ l0 "cmd" = 1030) ∧
                           g0 "ainst" (g0 "afile" (l0 "fd")) < 2 ^ 64 - 4095 then 1 else 0
  /-- Either way, of the file got. -/
  handf : l "handed" ≠ 0 → l "handf" = g0 "afile" (l0 "fd")
  putf : l "puts" ≠ 0 → l "putf" = g0 "afile" (l0 "fd")
  /-- The setter called exactly once on F_SETFL with a file not O_PATH,
  to that file. -/
  sets : l "sets" = if l "gets" ≠ 0 ∧ l0 "cmd" = 4 ∧ g0 "aopath" (g0 "afile" (l0 "fd")) = 0
                    then 1 else 0
  setf : l "sets" ≠ 0 → l "setf" = g0 "afile" (l0 "fd")
  /-- The table's F_GETFD or F_SETFD ran exactly once on those arms
  with a table and a file, and never otherwise. -/
  tcall : l "tcall" = if l "gets" ≠ 0 ∧ (l0 "cmd" = 1 ∨ l0 "cmd" = 2) then 1 else 0

variable {id : Nat}

theorem fcntl_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id fcntlS.size (fun g l => g = g0 ∧ l = l0) fcntlS (Post g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, hh, htc, hs⟩ := h0
    simp only [fcntlS, withTab, withFile, refused, dupfdS, otherS, tabBody, pathBody, lookupBody,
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
    by_cases ho : g "aopath" (g "afile" (l "fd")) = 0 <;>
    rcases hc with hc | hc | hc | hc | hc | hc | hc <;>
    simp [ht, hf, he, ho, hc] <;> constructor <;>
    simp [ht, hf, ho, hc, hgets, hputs, hh, htc, hs] <;> omega)

/-- The calls of fcntl, as the C has them. -/
theorem calls_eq :
    callTexts fcntlS = ["t = fd_table()", "f = fd_lookup(t, fd)", "pa = file_is_path(f)",
      "file_put(f)", "r = fd_install(t, f, cmd == F_DUPFD_CLOEXEC, (uint32_t)arg)", "file_put(f)",
      "r = fd_get_cloexec(t, fd)",
      "r = fd_set_cloexec(t, fd, (arg & FD_CLOEXEC) != 0)",
      "r = file_status_flags(f)", "r = file_set_status_flags(f, arg)", "file_put(f)"] := by
  decide

/-- info: 'Files.Fcntl.fcntl_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fcntl_tr

/-- info: 'Files.Fcntl.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

/-! The three record commands enter separately after the dispatcher's
checked copy. As for F_GETFL, the primitive's result is arbitrary.
The dispatcher alone reads or writes the user address. -/
def lockS : Stmt :=
  withTab (withFile
    (.seq (.call pathCall pathBody)
      (.seq (.ite (.ne (v "pa") (.lit 0)) (.assign "r" errEBADF)
              (.call "r = posix_lock(t, fd, f, cmd)" (.load "r" (Ref.at "alock" (v "f")))))
            (.call putCall putBody))))

theorem lock_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id lockS.size (fun g l => g = g0 ∧ l = l0) lockS (fun g l =>
      g = g0 ∧ l "gets" = l "puts" ∧
      (l "puts" ≠ 0 → l "putf" = g0 "afile" (l0 "fd")) ∧
      l "r" = if g0 "atab" 0 = 0 ∨ g0 "afile" (l0 "fd") = 0 ∨
          g0 "aopath" (g0 "afile" (l0 "fd")) ≠ 0 then 2 ^ 64 - 9
        else g0 "alock" (g0 "afile" (l0 "fd"))) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, _⟩ := h0
    simp only [lockS, withTab, withFile, tabBody, pathBody, lookupBody,
      putBody, one, wp, v, NONE, errEBADF, Ref.at, Ref.scalar, Ref.eval,
      Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq,
      ite_true, ite_false, true_and]
    by_cases ht : g "atab" 0 = 0 <;>
    by_cases hf : g "afile" (l "fd") = 0 <;>
    by_cases ho : g "aopath" (g "afile" (l "fd")) = 0 <;>
    simp [ht, hf, ho, hgets, hputs])

end Files.Fcntl
