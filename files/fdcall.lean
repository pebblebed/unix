-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# files/fdcall.lean

The descriptor calls' one shape, get, use, put (PLAN.md, F1b's g9 as
the owner decided it on 2026-11-13; grain c1), and its first three
instances, emitted as files/fdcall.c by fdcall_gen.lean in place of
files/calls.c's hand-written sys_read, sys_write and sys_getdents64;
grain c2 added sys_lseek as a fourth, and a second shape with no
check and no lock (below, "The second shape") for sys_fstat and
sys_ioctl; grain c11 refused an O_PATH file before the check, as
Linux's fdget_pos does:

    f = fd_file(fd);                    -- get: the file, with a reference
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        pa = file_is_path(f);           -- opened O_PATH
        if (pa != 0) {
            r = ERR(EBADF);
        } else {
            ok = <the instance's check>(f); -- the mode
            if (ok == 0) {
                r = <the instance's errno>;
            } else {
                <prepare and lock>          -- file_pos_lock for lseek
                r = <the instance's use>;   -- the call that uses the file
                file_pos_unlock(f);
            }
        }
        file_put(f);                    -- put: the one drop
    }
    return r;

    instance         check                    errno         use
    sys_read         file_readable(f)         ERR(EBADF)    file_transfer(f, p, n, vector ? 3 : 0)
    sys_write        file_writable(f)         ERR(EBADF)    file_transfer(f, p, n, 1)
    sys_getdents64   file_has_readdir(f)      ERR(ENOTDIR)  file_transfer(f, p, n, 2)
    sys_lseek        file_has_lseek(f)        ERR(ESPIPE)   file_lseek(f, off, whence)

Its shape is the sixth operation of files/fdg.lean's test with the use
in the middle: `f = fd_lookup(fdt, fd)`, nothing that touches a count,
then the one `file_put`.

## Adding an instance

A call of this shape is one `Inst` (the C name, the check's call text,
the errno's text and value, the use's call text), one `fnOf` of it in
fdcall_gen.lean's list, and its theorems are `shape_tr` at that
`Inst`, one line (`read_tr` below), and its calls spelled out in
`calls_eq`, one conjunct. The check and the use are named by the text
of their calls (files/rw.lean is the form): their primitives go in
fdcall_prims.h with their contracts, and a use must touch no count
(its contract says so; `shape_calls` lists what is called). Nothing
else changes: `shape_tr` is proved once, for every `Inst`. A call
of another shape (close, dup, the vnode's get, use, put) is its own
`Stmt` in its own module, imitating this one: the statement over
answer words, the ghost counts, one triple by `Tr.wp`.

## The second shape

get, use, put, with no check and no lock (grain c2):

    f = fd_file(fd);                    -- get
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        r = <the instance's use>;
        file_put(f);                    -- put
    }
    return r;

    instance         use
    sys_fstat        file_stat(f)             (calls.c's stat_of of f and its vnode)
    sys_ioctl        file_ioctl(f, req, arg)  (f's ioctl over the scratch area, or ERR(ENOTTY))
    sys_fstatfs      file_statfs(f)           (calls.c's statfs_of of f and its vnode; u1e2)

sys_fstat and sys_fstatfs take an O_PATH file, as Linux's fdget_raw
does (fstatfs's measured on the reference kernel); sys_ioctl
refuses one with EBADF before the use, as fdget does (grain c11), by
the first shape's `file_is_path(f)` (`path2`, `Inst2`'s `pathOk`).

An instance is one `Inst2` (the C name, the use's call text, whether
it takes an O_PATH file), one
`fnOf2` in fdcall_gen.lean's list with its parameters, one line at
`shape2_tr` and one conjunct in `calls_eq`; `shape2_tr` is proved
once, for every `Inst2`, and states the result, the reference and
that memory is as it was (`Post2`), as `shape_tr` does without the
check and the lock. Whether ioctl has an operation is decided inside
its use (file_ioctl's contract), as the hand-written C decided it
inside the expression it returned.

## The model

Each primitive is a `call` whose text is printed and whose body the
proof runs (model/Seq.lean: the statement run alone, as the C runs it
on one CPU). A body reads the primitive's answer from a word of its
own that the program never writes, and the theorems are stated for
every memory, so they hold whatever each primitive answers:

* `fd_file(fd)`: the word `afile` at `fd`, NULL or a file. A file
  comes with one reference for the caller (calls.c: the calling
  group's table, or the bare threads', through fd.c's `fd_lookup`,
  which is files/fdg.lean's `lookup`); the ghost `gets` counts it.
* `file_is_path(f)`: `aopath` at the file, zero or not.
* the check: `achk` at the file, zero or not.
* `file_pos_lock(f)` and `file_pos_unlock(f)`: the file's position
  lock is taken and released when the file is positioned (`fpos`,
  not zero: no FILE_STREAM, a flag set at open and kept by every
  later store to `f->flags`, fdcall_prims.h); the ghosts `acq` and `rel` count them.
* the use: `ause` at the file, the result; the ghosts `used`, `acqU`
  and `relU` record that it ran and the lock counts as it ran.
* `file_put(f)`: the ghosts `puts` and `putf` count the put and name
  its file.

## What is proved

Of every instance of the first shape, from every memory and from locals with the ghosts
at zero, the call runs, in at most `(shape i).size` instructions, to
(`shape_tr`, the structure `Post`):

* the result: ERR(EBADF) with no file or an O_PATH one, the
  instance's errno when the check fails, else what the use returned;
* the reference: a run that got a file puts it exactly once, and that
  file (`gets` is 1 and `puts` is 1 with `putf` the file; both 0 with
  none); and the calls the text makes are the seven in order and no
  other (`shape_calls`), of which only the get and the put touch a
  count by their contracts (fdcall_prims.h);
* the position lock: the use runs only with a file not O_PATH whose
  check passed,
  with the lock taken once and not yet released when the file is
  positioned (`acqU`, `relU`), and on every path the lock is released
  as many times as taken, once with a positioned file used and never
  otherwise (`acq`, `rel`);
* memory is as it was: the program stores nothing.

Of every instance of the second (`shape2_tr`, the structure `Post2`):
the result is ERR(EBADF) with no file or one refused as O_PATH, else
what the use returned; a run that got a file put it exactly once, that
file, and used it once unless it was refused; the calls are the get,
the O_PATH test where the instance refuses one, the use and the put,
and no other (`shape2_calls`); memory is as it was.

## The link to files/fdg.lean

The preferred form of the reference theorem is that the call's steps
are the steps of fdg.lean's sixth operation or stutters over words its
invariant (`Inv`) does not read, so that `Inv`'s count equation
(open_file_count) covers a CPU inside sys_read. It is made, for the
six calls here, in files/calls_fdg.lean and calls_fdg_sim.lean (grain
c10): a test with these statements as operations, `fd_file` and
`file_put` given fdg.lean's bodies and every other call left as it is
here, and a forward simulation (model/Sim.lean) of it onto fdg.lean's
`progP`. What this header once listed as lacking is there: the test;
the steps fdg.lean's program takes that this text does not (`pf = f`,
the jump to the drops, the `pt` test), computed outright at each
call's test for a file; and that the checks, the position lock and
the use write no word `Inv` reads (`slot`, `cloex`, `resv`, `refs`,
`fcnt`, `tlive`, `box`), checked of each instruction of the bodies
this module gives them (that calls.c's functions are those bodies is
still fdcall_prims.h's). `shape_tr`'s balance on the
program's own runs stands beside it: it is of the C's text run alone
with the primitives answering anything; the link is of any number of
CPUs over the lock's specification, with the uses' effects on words
of their own left out as here.

What is assumed beyond the model: the primitives' contracts
(fdcall_prims.h; calls.c, trusted), the uses' among them (rw.c,
emitted from files/rw.lean, which proves their copies and not their
counts); that the position lock is a lock
(concurrency/adaptive.lean). The arguments are uint64_t in C and
naturals here; no arithmetic is done on them.
-/

set_option warningAsError true

namespace Files.FdCall
open Model Model.Seq

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0
def one (x : String) : Stmt := .ghost (.assign x (.add (v x) (.lit 1)))

def B : Bounds := fun _ _ => none

/-- One call of the shape: its C name, its check's call text (`ok =
...`), the errno when the check fails, and its use's call text (`r =
...`). -/
structure Inst where
  name : String
  check : String
  errName : String
  errVal : Nat
  use : String

def errEBADF : Expr := .sym "ERR(EBADF)" (2 ^ 64 - 9)

def getCall : String := "f = fd_file(fd)"
def pathCall : String := "pa = file_is_path(f)"
def lockCall (i : Inst) : String :=
  if i.name = "sys_lseek" then "file_pos_lock(f)"
  else if i.name = "sys_write" then "file_prepare_lock(f, p, n, true)"
  else "file_prepare_lock(f, p, n, false)"
def unlockCall : String := "file_pos_unlock(f)"
def putCall : String := "file_put(f)"

/-! ## The primitives' bodies, as the proof runs them -/

def getBody : Stmt :=
  .seq (.load "f" (Ref.at "afile" (v "fd"))) (.ite (.ne (v "f") NONE) (one "gets") .skip)
def pathBody : Stmt := .load "pa" (Ref.at "aopath" (v "f"))
def checkBody : Stmt := .load "ok" (Ref.at "achk" (v "f"))
def lockBody : Stmt :=
  .seq (.load "ps" (Ref.at "fpos" (v "f"))) (.ite (.ne (v "ps") (.lit 0)) (one "acq") .skip)
def unlockBody : Stmt :=
  .seq (.load "ps" (Ref.at "fpos" (v "f"))) (.ite (.ne (v "ps") (.lit 0)) (one "rel") .skip)
def useBody : Stmt :=
  .seq (.ghost (.seq (.assign "acqU" (v "acq")) (.assign "relU" (v "rel"))))
    (.seq (one "used") (.load "r" (Ref.at "ause" (v "f"))))
def putBody : Stmt := .seq (one "puts") (.ghost (.assign "putf" (v "f")))

/-! ## The shape -/

/-- get, use, put. -/
def shape (i : Inst) : Stmt :=
  .seq (.call getCall getBody)
    (.ite (.eq (v "f") NONE) (.assign "r" errEBADF)
      (.seq
        (.seq (.call pathCall pathBody)
          (.ite (.ne (v "pa") (.lit 0)) (.assign "r" errEBADF)
            (.seq (.call i.check checkBody)
              (.ite (.eq (v "ok") (.lit 0)) (.assign "r" (.sym i.errName i.errVal))
                (.seq (.call (lockCall i) lockBody)
                  (.seq (.call i.use useBody) (.call unlockCall unlockBody)))))))
        (.call putCall putBody)))

/-! ## The three instances -/

def readI : Inst :=
  { name := "sys_read", check := "ok = file_readable(f)", errName := "ERR(EBADF)",
    errVal := 2 ^ 64 - 9, use := "r = file_transfer(f, p, n, vector ? 3 : 0)" }
def writeI : Inst :=
  { name := "sys_write", check := "ok = file_writable(f)", errName := "ERR(EBADF)",
    errVal := 2 ^ 64 - 9, use := "r = file_transfer(f, p, n, 1)" }
def getdentsI : Inst :=
  { name := "sys_getdents64", check := "ok = file_has_readdir(f)", errName := "ERR(ENOTDIR)",
    errVal := 2 ^ 64 - 20, use := "r = file_transfer(f, p, n, 2)" }
def lseekI : Inst :=
  { name := "sys_lseek", check := "ok = file_has_lseek(f)", errName := "ERR(ESPIPE)",
    errVal := 2 ^ 64 - 29, use := "r = file_lseek(f, off, whence)" }

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "gets" = 0 ∧ l "puts" = 0 ∧ l "acq" = 0 ∧ l "rel" = 0 ∧ l "used" = 0

/-- What a run of instance `i` from memory `g0` and locals `l0` ends
in. `fl` is the file the get answered, `ok` the check's answer, `ps`
whether the file is positioned. -/
structure Post (i : Inst) (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- The result: EBADF with no file or an O_PATH one, the errno on a
  failed check, else the use's. -/
  result : l "r" = if g0 "afile" (l0 "fd") = 0 then 2 ^ 64 - 9
                   else if g0 "aopath" (g0 "afile" (l0 "fd")) ≠ 0 then 2 ^ 64 - 9
                   else if g0 "achk" (g0 "afile" (l0 "fd")) = 0 then i.errVal
                   else g0 "ause" (g0 "afile" (l0 "fd"))
  /-- One reference got with a file, none without. -/
  gets : l "gets" = if g0 "afile" (l0 "fd") = 0 then 0 else 1
  /-- Put exactly as often as got. -/
  puts : l "puts" = l "gets"
  /-- The put is of the file got. -/
  putf : g0 "afile" (l0 "fd") ≠ 0 → l "putf" = g0 "afile" (l0 "fd")
  /-- The use ran exactly when a file was got, not O_PATH, and its
  check passed. -/
  used : l "used" = if g0 "afile" (l0 "fd") ≠ 0 ∧ g0 "aopath" (g0 "afile" (l0 "fd")) = 0 ∧
                       g0 "achk" (g0 "afile" (l0 "fd")) ≠ 0 then 1 else 0
  /-- During the use, a positioned file's lock was taken once and not
  released; a stream's was not taken. -/
  held : l "used" ≠ 0 →
    l "acqU" = (if g0 "fpos" (g0 "afile" (l0 "fd")) = 0 then 0 else 1) ∧ l "relU" = 0
  /-- Taken only for a positioned file that was used, and released as
  often as taken, on every path. -/
  acq : l "acq" = if l "used" ≠ 0 ∧ g0 "fpos" (g0 "afile" (l0 "fd")) ≠ 0 then 1 else 0
  rel : l "rel" = l "acq"

variable {id : Nat}

/-- The shape, of every instance. -/
theorem shape_tr (i : Inst) (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape i).size (fun g l => g = g0 ∧ l = l0) (shape i) (Post i g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, hacq, hrel, hused⟩ := h0
    simp only [shape, getBody, pathBody, checkBody, lockBody, unlockBody, useBody, putBody,
      one, wp, v, NONE, errEBADF, Ref.at, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply,
      String.reduceEq, ite_true, ite_false, true_and]
    by_cases hf : g "afile" (l "fd") = 0 <;>
    by_cases ho : g "aopath" (g "afile" (l "fd")) = 0 <;>
    by_cases hk : g "achk" (g "afile" (l "fd")) = 0 <;>
    by_cases hp : g "fpos" (g "afile" (l "fd")) = 0 <;>
    simp [hf, ho, hk, hp, hgets, hputs, hacq, hrel, hused] <;>
    constructor <;> simp [hf, ho, hk, hp, hgets, hputs, hacq, hrel, hused])

/-! ## The second shape: get, use, put, no check and no lock -/

/-- A call of the second shape: its C name, its use's call text
(`r = ...`), and whether it takes an O_PATH file (Linux's fdget_raw)
or refuses one with EBADF (fdget). -/
structure Inst2 where
  name : String
  use : String
  pathOk : Bool

def use2Body : Stmt := .seq (one "used") (.load "r" (Ref.at "ause" (v "f")))

/-- `s`, or, when O_PATH files are refused, EBADF on one and else `s`. -/
def path2 (ok : Bool) (s : Stmt) : Stmt :=
  if ok then s
  else .seq (.call pathCall pathBody) (.ite (.ne (v "pa") (.lit 0)) (.assign "r" errEBADF) s)

/-- get, use, put. -/
def shape2 (i : Inst2) : Stmt :=
  .seq (.call getCall getBody)
    (.ite (.eq (v "f") NONE) (.assign "r" errEBADF)
      (.seq (path2 i.pathOk (.call i.use use2Body)) (.call putCall putBody)))

def fstatI : Inst2 := { name := "sys_fstat", use := "r = file_stat(f)", pathOk := true }
def ioctlI : Inst2 :=
  { name := "sys_ioctl", use := "r = file_ioctl(f, req, arg)", pathOk := false }
def fstatfsI : Inst2 := { name := "sys_fstatfs", use := "r = file_statfs(f)", pathOk := true }

/-- The ghosts at zero, at entry. -/
def Start2 (l : Loc) : Prop := l "gets" = 0 ∧ l "puts" = 0 ∧ l "used" = 0

/-- What a run of the second shape from memory `g0` and locals `l0`
ends in. -/
structure Post2 (i : Inst2) (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- The result: EBADF with no file or a refused O_PATH one, else the
  use's. -/
  result : l "r" = if g0 "afile" (l0 "fd") = 0 then 2 ^ 64 - 9
                   else if i.pathOk = false ∧ g0 "aopath" (g0 "afile" (l0 "fd")) ≠ 0 then
                     2 ^ 64 - 9
                   else g0 "ause" (g0 "afile" (l0 "fd"))
  /-- One reference got with a file, none without. -/
  gets : l "gets" = if g0 "afile" (l0 "fd") = 0 then 0 else 1
  /-- Put exactly as often as got. -/
  puts : l "puts" = l "gets"
  /-- The put is of the file got. -/
  putf : g0 "afile" (l0 "fd") ≠ 0 → l "putf" = g0 "afile" (l0 "fd")
  /-- The use ran exactly when a file was got and not refused. -/
  used : l "used" = if g0 "afile" (l0 "fd") ≠ 0 ∧
                       (i.pathOk = true ∨ g0 "aopath" (g0 "afile" (l0 "fd")) = 0) then 1 else 0

/-- The second shape, of every instance. -/
theorem shape2_tr (i : Inst2) (g0 : Store) (l0 : Loc) (h0 : Start2 l0) :
    Tr B id (shape2 i).size (fun g l => g = g0 ∧ l = l0) (shape2 i) (Post2 i g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, hused⟩ := h0
    obtain ⟨name, use, ok⟩ := i
    cases ok <;>
    simp only [shape2, path2, getBody, pathBody, use2Body, putBody, one, wp, v, NONE, errEBADF,
      Ref.at, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq, ite_true,
      ite_false, true_and, Bool.false_eq_true] <;>
    by_cases hf : g "afile" (l "fd") = 0 <;>
    by_cases ho : g "aopath" (g "afile" (l "fd")) = 0 <;>
    simp [hf, ho, hgets, hputs, hused] <;>
    constructor <;> simp [hf, ho, hgets, hputs, hused])

theorem fstat_tr (g0 : Store) (l0 : Loc) (h0 : Start2 l0) :
    Tr B id (shape2 fstatI).size (fun g l => g = g0 ∧ l = l0) (shape2 fstatI)
      (Post2 fstatI g0 l0) :=
  shape2_tr fstatI g0 l0 h0
theorem ioctl_tr (g0 : Store) (l0 : Loc) (h0 : Start2 l0) :
    Tr B id (shape2 ioctlI).size (fun g l => g = g0 ∧ l = l0) (shape2 ioctlI)
      (Post2 ioctlI g0 l0) :=
  shape2_tr ioctlI g0 l0 h0
theorem fstatfs_tr (g0 : Store) (l0 : Loc) (h0 : Start2 l0) :
    Tr B id (shape2 fstatfsI).size (fun g l => g = g0 ∧ l = l0) (shape2 fstatfsI)
      (Post2 fstatfsI g0 l0) :=
  shape2_tr fstatfsI g0 l0 h0

/-- The calls a statement's text makes, in order (a call's body is
the model of its callee and is not the caller's text). -/
def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The shape's calls: the get, the check, the lock, the use, the
unlock, the put, and no other. -/
theorem shape_calls (i : Inst) :
    callTexts (shape i) = [getCall, pathCall, i.check, lockCall i, i.use, unlockCall, putCall] := by
  simp [shape, callTexts]

/-- The second shape's calls: the get, the use, the put, and no
other. -/
theorem shape2_calls (i : Inst2) :
    callTexts (shape2 i) =
      if i.pathOk then [getCall, i.use, putCall] else [getCall, pathCall, i.use, putCall] := by
  cases i with | mk name use ok => cases ok <;> simp [shape2, path2, callTexts]

/-! ## The instances' theorems -/

theorem read_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape readI).size (fun g l => g = g0 ∧ l = l0) (shape readI) (Post readI g0 l0) :=
  shape_tr readI g0 l0 h0
theorem write_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape writeI).size (fun g l => g = g0 ∧ l = l0) (shape writeI) (Post writeI g0 l0) :=
  shape_tr writeI g0 l0 h0
theorem getdents_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape getdentsI).size (fun g l => g = g0 ∧ l = l0) (shape getdentsI)
      (Post getdentsI g0 l0) :=
  shape_tr getdentsI g0 l0 h0
theorem lseek_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id (shape lseekI).size (fun g l => g = g0 ∧ l = l0) (shape lseekI) (Post lseekI g0 l0) :=
  shape_tr lseekI g0 l0 h0

/-- The calls of the seven, as the C has them. -/
theorem calls_eq :
    callTexts (shape readI) = ["f = fd_file(fd)", "pa = file_is_path(f)",
      "ok = file_readable(f)", "file_prepare_lock(f, p, n, false)",
      "r = file_transfer(f, p, n, vector ? 3 : 0)", "file_pos_unlock(f)", "file_put(f)"] ∧
    callTexts (shape writeI) = ["f = fd_file(fd)", "pa = file_is_path(f)",
      "ok = file_writable(f)", "file_prepare_lock(f, p, n, true)",
      "r = file_transfer(f, p, n, 1)", "file_pos_unlock(f)", "file_put(f)"] ∧
    callTexts (shape getdentsI) = ["f = fd_file(fd)", "pa = file_is_path(f)",
      "ok = file_has_readdir(f)", "file_prepare_lock(f, p, n, false)",
      "r = file_transfer(f, p, n, 2)", "file_pos_unlock(f)", "file_put(f)"] ∧
    callTexts (shape lseekI) = ["f = fd_file(fd)", "pa = file_is_path(f)",
      "ok = file_has_lseek(f)", "file_pos_lock(f)",
      "r = file_lseek(f, off, whence)", "file_pos_unlock(f)", "file_put(f)"] ∧
    callTexts (shape2 fstatI) = ["f = fd_file(fd)", "r = file_stat(f)", "file_put(f)"] ∧
    callTexts (shape2 ioctlI) = ["f = fd_file(fd)", "pa = file_is_path(f)",
      "r = file_ioctl(f, req, arg)", "file_put(f)"] ∧
    callTexts (shape2 fstatfsI) = ["f = fd_file(fd)", "r = file_statfs(f)", "file_put(f)"] := by
  decide

/-- info: 'Files.FdCall.shape_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shape_tr

/-- info: 'Files.FdCall.shape2_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shape2_tr

/-- info: 'Files.FdCall.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.FdCall
