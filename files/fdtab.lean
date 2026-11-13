-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq
import files.fdcall

/-!
# files/fdtab.lean

The calls on the descriptor table (PLAN.md, F1b's g9, grain c3),
emitted as files/fdtab.c by fdtab_gen.lean in place of files/calls.c's
hand-written sys_close, sys_dup, sys_dup2 and sys_dup3, in the form
files/fdcall.lean set: the statement over answer words, ghost counts
for what is got, put and handed to a slot, one triple by `Tr.wp` per
call, the calls the text makes spelled out.

    t = fd_table();                         -- every call: the caller's table
    if (t == NULL) r = ERR(EBADF);          --   (none is EBADF)

    close:  r = fd_close(t, fd);            -- the table's; no reference held
    dup:    f = fd_lookup(t, fd);           -- get
            if (f == NULL) r = ERR(EBADF);
            else { r = fd_install(t, f, false, 0);
                   if (ERR_FIRST - 1 < r) file_put(f); }  -- slot's, or put
    dup2:   if (oldfd == newfd) {           -- get, put
                f = fd_lookup(t, oldfd);
                if (f == NULL) r = ERR(EBADF);
                else { file_put(f); r = newfd; }
            } else r = fd_dup2(t, oldfd, newfd, false);
    dup3:   if (oldfd == newfd) r = ERR(EINVAL);
            else if (flags != 0 && flags != O_CLOEXEC) r = ERR(EINVAL);
            else r = fd_dup2(t, oldfd, newfd, (flags & O_CLOEXEC) != 0);

`ERR_FIRST - 1 < r` is IS_ERR(r) (syscall/syscall.h: `r >= ERR_FIRST`,
and ERR_FIRST is not zero), written with the model's one order. The
hand-written dup3 refused `(flags & ~(uint64_t)O_CLOEXEC) != 0`; for a
64-bit word that is `flags` other than 0 and O_CLOEXEC (one bit), which
the model's conditions can say (`dup3_mask`, below, on `BitVec 64`).
The hand-written dup read the table twice (`files()`, then again in
`get`); a thread's table is cleared only by its own exit (proc.c), so
the one read here is the same table.

## The model

As files/fdcall.lean's: each primitive is a `call` whose text is
printed and whose body the proof runs, reading its answer from a word
of its own the program never writes; the theorems hold for every
memory, so whatever each primitive answers.

* `fd_table()`: `atab`, NULL or the calling thread's table (calls.c's
  `files()`: its group's, or the bare threads'). Touches no count.
* `fd_lookup(t, x)`: `afile` at `x`, NULL or a file with one reference
  for the caller (files/fd.lean's `lookup`); the ghost `gets` counts it.
* `fd_install(t, f, ...)`: `ainst` at `f`, the descriptor or an error.
  By fd.h's contract (files/fd.lean's `install`) a descriptor means the
  table took over the caller's reference, an error that it is still
  the caller's: the ghosts `handed` and `handf` count it and name the
  file.
* `fd_close(t, fd)`, `fd_dup2(t, oldfd, newfd, c)`: `aclose` at `fd`,
  `adup2` at `oldfd`; the ghost `tcall` counts the call. Each takes and
  drops its references inside the table's own operation (fd.lean,
  proved); the caller holds none.
* `file_put(f)`: files/fdcall.lean's, the ghosts `puts` and `putf`.

## What is proved

Of each call, from every memory and from locals with the ghosts at
zero, the call runs, in at most its statement's `size` instructions,
to (`close_tr`, `dup_tr`, `dup2_tr`, `dup3_tr`; the structures
`ClosePost`, `DupPost`, `Dup2Post`, `Dup3Post`):

* the result, errno for errno the hand-written C's: EBADF with no
  table; close and dup3 the table's answer (dup3 EINVAL first for
  oldfd = newfd or a flag other than O_CLOEXEC); dup EBADF with no
  file, else fd_install's answer; dup2 with oldfd = newfd EBADF with no
  file and newfd with one, else the table's answer;
* the reference: close and dup3 get and put nothing; dup2 puts exactly
  what it got, the same file; dup's file got is the slot's (fd_install
  answered a descriptor) or put (an error), exactly one of the two on
  every run (`handed + puts = gets`), and the one is that file;
* the calls the text makes, in order, and no other (`calls_eq`);
* memory is as it was: the program stores nothing.

As files/fdcall.lean, the reference theorem is the balance on the
program's own runs; the link to files/fd.lean's invariant is grain
c10's (fdcall.lean's header, "What the link to files/fd.lean lacks",
applies here unchanged).

What is assumed beyond the model: the primitives' contracts
(fdtab_prims.h; fd.h for the table's calls, emitted from
files/fd.lean; calls.c's `files()` behind fd_table, trusted). The
arguments are uint64_t in C and naturals here; no arithmetic is done
on them.
-/

set_option warningAsError true

namespace Files.FdTab
open Model Model.Seq
open Files.FdCall (v NONE one B errEBADF putCall putBody callTexts)

def errEINVAL : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)
def oCloexec : Expr := .sym "O_CLOEXEC" 524288

/-- IS_ERR(x): `x >= ERR_FIRST`. -/
def isErr (x : String) : Cond := .lt (.sym "ERR_FIRST - 1" (2 ^ 64 - 4096)) (v x)

def tabCall : String := "t = fd_table()"
def closeCall : String := "r = fd_close(t, fd)"
def lookupCall (x : String) : String := s!"f = fd_lookup(t, {x})"
def installCall : String := "r = fd_install(t, f, false, 0)"
def dup2Call : String := "r = fd_dup2(t, oldfd, newfd, false)"
def dup3Call : String := "r = fd_dup2(t, oldfd, newfd, (flags & O_CLOEXEC) != 0)"

/-! ## The primitives' bodies, as the proof runs them -/

def tabBody : Stmt := .load "t" (Ref.scalar "atab")
def lookupBody (x : String) : Stmt :=
  .seq (.load "f" (Ref.at "afile" (v x))) (.ite (.ne (v "f") NONE) (one "gets") .skip)
def installBody : Stmt :=
  .seq (.load "r" (Ref.at "ainst" (v "f")))
    (.ite (isErr "r") .skip
      (.ghost (.seq (.assign "handed" (.add (v "handed") (.lit 1))) (.assign "handf" (v "f")))))
def closeBody : Stmt := .seq (one "tcall") (.load "r" (Ref.at "aclose" (v "fd")))
def dup2Body : Stmt := .seq (one "tcall") (.load "r" (Ref.at "adup2" (v "oldfd")))

/-! ## The four calls -/

/-- The caller's table, EBADF with none, else `s`. -/
def withTab (s : Stmt) : Stmt :=
  .seq (.call tabCall tabBody) (.ite (.eq (v "t") NONE) (.assign "r" errEBADF) s)

def closeS : Stmt := withTab (.call closeCall closeBody)

def dupS : Stmt :=
  withTab (.seq (.call (lookupCall "fd") (lookupBody "fd"))
    (.ite (.eq (v "f") NONE) (.assign "r" errEBADF)
      (.seq (.call installCall installBody) (.ite (isErr "r") (.call putCall putBody) .skip))))

def dup2S : Stmt :=
  withTab (.ite (.eq (v "oldfd") (v "newfd"))
    (.seq (.call (lookupCall "oldfd") (lookupBody "oldfd"))
      (.ite (.eq (v "f") NONE) (.assign "r" errEBADF)
        (.seq (.call putCall putBody) (.assign "r" (v "newfd")))))
    (.call dup2Call dup2Body))

def dup3S : Stmt :=
  withTab (.ite (.eq (v "oldfd") (v "newfd")) (.assign "r" errEINVAL)
    (.ite (.and (.ne (v "flags") (.lit 0)) (.ne (v "flags") oCloexec)) (.assign "r" errEINVAL)
      (.call dup3Call dup2Body)))

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "gets" = 0 ∧ l "puts" = 0 ∧ l "handed" = 0 ∧ l "tcall" = 0

structure ClosePost (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- EBADF with no table, else the table's answer. -/
  result : l "r" = if g0 "atab" 0 = 0 then 2 ^ 64 - 9 else g0 "aclose" (l0 "fd")
  /-- The table's close ran exactly when there was a table. -/
  tcall : l "tcall" = if g0 "atab" 0 = 0 then 0 else 1
  /-- No reference got, none put. -/
  gets : l "gets" = 0
  puts : l "puts" = 0

structure DupPost (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- EBADF with no table or no file, else fd_install's answer. -/
  result : l "r" = if g0 "atab" 0 = 0 ∨ g0 "afile" (l0 "fd") = 0 then 2 ^ 64 - 9
                   else g0 "ainst" (g0 "afile" (l0 "fd"))
  /-- One reference got with a table and a file, none otherwise. -/
  gets : l "gets" = if g0 "atab" 0 ≠ 0 ∧ g0 "afile" (l0 "fd") ≠ 0 then 1 else 0
  /-- The reference got is the slot's or is put: exactly one of the two. -/
  one : l "handed" + l "puts" = l "gets"
  /-- The slot's exactly when fd_install answered a descriptor. -/
  handed : l "handed" = if l "gets" ≠ 0 ∧ g0 "ainst" (g0 "afile" (l0 "fd")) < 2 ^ 64 - 4095
                        then 1 else 0
  /-- Either way, of the file got. -/
  handf : l "handed" ≠ 0 → l "handf" = g0 "afile" (l0 "fd")
  putf : l "puts" ≠ 0 → l "putf" = g0 "afile" (l0 "fd")
  /-- No table call but the install. -/
  tcall : l "tcall" = 0

structure Dup2Post (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- EBADF with no table; with oldfd = newfd, EBADF with no file and
  newfd with one; else the table's answer. -/
  result : l "r" = if g0 "atab" 0 = 0 then 2 ^ 64 - 9
                   else if l0 "oldfd" = l0 "newfd" then
                     (if g0 "afile" (l0 "oldfd") = 0 then 2 ^ 64 - 9 else l0 "newfd")
                   else g0 "adup2" (l0 "oldfd")
  /-- A reference got only by oldfd = newfd with a file. -/
  gets : l "gets" = if g0 "atab" 0 ≠ 0 ∧ l0 "oldfd" = l0 "newfd" ∧ g0 "afile" (l0 "oldfd") ≠ 0
                    then 1 else 0
  /-- Put exactly as often as got, and that file. -/
  puts : l "puts" = l "gets"
  putf : l "puts" ≠ 0 → l "putf" = g0 "afile" (l0 "oldfd")
  handed : l "handed" = 0
  /-- The table's dup2 ran exactly when oldfd and newfd differ. -/
  tcall : l "tcall" = if g0 "atab" 0 ≠ 0 ∧ l0 "oldfd" ≠ l0 "newfd" then 1 else 0

structure Dup3Post (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- EBADF with no table; EINVAL for oldfd = newfd or a flag other
  than O_CLOEXEC; else the table's answer. -/
  result : l "r" = if g0 "atab" 0 = 0 then 2 ^ 64 - 9
                   else if l0 "oldfd" = l0 "newfd" then 2 ^ 64 - 22
                   else if l0 "flags" ≠ 0 ∧ l0 "flags" ≠ 524288 then 2 ^ 64 - 22
                   else g0 "adup2" (l0 "oldfd")
  gets : l "gets" = 0
  puts : l "puts" = 0
  tcall : l "tcall" = if g0 "atab" 0 ≠ 0 ∧ l0 "oldfd" ≠ l0 "newfd" ∧
                         ¬ (l0 "flags" ≠ 0 ∧ l0 "flags" ≠ 524288) then 1 else 0

variable {id : Nat}

theorem close_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id closeS.size (fun g l => g = g0 ∧ l = l0) closeS (ClosePost g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, _, htc⟩ := h0
    simp only [closeS, withTab, tabBody, closeBody, one, wp, v, NONE, errEBADF, Ref.at,
      Ref.scalar, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq,
      ite_true, ite_false, true_and]
    by_cases ht : g "atab" 0 = 0 <;>
    simp [ht] <;> constructor <;> simp [ht, hgets, hputs, htc])

theorem dup_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id dupS.size (fun g l => g = g0 ∧ l = l0) dupS (DupPost g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, hh, htc⟩ := h0
    simp only [dupS, withTab, tabBody, lookupBody, installBody, putBody, isErr, one, wp, v,
      NONE, errEBADF, Ref.at, Ref.scalar, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply,
      String.reduceEq, ite_true, ite_false, true_and]
    by_cases ht : g "atab" 0 = 0 <;>
    by_cases hf : g "afile" (l "fd") = 0 <;>
    by_cases he : 2 ^ 64 - 4096 < g "ainst" (g "afile" (l "fd")) <;>
    simp [ht, hf, he] <;> constructor <;> simp [ht, hf, hgets, hputs, hh, htc] <;> omega)

theorem dup2_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id dup2S.size (fun g l => g = g0 ∧ l = l0) dup2S (Dup2Post g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, hh, htc⟩ := h0
    simp only [dup2S, withTab, tabBody, lookupBody, dup2Body, putBody, one, wp, v, NONE,
      errEBADF, Ref.at, Ref.scalar, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply,
      String.reduceEq, ite_true, ite_false, true_and]
    by_cases ht : g "atab" 0 = 0 <;>
    by_cases hq : l "oldfd" = l "newfd" <;>
    by_cases hf : g "afile" (l "oldfd") = 0 <;>
    by_cases hf2 : g "afile" (l "newfd") = 0 <;>
    simp [ht, hq, hf, hf2] <;> constructor <;> simp [ht, hq, hf, hf2, hgets, hputs, hh, htc])

theorem dup3_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id dup3S.size (fun g l => g = g0 ∧ l = l0) dup3S (Dup3Post g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hgets, hputs, _, htc⟩ := h0
    simp only [dup3S, withTab, tabBody, dup2Body, one, wp, v, NONE, errEBADF, errEINVAL,
      oCloexec, Ref.at, Ref.scalar, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply,
      String.reduceEq, ite_true, ite_false, true_and]
    by_cases ht : g "atab" 0 = 0 <;>
    by_cases hq : l "oldfd" = l "newfd" <;>
    by_cases hz : l "flags" = 0 <;>
    by_cases hc : l "flags" = 524288 <;>
    simp [ht, hq, hz, hc] <;> constructor <;> simp [ht, hq, hz, hc, hgets, hputs, htc])

/-- dup3's check as the hand-written C had it, on a 64-bit word: a
flag other than O_CLOEXEC (one bit, 1 << 19) is set exactly when the
word is neither 0 nor O_CLOEXEC, the two comparisons the text makes. -/
theorem dup3_mask (x : BitVec 64) :
    (x &&& ~~~(524288 : BitVec 64) = 0) ↔ (x = 0 ∨ x = 524288) := by
  rw [show (524288 : BitVec 64) = BitVec.twoPow 64 19 by decide]
  constructor
  · intro h
    have hb : ∀ i, i ≠ 19 → x.getLsbD i = false := by
      intro i hi
      have := congrArg (fun y => y.getLsbD i) h
      by_cases hl : i < 64
      · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_twoPow, hl] at this
        cases hx : x.getLsbD i <;> simp_all
      · exact BitVec.getLsbD_of_ge x i (by omega)
    by_cases h19 : x.getLsbD 19
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases e : i = 19
      · subst e; simp [h19]
      · simp [hb i e, BitVec.getLsbD_twoPow]; omega
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases e : i = 19
      · subst e; simpa using h19
      · simp [hb i e]
  · rintro (h | h) <;> subst h <;> decide

/-- The calls of the four, as the C has them. -/
theorem calls_eq :
    callTexts closeS = ["t = fd_table()", "r = fd_close(t, fd)"] ∧
    callTexts dupS = ["t = fd_table()", "f = fd_lookup(t, fd)", "r = fd_install(t, f, false, 0)",
      "file_put(f)"] ∧
    callTexts dup2S = ["t = fd_table()", "f = fd_lookup(t, oldfd)", "file_put(f)",
      "r = fd_dup2(t, oldfd, newfd, false)"] ∧
    callTexts dup3S = ["t = fd_table()",
      "r = fd_dup2(t, oldfd, newfd, (flags & O_CLOEXEC) != 0)"] := by
  decide

/-- info: 'Files.FdTab.dup_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dup_tr

/-- info: 'Files.FdTab.dup3_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dup3_mask

/-- info: 'Files.FdTab.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.FdTab
