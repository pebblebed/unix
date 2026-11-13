-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# files/pipe2call.lean

sys_pipe2 (PLAN.md, F1b's g9 as the owner decided it on 2026-11-13;
grain c8, by imitation of files/fdcall.lean, grain c1, and
files/vncall.lean, grain c5), emitted as files/pipe2call.c by
pipe2call_gen.lean in place of files/calls.c's hand-written body:

    t = fd_table();                           -- the calling thread's table
    if (t == NULL) {
        r = ERR(EPERM);
    } else {
        ok = pipe2_flags_ok(flags);           -- no flag but O_CLOEXEC, O_NONBLOCK
        if (ok == 0) {
            r = ERR(EINVAL);
        } else {
            r = pipe_create(flags & O_NONBLOCK, &rd, &wr);  -- makes two files
            if (r < ERR_FIRST) {
                a = fd_install(t, rd, (flags & O_CLOEXEC) != 0, 0);
                if (a < ERR_FIRST) {
                    b = fd_install(t, wr, (flags & O_CLOEXEC) != 0, 0);
                    if (b < ERR_FIRST) {
                        pipe2_store_fds(a, b);  -- both slots': the scratch area
                        r = 0;
                    } else {
                        fd_close(t, a);         -- rd's slot closed again
                        file_put(wr);
                        r = b;
                    }
                } else {
                    file_put(rd);
                    file_put(wr);
                    r = a;
                }
            }
        }
    }
    return r;

`r < ERR_FIRST` is syscall.h's `!IS_ERR(r)`, so the paths are the
hand-written C's, errno for errno: EPERM with no table and EINVAL
for another flag, both before anything is made; pipe_create's error
with nothing made; the first install's error with both files put;
the second's with the first slot closed again and the second file
put; else 0 with the two descriptors stored. `fd_table` is calls.c's
`files()`, files/fdtab_prims.h's (grain c3's, reused), `pipe2_flags_ok`
calls.c's flag test and
`pipe2_store_fds` its store of the two as Linux's two ints, the read
end first, into the thread's scratch area (the dispatcher copies the
eight bytes out). pipe_create is files/pipe_alloc.c's (trusted),
fd_install and fd_close files/fd.c's (emitted from files/fd.lean),
file_put files/vnode.c's (emitted).

## The model

Each primitive is a `call` whose text is printed and whose body the
proof runs (model/Seq.lean). A body reads the primitive's answer from
a word of its own that the program never writes, and the theorems are
stated for every memory, so they hold whatever each primitive
answers:

* `fd_table()`: the word `atab`, NULL or a table.
* `pipe2_flags_ok(flags)`: `aflg` at `flags`, zero or not.
* `pipe_create(...)`: `amk` at `flags`, the result; `ard` and `awr`,
  the two files. When the result is no error the two are made, each
  with one reference for the caller (files/pipe.h); the ghost `made`
  records it.
* the first install, of `rd`: `ainsR`, the descriptor or an error;
  with a descriptor the slot holds rd's reference (ghost `insRd`).
  The second, of `wr`: `ainsW`, likewise (`insWr`).
* `fd_close(t, a)`: the slot the first install answered is emptied
  and the reference it held, rd's, dropped (ghosts `clsRd`, and
  `clsfd` the descriptor closed).
* `file_put(rd)`, `file_put(wr)`: the ghosts `putRd`, `putWr`.
* `pipe2_store_fds(a, b)`: the ghosts `sto`, `stoA`, `stoB`.

## What is proved

From every memory and from locals with the ghosts at zero, the call
runs, in at most `shape.size` instructions, to (`shape_tr`, the
structure `Post`):

* the result on each of the six ways out: ERR(EPERM) with no table,
  ERR(EINVAL) for a flag refused, each with nothing made;
  pipe_create's error, nothing made; the first install's error, both
  files put once and no slot taken; the second install's error, rd's
  slot (the descriptor the first install answered) closed once and
  rd not put otherwise, wr put once and no slot of its; 0 with both
  files the slots', nothing put or closed, and the two descriptors
  the installs answered stored;
* the references: of each file made, it is a slot's at the end or
  its reference is dropped, exactly once, on every run
  (`(insRd - clsRd) + (clsRd + putRd) = made`, `insWr + putWr =
  made`, with `clsRd ≤ insRd`: a close only of the slot rd was put
  into); `made` is one exactly when pipe_create answered no error;
  the store only on success;
* memory is as it was: the program stores nothing.

The calls the text makes are those, in that order, and no other
(`calls_eq`).

As c1's, this is the balance on the program's own runs. The link to
files/fd.lean's invariant (open_file_count, a slot's reference and a
CPU's held one) and to files/pipe.lean's (the ends' counts) is the
larger model's (grain c10's kind) and is not claimed.

## What is assumed beyond the model

The primitives' contracts (fdtab_prims.h and pipe2call_prims.h;
calls.c, trusted), and
pipe_create's (files/pipe.h; pipe_alloc.c, trusted): no error answers
two distinct files with one reference each, an error makes nothing.
fd_close(t, a) drops rd's reference only if slot `a` still holds rd
when it runs: the table is the group's, and another thread of the
group may close `a` (dropping rd's reference itself) and install
another file there between the two installs; the undo then closes
that file. The balance of rd holds either way (its reference is
dropped once, by one close or the other); the other file's is the
other thread's business. Linux reserves both descriptors before it
installs either and never undoes; this is the hand-written C's
behaviour, emitted as it was (PLAN.md, c8). The arguments are
uint64_t in C and naturals here; no arithmetic is done on them.
-/

set_option warningAsError true

namespace Files.Pipe2Call
open Model Model.Seq

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0
def one (x : String) : Stmt := .ghost (.assign x (.add (v x) (.lit 1)))

def B : Bounds := fun _ _ => none

/-- syscall.h's ERR_FIRST: a result at or above it is an error. -/
def errFirst : Nat := 2 ^ 64 - 4095
def ePerm : Nat := 2 ^ 64 - 1
def eInval : Nat := 2 ^ 64 - 22

def EF : Expr := .sym "ERR_FIRST" errFirst

/-- `x` is no error: syscall.h's `!IS_ERR(x)`. -/
def okC (x : String) : Cond := .lt (v x) EF

/-! ## The calls' texts -/

def filesCall : String := "t = fd_table()"
def flagsCall : String := "ok = pipe2_flags_ok(flags)"
def createCall : String := "r = pipe_create(flags & O_NONBLOCK, &rd, &wr)"
def insRdCall : String := "a = fd_install(t, rd, (flags & O_CLOEXEC) != 0, 0)"
def insWrCall : String := "b = fd_install(t, wr, (flags & O_CLOEXEC) != 0, 0)"
def storeCall : String := "pipe2_store_fds(a, b)"
def closeCall : String := "fd_close(t, a)"
def putRdCall : String := "file_put(rd)"
def putWrCall : String := "file_put(wr)"

/-! ## The primitives' bodies, as the proof runs them -/

def filesBody : Stmt := .load "t" (Ref.scalar "atab")
def flagsBody : Stmt := .load "ok" (Ref.at "aflg" (v "flags"))
def createBody : Stmt :=
  .seq (.load "r" (Ref.at "amk" (v "flags")))
    (.seq (.load "rd" (Ref.scalar "ard"))
      (.seq (.load "wr" (Ref.scalar "awr"))
        (.ghost (.ite (okC "r") (.assign "made" (.lit 1)) .skip))))
def insRdBody : Stmt :=
  .seq (.load "a" (Ref.scalar "ainsR")) (.ite (okC "a") (one "insRd") .skip)
def insWrBody : Stmt :=
  .seq (.load "b" (Ref.scalar "ainsW")) (.ite (okC "b") (one "insWr") .skip)
def storeBody : Stmt :=
  .ghost (.seq (.assign "sto" (.add (v "sto") (.lit 1)))
    (.seq (.assign "stoA" (v "a")) (.assign "stoB" (v "b"))))
def closeBody : Stmt := .seq (one "clsRd") (.ghost (.assign "clsfd" (v "a")))

/-! ## The program -/

/-- After both files are made: install each, undo on failure. -/
def installs : Stmt :=
  .seq (.call insRdCall insRdBody)
    (.ite (okC "a")
      (.seq (.call insWrCall insWrBody)
        (.ite (okC "b")
          (.seq (.call storeCall storeBody) (.assign "r" (.lit 0)))
          (.seq (.call closeCall closeBody)
            (.seq (.call putWrCall (one "putWr")) (.assign "r" (v "b"))))))
      (.seq (.call putRdCall (one "putRd"))
        (.seq (.call putWrCall (one "putWr")) (.assign "r" (v "a")))))

def shape : Stmt :=
  .seq (.call filesCall filesBody)
    (.ite (.eq (v "t") NONE) (.assign "r" (.sym "ERR(EPERM)" ePerm))
      (.seq (.call flagsCall flagsBody)
        (.ite (.eq (v "ok") (.lit 0)) (.assign "r" (.sym "ERR(EINVAL)" eInval))
          (.seq (.call createCall createBody)
            (.ite (okC "r") installs .skip)))))

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "made" = 0 ∧ l "insRd" = 0 ∧ l "insWr" = 0 ∧ l "clsRd" = 0 ∧ l "putRd" = 0 ∧
    l "putWr" = 0 ∧ l "sto" = 0

/-- Both files were made: a table, the flags accepted, no error from
pipe_create. -/
def Made (g0 : Store) (l0 : Loc) : Prop :=
  g0 "atab" 0 ≠ 0 ∧ g0 "aflg" (l0 "flags") ≠ 0 ∧ g0 "amk" (l0 "flags") < errFirst

instance (g0 : Store) (l0 : Loc) : Decidable (Made g0 l0) := by
  unfold Made; infer_instance

/-- What a run from memory `g0` and locals `l0` ends in. -/
structure Post (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- No table: EPERM, nothing made. -/
  noTable : g0 "atab" 0 = 0 → l "r" = ePerm ∧ l "made" = 0
  /-- A flag refused: EINVAL, nothing made. -/
  badFlags : g0 "atab" 0 ≠ 0 → g0 "aflg" (l0 "flags") = 0 → l "r" = eInval ∧ l "made" = 0
  /-- pipe_create's error, nothing made. -/
  noPipe : g0 "atab" 0 ≠ 0 → g0 "aflg" (l0 "flags") ≠ 0 → ¬ g0 "amk" (l0 "flags") < errFirst →
    l "r" = g0 "amk" (l0 "flags") ∧ l "made" = 0
  /-- The first install's error: both put, no slot taken. -/
  firstFails : Made g0 l0 → ¬ g0 "ainsR" 0 < errFirst →
    l "r" = g0 "ainsR" 0 ∧ l "insRd" = 0 ∧ l "insWr" = 0 ∧ l "clsRd" = 0 ∧
      l "putRd" = 1 ∧ l "putWr" = 1
  /-- The second install's error: rd's slot closed again, wr put. -/
  secondFails : Made g0 l0 → g0 "ainsR" 0 < errFirst → ¬ g0 "ainsW" 0 < errFirst →
    l "r" = g0 "ainsW" 0 ∧ l "insRd" = 1 ∧ l "clsRd" = 1 ∧ l "clsfd" = g0 "ainsR" 0 ∧
      l "putRd" = 0 ∧ l "insWr" = 0 ∧ l "putWr" = 1
  /-- Success: both the slots', the two descriptors stored. -/
  success : Made g0 l0 → g0 "ainsR" 0 < errFirst → g0 "ainsW" 0 < errFirst →
    l "r" = 0 ∧ l "insRd" = 1 ∧ l "insWr" = 1 ∧ l "clsRd" = 0 ∧ l "putRd" = 0 ∧
      l "putWr" = 0 ∧ l "stoA" = g0 "ainsR" 0 ∧ l "stoB" = g0 "ainsW" 0
  /-- The files were made exactly when pipe_create answered no error. -/
  made : l "made" = if Made g0 l0 then 1 else 0
  /-- The read end: a slot's at the end, or dropped (by the close or a
  put), exactly once of each file made. -/
  rdOnce : (l "insRd" - l "clsRd") + (l "clsRd" + l "putRd") = l "made"
  /-- A close only of the slot rd went into. -/
  clsLe : l "clsRd" ≤ l "insRd"
  /-- The write end: a slot's at the end, or put, exactly once. -/
  wrOnce : l "insWr" + l "putWr" = l "made"
  /-- The descriptors stored exactly on success. -/
  stored : l "sto" = if Made g0 l0 ∧ g0 "ainsR" 0 < errFirst ∧ g0 "ainsW" 0 < errFirst
    then 1 else 0

variable {id : Nat}

theorem shape_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id shape.size (fun g l => g = g0 ∧ l = l0) shape (Post g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hm, hir, hiw, hc, hpr, hpw, hs⟩ := h0
    simp only [shape, installs, filesBody, flagsBody, createBody, insRdBody, insWrBody,
      storeBody, closeBody, one, okC, EF, wp, v, NONE, Ref.at, Ref.scalar, Ref.eval,
      Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq, ite_true, ite_false, true_and]
    by_cases ht : g "atab" 0 = 0 <;>
    by_cases hf : g "aflg" (l "flags") = 0 <;>
    by_cases hk : g "amk" (l "flags") < errFirst <;>
    by_cases ha : g "ainsR" 0 < errFirst <;>
    by_cases hb : g "ainsW" 0 < errFirst <;>
    simp [ht, hf, hk, ha, hb, hir, hiw, hc, hpr, hpw, hs] <;>
    constructor <;> simp [Made, ht, hf, hk, ha, hb, hm, hir, hiw, hc, hpr, hpw, hs])

/-- The calls a statement's text makes, in order (a call's body is
the model of its callee and is not the caller's text). -/
def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The calls the text makes, as the C has them, and no other. -/
theorem calls_eq :
    callTexts shape = ["t = fd_table()", "ok = pipe2_flags_ok(flags)",
      "r = pipe_create(flags & O_NONBLOCK, &rd, &wr)",
      "a = fd_install(t, rd, (flags & O_CLOEXEC) != 0, 0)",
      "b = fd_install(t, wr, (flags & O_CLOEXEC) != 0, 0)", "pipe2_store_fds(a, b)",
      "fd_close(t, a)", "file_put(wr)", "file_put(rd)", "file_put(wr)"] := by
  decide

/-- info: 'Files.Pipe2Call.shape_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shape_tr

/-- info: 'Files.Pipe2Call.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.Pipe2Call
