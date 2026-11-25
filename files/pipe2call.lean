-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# files/pipe2call.lean

sys_pipe2 and the two ends of it the dispatcher calls after its
copy-out (PLAN.md, F1b's g9; grain c8, by imitation of
files/fdcall.lean and files/vncall.lean; grain c13, the descriptors
reserved before they are installed), emitted as files/pipe2call.c by
pipe2call_gen.lean:

    uint64_t sys_pipe2(uint64_t flags)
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
                    a = fd_reserve(t, 0);         -- a slot, naming no file yet
                    if (a < ERR_FIRST) {
                        b = fd_reserve(t, 0);
                        if (b < ERR_FIRST) {
                            pipe2_keep(t, a, b, rd, wr, (flags & O_CLOEXEC) != 0);
                            r = 0;                -- the two numbers are in the scratch area
                        } else {
                            fd_unreserve(t, a);
                            file_put(rd);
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

    void sys_pipe2_commit(void)                   -- the copy-out succeeded
        pipe2_kept(&t, &a, &b, &rd, &wr, &cx);
        fd_commit(t, a, rd, cx != 0);
        fd_commit(t, b, wr, cx != 0);

    uint64_t sys_pipe2_abort(void)                -- the copy-out faulted
        pipe2_kept(&t, &a, &b, &rd, &wr, &cx);
        fd_unreserve(t, a);
        fd_unreserve(t, b);
        file_put(rd);
        file_put(wr);
        r = ERR(EFAULT);
        return r;

The dispatcher (syscall/dispatch.lean, `outThen`) calls sys_pipe2,
and when it answers no error copies the eight bytes of the two
numbers out of the scratch area and then calls exactly one of the
other two: sys_pipe2_commit when the copy moved every byte,
sys_pipe2_abort when it faulted. So the two descriptors are reserved
(taken, naming no file: files/fdg.lean, `reserve`) before the pipe's
files are installed, the numbers reach the program before either
names a file, and a fault leaves no descriptor: this is Linux's
do_pipe2 (get_unused_fd_flags twice, copy_to_user, then fd_install
twice, or fput and put_unused_fd twice and EFAULT). Nothing is undone
by descriptor number: a slot given back is one this thread reserved
and no other thread can have touched (files/fdg.lean's invariant,
`rcount`, `rempty`; a dup2 onto it is EBUSY and a close of it EBADF
meanwhile).

`r < ERR_FIRST` is syscall.h's `!IS_ERR(r)`. The errnos and their
order are the hand-written C's and Linux's: EPERM with no table and
EINVAL for another flag, both before anything is made; pipe_create's
error with nothing made; then EMFILE from either reserve, with the
files put and the first slot given back; EFAULT from the copy.
`fd_table` is calls.c's `files()` (files/fdtab_prims.h, grain c3's),
`pipe2_flags_ok` calls.c's flag test; `pipe2_keep` stores the two
numbers as Linux's two ints, the read end first, at the start of the
thread's scratch area (the dispatcher copies those eight bytes out)
and, after them, what the call's second half needs (the table, the
two numbers, the two files, the close-on-exec bit); `pipe2_kept`
reads those back. pipe_create is files/pipe_alloc.c's (trusted);
fd_reserve, fd_commit and fd_unreserve are files/fd.c's (emitted from
files/fdg.lean); file_put is files/vnode.c's (emitted).

## The model

Each primitive is a `call` whose text is printed and whose body the
proof runs (model/Seq.lean). A body reads the primitive's answer from
a word of its own that the program never writes, and the theorems are
stated for every memory, so they hold whatever each primitive
answers:

* `fd_table()`: the word `atab`, NULL or a table.
* `pipe2_flags_ok(flags)`: `aflg` at `flags`, zero or not.
* `pipe_create(...)`: `amk`, the result; `ard` and `awr`,
  the two files. When the result is no error the two are made, each
  with one reference for the caller (files/pipe.h); the ghost `made`
  records it.
* the first reserve: `arsA`, the slot or an error; with a slot the
  ghost `rsA` counts the reservation. The second: `arsB`, `rsB`.
* `pipe2_keep(...)`: the locals `kT`, `kA`, `kB`, `kRd`, `kWr` take
  the table, the two slots and the two files (the scratch area, which
  only this thread reads or writes and nothing touches between the
  two halves of the call); `pipe2_kept(...)` assigns them back. The
  close-on-exec bit travels the same way and is not modelled: it is
  an argument of fd_commit that no count reads.
* the dispatcher's copy: `acopy`, the bytes left, zero or not.
* `fd_commit(t, a, rd, ..)`: the ghosts `cmA` (count), `cmAfd`,
  `cmAf` (the slot and the file committed); `fd_commit(t, b, wr, ..)`:
  `cmB`, `cmBfd`, `cmBf`.
* `fd_unreserve(t, a)`: `unA`, `unAfd`; `fd_unreserve(t, b)`: `unB`,
  `unBfd`.
* `file_put(rd)`, `file_put(wr)`: the ghosts `putRd`, `putWr`.

The three functions are three statements (`make`, `commit`, `abort`),
each emitted as its own C function. The theorem is about the sequence
the dispatcher runs (`whole`): `make`, then, when it answered no
error, the copy and one of the other two by the copy's answer. That
the dispatcher's text is this sequence is dispatch.lean's `outThen`
(its call texts are in its `calls_eq`).

## What is proved

From every memory and from locals with the ghosts at zero, the
sequence runs, in at most `whole.size` instructions, to (`whole_tr`,
the structure `Post`):

* the result on each of the seven ways out: ERR(EPERM) with no
  table, ERR(EINVAL) for a flag refused, pipe_create's error, each
  with nothing made and nothing reserved; the first reserve's error,
  both files put once and no slot held; the second reserve's error,
  the first slot given back once, both files put once; ERR(EFAULT)
  when the copy faulted, both slots given back once and both files
  put once, nothing committed; 0 with the two slots the reserves
  answered committed, the read end to the first and the write end to
  the second, nothing put or given back, and the two numbers kept
  for the copy the two the reserves answered;
* the slots: each slot reserved is committed or given back, exactly
  once, and it is that slot (`rsA = cmA + unA`, `rsB = cmB + unB`,
  `cmAfd`, `unAfd`, `cmBfd`, `unBfd`);
* the references: of each file made, it is committed to a slot or
  put, exactly once, on every run (`cmA + putRd = made`, `cmB +
  putWr = made`, the file committed to the first slot the read end
  and to the second the write end);
* nothing is committed unless the copy moved every byte (`cmA`,
  `cmB` are one exactly on success): a faulting copy-out leaves no
  descriptor installed;
* memory is as it was: the program stores nothing.

The calls each function's text makes are those above, in that order,
and no other (`calls_eq`).

As c1's, this is the balance on the program's own runs. The link to
files/fdg.lean's invariant (open_file_count, a slot's reference and a
CPU's held one; `rcount`, a reserved slot and the CPU that holds it)
and to files/pipe.lean's (the ends' counts) is the larger model's
(grain c10) and is not claimed.

## What is assumed beyond the model

The primitives' contracts (fdtab_prims.h and pipe2call_prims.h;
calls.c, trusted): `pipe2_kept` answers what the same thread's last
`pipe2_keep` stored, and the dispatcher calls one of the two second
halves only after a sys_pipe2 that answered 0, with nothing but its
copy in between (dispatch.lean's text). pipe_create's (files/pipe.h;
pipe_alloc.c, trusted): no error answers two distinct files with one
reference each, an error makes nothing. fd.h's: fd_reserve answers a
slot that is the caller's until it commits or gives it back;
fd_commit and fd_unreserve are called only on such a slot, which the
theorem's `cmAfd`, `unAfd`, `cmBfd`, `unBfd` say of this text. The
arguments are uint64_t in C and naturals here; no arithmetic is done
on them.

What changed against grain c8's text, and why (PLAN.md, c13): that
text installed each file as it went, undid the first install by
closing its descriptor number when the second failed (another thread
of the group could have closed and reused the number in between, and
the undo then closed that thread's file), and left both descriptors
installed when the dispatcher's copy faulted.
-/

set_option warningAsError true
-- One closer serves the seven ways out, each with its own facts in
-- scope (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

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
def eFault : Nat := 2 ^ 64 - 14

def EF : Expr := .sym "ERR_FIRST" errFirst

/-- `x` is no error: syscall.h's `!IS_ERR(x)`. -/
def okC (x : String) : Cond := .lt (v x) EF

/-! ## The calls' texts -/

def filesCall : String := "t = fd_table()"
def flagsCall : String := "ok = pipe2_flags_ok(flags)"
def createCall : String := "r = pipe_create(flags & O_NONBLOCK, &rd, &wr)"
def rsACall : String := "a = fd_reserve(t, 0)"
def rsBCall : String := "b = fd_reserve(t, 0)"
def keepCall : String := "pipe2_keep(t, a, b, rd, wr, (flags & O_CLOEXEC) != 0)"
def keptCall : String := "pipe2_kept(&t, &a, &b, &rd, &wr, &cx)"
def cmACall : String := "fd_commit(t, a, rd, cx != 0)"
def cmBCall : String := "fd_commit(t, b, wr, cx != 0)"
def unACall : String := "fd_unreserve(t, a)"
def unBCall : String := "fd_unreserve(t, b)"
def putRdCall : String := "file_put(rd)"
def putWrCall : String := "file_put(wr)"
/-- The dispatcher's copy, between the two halves (not this module's
text: syscall/dispatch.lean's). -/
def copyCall : String := "left = copy_out_scratch(q, 8)"

/-! ## The primitives' bodies, as the proof runs them -/

def filesBody : Stmt := .load "t" (Ref.scalar "atab")
def flagsBody : Stmt := .load "ok" (Ref.at "aflg" (v "flags"))
def createBody : Stmt :=
  .seq (.load "r" (Ref.scalar "amk"))
    (.seq (.load "rd" (Ref.scalar "ard"))
      (.seq (.load "wr" (Ref.scalar "awr"))
        (.ghost (.ite (okC "r") (.assign "made" (.lit 1)) .skip))))
def rsABody : Stmt :=
  .seq (.load "a" (Ref.scalar "arsA")) (.ite (okC "a") (one "rsA") .skip)
def rsBBody : Stmt :=
  .seq (.load "b" (Ref.scalar "arsB")) (.ite (okC "b") (one "rsB") .skip)
def keepBody : Stmt :=
  .seq (.assign "kT" (v "t")) (.seq (.assign "kA" (v "a")) (.seq (.assign "kB" (v "b"))
    (.seq (.assign "kRd" (v "rd")) (.assign "kWr" (v "wr")))))
def keptBody : Stmt :=
  .seq (.assign "t" (v "kT")) (.seq (.assign "a" (v "kA")) (.seq (.assign "b" (v "kB"))
    (.seq (.assign "rd" (v "kRd")) (.assign "wr" (v "kWr")))))
def cmABody : Stmt :=
  .seq (one "cmA") (.ghost (.seq (.assign "cmAfd" (v "a")) (.assign "cmAf" (v "rd"))))
def cmBBody : Stmt :=
  .seq (one "cmB") (.ghost (.seq (.assign "cmBfd" (v "b")) (.assign "cmBf" (v "wr"))))
def unABody : Stmt := .seq (one "unA") (.ghost (.assign "unAfd" (v "a")))
def unBBody : Stmt := .seq (one "unB") (.ghost (.assign "unBfd" (v "b")))
def copyBody : Stmt := .load "left" (Ref.scalar "acopy")

/-! ## The program -/

/-- After both files are made: reserve the two slots and keep what
the second half needs, or put the files. -/
def reserves : Stmt :=
  .seq (.call rsACall rsABody)
    (.ite (okC "a")
      (.seq (.call rsBCall rsBBody)
        (.ite (okC "b")
          (.seq (.call keepCall keepBody) (.assign "r" (.lit 0)))
          (.seq (.call unACall unABody)
            (.seq (.call putRdCall (one "putRd"))
              (.seq (.call putWrCall (one "putWr")) (.assign "r" (v "b")))))))
      (.seq (.call putRdCall (one "putRd"))
        (.seq (.call putWrCall (one "putWr")) (.assign "r" (v "a")))))

/-- `sys_pipe2(flags)`. -/
def make : Stmt :=
  .seq (.call filesCall filesBody)
    (.ite (.eq (v "t") NONE) (.assign "r" (.sym "ERR(EPERM)" ePerm))
      (.seq (.call flagsCall flagsBody)
        (.ite (.eq (v "ok") (.lit 0)) (.assign "r" (.sym "ERR(EINVAL)" eInval))
          (.seq (.call createCall createBody)
            (.ite (okC "r") reserves .skip)))))

/-- `sys_pipe2_commit()`: the copy-out succeeded. -/
def commit : Stmt :=
  .seq (.call keptCall keptBody) (.seq (.call cmACall cmABody) (.call cmBCall cmBBody))

/-- `sys_pipe2_abort()`: the copy-out faulted. -/
def abort : Stmt :=
  .seq (.call keptCall keptBody)
    (.seq (.call unACall unABody)
      (.seq (.call unBCall unBBody)
        (.seq (.call putRdCall (one "putRd"))
          (.seq (.call putWrCall (one "putWr")) (.assign "r" (.sym "ERR(EFAULT)" eFault))))))

/-- What the dispatcher runs: the call, and when it answered no error
the copy and one of the two second halves by the copy's answer. -/
def whole : Stmt :=
  .seq make
    (.ite (okC "r")
      (.seq (.call copyCall copyBody) (.ite (.ne (v "left") (.lit 0)) abort commit))
      .skip)

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "made" = 0 ∧ l "rsA" = 0 ∧ l "rsB" = 0 ∧ l "cmA" = 0 ∧ l "cmB" = 0 ∧ l "unA" = 0 ∧
    l "unB" = 0 ∧ l "putRd" = 0 ∧ l "putWr" = 0

/-- Both files were made: a table, the flags accepted, no error from
pipe_create. -/
def Made (g0 : Store) (l0 : Loc) : Prop :=
  g0 "atab" 0 ≠ 0 ∧ g0 "aflg" (l0 "flags") ≠ 0 ∧ g0 "amk" 0 < errFirst

instance (g0 : Store) (l0 : Loc) : Decidable (Made g0 l0) := by
  unfold Made; infer_instance

/-- Both slots were reserved. -/
def Both (g0 : Store) (l0 : Loc) : Prop :=
  Made g0 l0 ∧ g0 "arsA" 0 < errFirst ∧ g0 "arsB" 0 < errFirst

instance (g0 : Store) (l0 : Loc) : Decidable (Both g0 l0) := by
  unfold Both; infer_instance

/-- What a run from memory `g0` and locals `l0` ends in. -/
structure Post (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  /-- No table: EPERM, nothing made or reserved. -/
  noTable : g0 "atab" 0 = 0 → l "r" = ePerm ∧ l "made" = 0 ∧ l "rsA" = 0 ∧ l "rsB" = 0
  /-- A flag refused: EINVAL, nothing made or reserved. -/
  badFlags : g0 "atab" 0 ≠ 0 → g0 "aflg" (l0 "flags") = 0 →
    l "r" = eInval ∧ l "made" = 0 ∧ l "rsA" = 0 ∧ l "rsB" = 0
  /-- pipe_create's error, nothing made or reserved. -/
  noPipe : g0 "atab" 0 ≠ 0 → g0 "aflg" (l0 "flags") ≠ 0 → ¬ g0 "amk" 0 < errFirst →
    l "r" = g0 "amk" 0 ∧ l "made" = 0 ∧ l "rsA" = 0 ∧ l "rsB" = 0
  /-- The first reserve's error: both put, no slot held. -/
  firstFails : Made g0 l0 → ¬ g0 "arsA" 0 < errFirst →
    l "r" = g0 "arsA" 0 ∧ l "rsA" = 0 ∧ l "rsB" = 0 ∧ l "putRd" = 1 ∧ l "putWr" = 1
  /-- The second reserve's error: the first slot given back, both put. -/
  secondFails : Made g0 l0 → g0 "arsA" 0 < errFirst → ¬ g0 "arsB" 0 < errFirst →
    l "r" = g0 "arsB" 0 ∧ l "rsA" = 1 ∧ l "unA" = 1 ∧ l "unAfd" = g0 "arsA" 0 ∧ l "rsB" = 0 ∧
      l "putRd" = 1 ∧ l "putWr" = 1
  /-- The copy faulted: EFAULT, both slots given back, both files put,
  nothing committed. -/
  copyFaults : Both g0 l0 → g0 "acopy" 0 ≠ 0 →
    l "r" = eFault ∧ l "unA" = 1 ∧ l "unAfd" = g0 "arsA" 0 ∧ l "unB" = 1 ∧
      l "unBfd" = g0 "arsB" 0 ∧ l "putRd" = 1 ∧ l "putWr" = 1 ∧ l "cmA" = 0 ∧ l "cmB" = 0
  /-- Success: the two slots reserved committed, the read end to the
  first and the write end to the second; nothing put or given back. -/
  success : Both g0 l0 → g0 "acopy" 0 = 0 →
    l "r" = 0 ∧ l "cmA" = 1 ∧ l "cmAfd" = g0 "arsA" 0 ∧ l "cmAf" = g0 "ard" 0 ∧
      l "cmB" = 1 ∧ l "cmBfd" = g0 "arsB" 0 ∧ l "cmBf" = g0 "awr" 0 ∧
      l "unA" = 0 ∧ l "unB" = 0 ∧ l "putRd" = 0 ∧ l "putWr" = 0
  /-- The numbers kept for the copy are the two the reserves answered. -/
  kept : Both g0 l0 → l "kA" = g0 "arsA" 0 ∧ l "kB" = g0 "arsB" 0
  /-- The files were made exactly when pipe_create answered no error. -/
  made : l "made" = if Made g0 l0 then 1 else 0
  /-- Each slot reserved is committed or given back, exactly once. -/
  slotA : l "rsA" = l "cmA" + l "unA"
  slotB : l "rsB" = l "cmB" + l "unB"
  /-- Each file made is committed to a slot or put, exactly once. -/
  rdOnce : l "cmA" + l "putRd" = l "made"
  wrOnce : l "cmB" + l "putWr" = l "made"
  /-- Committed exactly on success: a faulting copy leaves nothing. -/
  committed : l "cmA" = (if Both g0 l0 ∧ g0 "acopy" 0 = 0 then 1 else 0) ∧ l "cmB" = l "cmA"

variable {id : Nat}

/-- One way out: the run opened with that way's facts, each clause of
`Post` closed with them. -/
local macro "fin" : tactic => `(tactic| (simp [*] <;> constructor <;> simp [Made, Both, *]))

theorem whole_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id whole.size (fun g l => g = g0 ∧ l = l0) whole (Post g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hm, hra, hrb, hca, hcb, hua, hub, hpr, hpw⟩ := h0
    have e1 : ¬ ePerm < errFirst := by unfold ePerm errFirst; omega
    have e2 : ¬ eInval < errFirst := by unfold eInval errFirst; omega
    have e3 : 0 < errFirst := by unfold errFirst; omega
    simp only [whole, make, commit, abort, reserves, filesBody, flagsBody, createBody, rsABody,
      rsBBody, keepBody, keptBody, cmABody, cmBBody, unABody, unBBody, copyBody, one, okC, EF,
      wp, v, NONE, Ref.at, Ref.scalar, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply,
      String.reduceEq, ite_true, ite_false, true_and]
    by_cases ht : g "atab" 0 = 0
    · fin
    by_cases hf : g "aflg" (l "flags") = 0
    · fin
    by_cases hk : g "amk" 0 < errFirst
    case neg => fin
    by_cases ha : g "arsA" 0 < errFirst
    case neg => fin
    by_cases hb : g "arsB" 0 < errFirst
    case neg => fin
    by_cases hc : g "acopy" 0 = 0
    · fin
    · fin)

/-- The calls a statement's text makes, in order (a call's body is
the model of its callee and is not the caller's text). -/
def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The calls the three texts make, as the C has them, and no other. -/
theorem calls_eq :
    callTexts make = ["t = fd_table()", "ok = pipe2_flags_ok(flags)",
      "r = pipe_create(flags & O_NONBLOCK, &rd, &wr)", "a = fd_reserve(t, 0)",
      "b = fd_reserve(t, 0)", "pipe2_keep(t, a, b, rd, wr, (flags & O_CLOEXEC) != 0)",
      "fd_unreserve(t, a)", "file_put(rd)", "file_put(wr)", "file_put(rd)", "file_put(wr)"] ∧
    callTexts commit = ["pipe2_kept(&t, &a, &b, &rd, &wr, &cx)", "fd_commit(t, a, rd, cx != 0)",
      "fd_commit(t, b, wr, cx != 0)"] ∧
    callTexts abort = ["pipe2_kept(&t, &a, &b, &rd, &wr, &cx)", "fd_unreserve(t, a)",
      "fd_unreserve(t, b)", "file_put(rd)", "file_put(wr)"] := by
  decide

/-- info: 'Files.Pipe2Call.whole_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms whole_tr

/-- info: 'Files.Pipe2Call.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.Pipe2Call
