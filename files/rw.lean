-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# files/rw.lean

The file layer's copies between user memory and an open file
(files/INVARIANTS.md, "User memory"): `vfs_read_user`,
`vfs_write_user` and `vfs_getdents_user`, one chunk loop over the
calling thread's chunk buffer, written in the shared language of
`model/Lang.lean`, proved against `model/Sem.lean`, and printed to
`rw.c` by `rw_gen.lean`.

The dispatcher (syscall/dispatch.lean) checks that `[p, p + n)` lies
inside the user half and hands the whole range to one of these
three. Each moves the range in chunks of at most SYS_WRITE_MAX bytes
through the thread's chunk buffer: a read asks the file for a chunk
(`file_read_chunk`, which fills the buffer from the file's `read`
operation and reports the count delivered, at most the chunk asked
for, or an error) and copies it out at `p + i`; a write copies a
chunk in at `p + i` and hands it to the file (`file_write_chunk`, the
count accepted or an error); getdents64 is a read whose chunk is
whole directory records (`file_getdents_chunk`). The loop ends at the
range's end, at a short chunk (end of file, a line of a terminal, a
pipe with no more to give), at a fault, or at the file's error; the
result is the count moved, or, when nothing was, the error.

What is proved (`copy_within`): at each call of a copy primitive,
in every reachable state of any number of CPUs under any `n`, the
chunk lies inside `[0, n)` relative to `p` and is at most
SYS_WRITE_MAX long: `i + got ≤ n` at the copy out, `i + k ≤ n` at
the copy in, with `got ≤ 256` and `k ≤ 256`. With the dispatcher's
`p + n ≤ USER_TOP` at its call (dispatch.lean's `read_checked` and
`write_checked`), every byte the file layer touches in user memory
is inside the user half and inside the range the program named,
which is what makes the file layer's implementations (a
filesystem's `read`, a device's, a pipe's) free of user memory
altogether: they see the chunk buffer and nothing else.

What is assumed beyond the model, stated once here:

* `file_read_chunk`, `file_write_chunk` and `file_getdents_chunk`
  deliver at most the `k` bytes asked for: the model draws `got`
  below `k + 1`, and the C checks the implementation's answer
  against the contract and panics on a violation
  (files/vfs.c; files/INVARIANTS.md, "file_ops"). Their error is a
  second result, `err`, zero or an error value; the model sees it
  as zero or not.
* The copy primitives (`vfs_copy_out_chunk`, `vfs_copy_in_chunk`)
  move through the HAL's user-access sites with the chunk buffer as
  the kernel side and return the count they could not copy, zero on
  success; the model sees zero or not (`left`).
* The arguments are natural numbers; in C they are uint64_t and the
  dispatcher has established `n ≤ USER_TOP` and `p + n ≤ USER_TOP`,
  so `n - i` with `i < n` and `p + i` do not wrap.
* The program has no shared memory: the chunk buffer is the calling
  thread's own (threads/thread.h) and the file is reached through
  the primitives, so the program is store-free (`prog_storeFree`)
  and the theorem holds under x86-TSO as under SC
  (`copy_within_tso`, by `Model.ReachT_storeFree`).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.RW
open Model

/-! ## The program -/

/-- `SYS_WRITE_MAX`: the chunk buffer's size and the most bytes one
copy moves. -/
def chunkMax : Expr := .sym "SYS_WRITE_MAX" 256
def efault : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)

/-- The texts of the calls. The chunk calls leave `got` (at most
`k`) and `err` (zero, or the error); the copies leave `left`. -/
def readChunkCall : String := "got = file_read_chunk(f, k, &err)"
def writeChunkCall : String := "got = file_write_chunk(f, k, &err)"
def getdentsChunkCall : String := "got = file_getdents_chunk(f, k, &err)"
def copyOutCall : String := "left = vfs_copy_out_chunk(p + i, got)"
def copyInCall : String := "left = vfs_copy_in_chunk(p + i, k)"

/-- A chunk call's results: a count up to `k` and an error flag. -/
def chunkResult : Stmt :=
  .seq (.choose "got" (.add (.var "k") (.lit 1))) (.choose "err" (.lit 2))
/-- A copy's result: the count left, zero or not. -/
def flag (x : String) : Stmt := .choose x (.lit 2)

/-- Cut the next chunk: `k = min(n - i, SYS_WRITE_MAX)`. -/
def cut : Stmt :=
  .seq (.assign "k" (.sub (.var "n") (.var "i")))
       (.ite (.lt chunkMax (.var "k")) (.assign "k" chunkMax) .skip)

/-- Stop with an error: `more = 0`, `ret = e`. -/
def stop (e : Expr) : Stmt := .seq (.assign "more" (.lit 0)) (.assign "ret" e)

/-- After a chunk of `got` bytes moved: advance, and stop at a short
chunk. -/
def advance : Stmt :=
  .seq (.assign "i" (.add (.var "i") (.var "got")))
       (.ite (.lt (.var "got") (.var "k")) (.assign "more" (.lit 0)) .skip)

/-- The result: the count moved, or the error when nothing moved. -/
def result : Stmt :=
  .ite (.or (.eq (.var "ret") (.lit 0)) (.ne (.var "i") (.lit 0))) (.assign "ret" (.var "i")) .skip

/-- The read loop over a chunk call: ask the file for a chunk, copy
it out, until `n` bytes, a short chunk, a fault or an error. -/
def readLoop (chunk : String) : Stmt :=
  .block (
  .seq (.assign "i" (.lit 0))
  (.seq (.assign "more" (.lit 1))
  (.seq (.assign "ret" (.lit 0))
  (.seq (.«while» (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1)))
     (.seq cut
     (.seq (.call chunk chunkResult)
     (.ite (.ne (.var "err") (.lit 0))
        (stop (.var "err"))
        (.ite (.eq (.var "got") (.lit 0))
           (.assign "more" (.lit 0))
           (.seq (.call copyOutCall (flag "left"))
              (.ite (.ne (.var "left") (.lit 0)) (stop efault) advance)))))))
  result))))

/-- The write loop: copy a chunk in, hand it to the file, until `n`
bytes, a short chunk, a fault or an error. -/
def writeLoop : Stmt :=
  .block (
  .seq (.assign "i" (.lit 0))
  (.seq (.assign "more" (.lit 1))
  (.seq (.assign "ret" (.lit 0))
  (.seq (.«while» (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1)))
     (.seq cut
     (.seq (.call copyInCall (flag "left"))
     (.ite (.ne (.var "left") (.lit 0))
        (stop efault)
        (.seq (.call writeChunkCall chunkResult)
           (.ite (.ne (.var "err") (.lit 0)) (stop (.var "err")) advance))))))
  result))))

/-- The three functions' bodies. -/
def readUser : Stmt := readLoop readChunkCall
def getdentsUser : Stmt := readLoop getdentsChunkCall
def writeUser : Stmt := writeLoop

/-- What every CPU in the proof runs, forever: any `n`, then a read
and a write. The text of a chunk call is not an instruction, so
getdents compiles to the read's instructions (`getdents_eq`). -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "n" (.lit (2 ^ 64)))
    (.seq readUser writeUser))

def prog : List Instr := compile test 0

theorem getdents_eq : compile getdentsUser 0 = compile readUser 0 := by decide

set_option maxRecDepth 8000 in
theorem prog_eq : prog =
    [
      .br .tt 60,   -- 0
      .choose "n" (.lit 18446744073709551616),   -- 1
      .assign "i" (.lit 0),   -- 2
      .assign "more" (.lit 1),   -- 3
      .assign "ret" (.lit 0),   -- 4
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1))) 29,   -- 5
      .assign "k" (.sub (.var "n") (.var "i")),   -- 6
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 10,   -- 7
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 8
      .jmp 10,   -- 9
      .choose "got" (.add (.var "k") (.lit 1)),   -- 10
      .choose "err" (.lit 2),   -- 11
      .br (.ne (.var "err") (.lit 0)) 16,   -- 12
      .assign "more" (.lit 0),   -- 13
      .assign "ret" (.var "err"),   -- 14
      .jmp 28,   -- 15
      .br (.eq (.var "got") (.lit 0)) 19,   -- 16
      .assign "more" (.lit 0),   -- 17
      .jmp 28,   -- 18
      .choose "left" (.lit 2),   -- 19
      .br (.ne (.var "left") (.lit 0)) 24,   -- 20
      .assign "more" (.lit 0),   -- 21
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 22
      .jmp 28,   -- 23
      .assign "i" (.add (.var "i") (.var "got")),   -- 24
      .br (.lt (.var "got") (.var "k")) 28,   -- 25
      .assign "more" (.lit 0),   -- 26
      .jmp 28,   -- 27
      .jmp 5,   -- 28
      .br (.or (.eq (.var "ret") (.lit 0)) (.ne (.var "i") (.lit 0))) 32,   -- 29
      .assign "ret" (.var "i"),   -- 30
      .jmp 32,   -- 31
      .assign "i" (.lit 0),   -- 32
      .assign "more" (.lit 1),   -- 33
      .assign "ret" (.lit 0),   -- 34
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1))) 56,   -- 35
      .assign "k" (.sub (.var "n") (.var "i")),   -- 36
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 40,   -- 37
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 38
      .jmp 40,   -- 39
      .choose "left" (.lit 2),   -- 40
      .br (.ne (.var "left") (.lit 0)) 45,   -- 41
      .assign "more" (.lit 0),   -- 42
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 43
      .jmp 55,   -- 44
      .choose "got" (.add (.var "k") (.lit 1)),   -- 45
      .choose "err" (.lit 2),   -- 46
      .br (.ne (.var "err") (.lit 0)) 51,   -- 47
      .assign "more" (.lit 0),   -- 48
      .assign "ret" (.var "err"),   -- 49
      .jmp 55,   -- 50
      .assign "i" (.add (.var "i") (.var "got")),   -- 51
      .br (.lt (.var "got") (.var "k")) 55,   -- 52
      .assign "more" (.lit 0),   -- 53
      .jmp 55,   -- 54
      .jmp 35,   -- 55
      .br (.or (.eq (.var "ret") (.lit 0)) (.ne (.var "i") (.lit 0))) 59,   -- 56
      .assign "ret" (.var "i"),   -- 57
      .jmp 59,   -- 58
      .jmp 0   -- 59
    ] := by
  decide

/-! ## The sites

The pcs of the two copies, each the `choose` its call body compiles
to. -/

def siteCopyOut : Nat := 19      -- left = vfs_copy_out_chunk(p + i, got), the read loop's
def siteCopyIn : Nat := 40       -- left = vfs_copy_in_chunk(p + i, k), the write loop's

theorem sites_are_calls :
    prog[siteCopyOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteCopyIn]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

/-- The chunk loops' bookkeeping, by pc (prog_eq): inside a loop
`i ≤ n`; once the chunk is cut `i + k ≤ n`, and `k ≤ SYS_WRITE_MAX`
once it is capped; after the chunk call `got ≤ k`. The read loop is
pcs 5 to 28, its cut 6 to 9, its chunk call 10, its copy 19 and its
advance 24; the write loop is 35 to 55, its cut 36 to 39, its copy
40, its chunk call 45 and its advance 51. -/
def InvCpu (c : Cpu) : Prop :=
  (3 ≤ c.pc ∧ c.pc ≤ 4 → c.l "i" ≤ c.l "n") ∧
  (5 ≤ c.pc ∧ c.pc ≤ 28 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 6 → c.l "i" < c.l "n") ∧
  (c.pc = 7 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 8 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (9 ≤ c.pc ∧ c.pc ≤ 10 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (11 ≤ c.pc ∧ c.pc ≤ 24 → c.l "got" ≤ c.l "k" ∧ c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (33 ≤ c.pc ∧ c.pc ≤ 34 → c.l "i" ≤ c.l "n") ∧
  (35 ≤ c.pc ∧ c.pc ≤ 55 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 36 → c.l "i" < c.l "n") ∧
  (c.pc = 37 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 38 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (39 ≤ c.pc ∧ c.pc ≤ 45 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (46 ≤ c.pc ∧ c.pc ≤ 51 → c.l "got" ≤ c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n")

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init]

/-- A step of CPU `k` leaves every other CPU as it was. -/
theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

/-- The closer for one pc, syscall/dispatch.lean's: rewrite the step,
cut the old invariant down to the clauses holding this pc, split a
branch into its arms, cut the goal down, open the expressions and the
`upd`s, split the `if` a `choose` leaves in a local's value, and leave
the arithmetic to `omega`. -/
macro "rw_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      simp only [step, prog_eq, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self] at $hi:ident
      (try split)
        <;> (try simp only [InvCpu, siteCopyOut, siteCopyIn,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self])
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false] at *)
        <;> (try split)
        <;> omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hw : (s.cpu c).pc < 32) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 32 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, siteCopyOut, siteCopyIn] at hi
       rw_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 32 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 32 .. 60 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, siteCopyOut, siteCopyIn] at hi
       rw_closer hp hi)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 32 ∨ 32 ≤ (s.cpu c).pc) with hw | hw
    · exact inv_step_w0 s c v h hw
    · exact inv_step_w1 s c v h hw
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU
satisfies the invariant. -/
theorem copy_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-- Read one pc's facts out of the invariant. -/
macro "at_site " hc:ident hs:ident : tactic =>
  `(tactic| (
      simp only [InvCpu, siteCopyOut, siteCopyIn] at $hc:ident $hs:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self] at $hc:ident
      omega))

/-- The read loop's copy out: the chunk `[p + i, p + i + got)` is at
most SYS_WRITE_MAX bytes and lies inside `[p, p + n)`. -/
theorem copy_out_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteCopyOut) :
    (s.cpu c).l "got" ≤ 256 ∧ (s.cpu c).l "i" + (s.cpu c).l "got" ≤ (s.cpu c).l "n" := by
  have hc := copy_within n h c
  at_site hc hs

/-- The write loop's copy in: the chunk `[p + i, p + i + k)` likewise. -/
theorem copy_in_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteCopyIn) :
    (s.cpu c).l "k" ≤ 256 ∧ (s.cpu c).l "i" + (s.cpu c).l "k" ≤ (s.cpu c).l "n" := by
  have hc := copy_within n h c
  at_site hc hs

/-- info: 'Files.RW.copy_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_within

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-- The invariant under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem copy_within_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    InvCpu (T.cpu c) :=
  copy_within n (ReachT_storeFree prog_storeFree h).1 c

/-- info: 'Files.RW.copy_within_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_within_tso

/-! ## The sites are the only ones

The call texts of the three bodies: the two copies are the only calls
given a user address; the chunk calls take the file and a count. -/

def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

theorem calls_eq :
    callTexts readUser = [readChunkCall, copyOutCall] ∧
    callTexts getdentsUser = [getdentsChunkCall, copyOutCall] ∧
    callTexts writeUser = [copyInCall, writeChunkCall] := by
  decide

end Files.RW
