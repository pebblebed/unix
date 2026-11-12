-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# proc/sigmask.lean

A thread's signal mask (proc/INVARIANTS.md, "Signals"): the five
places that write it, written in `model/Lang.lean`, proved against
`model/Sem.lean`, and printed to `sigmask.c` by `sigmask_gen.lean`.
Until this module each was a line of trusted C that had to remember
`& ~UNBLOCKABLE`.

    sigmask_clean(set)        set without SIGKILL's bit and SIGSTOP's
    sigmask_set(t, set)       the mask becomes set: rt_sigreturn, with
                              the mask a frame the user wrote names
    sigmask_block(t, add)     the mask gains add: a handler's entry
    sigmask_how(t, how, set)  rt_sigprocmask: SIG_BLOCK, SIG_UNBLOCK,
                              SIG_SETMASK, else ERR(EINVAL)
    sigmask_wait(t, set)      a mask for the length of a wait, the
                              thread's own kept (rt_sigsuspend, ppoll,
                              pselect6)
    sigmask_resume(t)         the kept mask put back

Every value written goes through `sigmask_clean`, also where the old
code did not need to cut (the kept mask on its way back, an unblock):
the proof then asks nothing of what is read. `set`, `add`, `how`, the
mask read, the union and the difference are drawn as any 64-bit
numbers. A bit is cleared by `x - (x % (2 * B) - x % B)`, the
remainders being `x & B` for a power of two B: the language has no
bitwise operators.

## What is proved

In every reachable state of any number of CPUs:

* `put_clean`: at every write of a thread's mask (`sigmask_put`), bit
  SIGKILL - 1 and bit SIGSTOP - 1 of the value are clear. So neither
  signal is ever blocked by a mask these functions wrote, whatever
  rt_sigprocmask, rt_sigsuspend, ppoll, a handler's sa_mask or a
  frame handed to rt_sigreturn asks for.
* `put_rest`: the value written is the set asked for less those two
  bits and nothing else (`m + 256 * bit 8 + 262144 * bit 18 = set`).
* `no_wrap`: no arithmetic wraps.

The program has no shared memory, so it is store-free and the
theorems hold under x86-TSO as under SC (`mask_inv_tso`).

## What is read, not proved

* The primitives (proc/sigmask_prims.h): `sigmask_get` and
  `sigmask_put` read and write `t->sigmask`, `sigset_or` and
  `sigset_minus` are `|` and `& ~`, `sigmask_save`, `sigmask_saved_p`,
  `sigmask_saved` and `sigmask_unsave` are the kept mask and its
  flag. The proofs use none of this: only that `sigmask_put` writes
  the value it is given.
* That nothing else writes `t->sigmask`, but for a new thread's copy
  of its creator's (scheduler/sched.c, from proc/proc.c's clone and
  fork), which is a value one of these wrote, or 0.
* SIGKILL is 9 and SIGSTOP 19 (static asserts in the header).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Sigmask
open Model

/-! ## The program -/

def einval : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)
def killBit : Expr := .sym "SIGBIT(SIGKILL)" 256
def killBit2 : Expr := .sym "2 * SIGBIT(SIGKILL)" 512
def stopBit : Expr := .sym "SIGBIT(SIGSTOP)" 262144
def stopBit2 : Expr := .sym "2 * SIGBIT(SIGSTOP)" 524288
def sigBlock : Expr := .sym "SIG_BLOCK" 0
def sigUnblock : Expr := .sym "SIG_UNBLOCK" 1
def sigSetmask : Expr := .sym "SIG_SETMASK" 2

def word (x : String) : Stmt := .choose x (.lit (2 ^ 64))
def flag (x : String) : Stmt := .choose x (.lit 2)

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def getCall : String := "old = sigmask_get(t)"
def putCall : String := "sigmask_put(t, m)"
def orSetCall : String := "set = sigset_or(old, set)"
def orAddCall : String := "set = sigset_or(old, add)"
def minusCall : String := "set = sigset_minus(old, set)"
def saveCall : String := "sigmask_save(t, old)"
def savedPCall : String := "rs = sigmask_saved_p(t)"
def savedCall : String := "set = sigmask_saved(t)"
def unsaveCall : String := "sigmask_unsave(t)"
def cleanCall : String := "m = sigmask_clean(set)"

/-- `sigmask_clean(set)`: `set` without SIGKILL's bit and SIGSTOP's.
`x % (2 * B) - x % B` is `x & B` for a power of two B. The result is
`m`. -/
def cleanS : Stmt := seqs [
  .assign "kb" (.sub (.mod (.var "set") killBit2) (.mod (.var "set") killBit)),
  .assign "m" (.sub (.var "set") (.var "kb")),
  .assign "sb" (.sub (.mod (.var "m") stopBit2) (.mod (.var "m") stopBit)),
  .assign "m" (.sub (.var "m") (.var "sb")) ]

def clean : Stmt := .call cleanCall cleanS

/-- `sigmask_set(t, set)`: the thread's mask becomes `set`, cut. -/
def setS : Stmt := seqs [ clean, .prim putCall ]

/-- `sigmask_block(t, add)`: the mask gains `add`, cut: a handler's
entry. -/
def blockS : Stmt := seqs [
  .call getCall (word "old"),
  .call orAddCall (word "set"),
  clean,
  .prim putCall ]

/-- `sigmask_how(t, how, set)`: rt_sigprocmask's change; the result is
0, or ERR(EINVAL) for a `how` that is none of the three, with the
mask as it was. -/
def howS : Stmt := seqs [
  .assign "r" (.lit 0),
  .call getCall (word "old"),
  .ite (.eq (.var "how") sigBlock)
    (seqs [ .call orSetCall (word "set"), clean, .prim putCall ])
    (.ite (.eq (.var "how") sigUnblock)
      (seqs [ .call minusCall (word "set"), clean, .prim putCall ])
      (.ite (.eq (.var "how") sigSetmask)
        (seqs [ clean, .prim putCall ])
        (.assign "r" einval))) ]

/-- `sigmask_wait(t, set)`: a mask for the length of a wait, the
thread's own kept to be put back. -/
def waitS : Stmt := seqs [
  .call getCall (word "old"),
  .prim saveCall,
  clean,
  .prim putCall ]

/-- `sigmask_resume(t)`: a kept mask is put back, cut again. -/
def resumeS : Stmt := seqs [
  .call savedPCall (flag "rs"),
  .ite (.ne (.var "rs") (.lit 0))
    (seqs [ .call savedCall (word "set"), clean, .prim putCall, .prim unsaveCall ])
    .skip ]

/-- What every CPU in the proof runs, forever: any call with any
arguments. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .choose "op" (.lit 5),
    word "set", word "add", word "how",
    .ite (.eq (.var "op") (.lit 0)) setS
      (.ite (.eq (.var "op") (.lit 1)) blockS
        (.ite (.eq (.var "op") (.lit 2)) howS
          (.ite (.eq (.var "op") (.lit 3)) waitS resumeS))) ])

def prog : List Instr := compile test 0

/-- The flat program, as a literal. -/
def progL : List Instr :=
    [
      .br .tt 69,   -- 0
      .choose "op" (.lit 5),   -- 1
      .choose "set" (.lit 18446744073709551616),   -- 2
      .choose "add" (.lit 18446744073709551616),   -- 3
      .choose "how" (.lit 18446744073709551616),   -- 4
      .br (.eq (.var "op") (.lit 0)) 12,   -- 5
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 6
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 7
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 8
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 9
      .prim "sigmask_put(t, m)",   -- 10
      .jmp 68,   -- 11
      .br (.eq (.var "op") (.lit 1)) 21,   -- 12
      .choose "old" (.lit 18446744073709551616),   -- 13
      .choose "set" (.lit 18446744073709551616),   -- 14
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 15
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 16
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 17
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 18
      .prim "sigmask_put(t, m)",   -- 19
      .jmp 68,   -- 20
      .br (.eq (.var "op") (.lit 2)) 49,   -- 21
      .assign "r" (.lit 0),   -- 22
      .choose "old" (.lit 18446744073709551616),   -- 23
      .br (.eq (.var "how") (.sym "SIG_BLOCK" 0)) 32,   -- 24
      .choose "set" (.lit 18446744073709551616),   -- 25
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 26
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 27
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 28
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 29
      .prim "sigmask_put(t, m)",   -- 30
      .jmp 48,   -- 31
      .br (.eq (.var "how") (.sym "SIG_UNBLOCK" 1)) 40,   -- 32
      .choose "set" (.lit 18446744073709551616),   -- 33
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 34
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 35
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 36
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 37
      .prim "sigmask_put(t, m)",   -- 38
      .jmp 48,   -- 39
      .br (.eq (.var "how") (.sym "SIG_SETMASK" 2)) 47,   -- 40
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 41
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 42
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 43
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 44
      .prim "sigmask_put(t, m)",   -- 45
      .jmp 48,   -- 46
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 47
      .jmp 68,   -- 48
      .br (.eq (.var "op") (.lit 3)) 58,   -- 49
      .choose "old" (.lit 18446744073709551616),   -- 50
      .prim "sigmask_save(t, old)",   -- 51
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 52
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 53
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 54
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 55
      .prim "sigmask_put(t, m)",   -- 56
      .jmp 68,   -- 57
      .choose "rs" (.lit 2),   -- 58
      .br (.ne (.var "rs") (.lit 0)) 68,   -- 59
      .choose "set" (.lit 18446744073709551616),   -- 60
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 61
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 62
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 63
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 64
      .prim "sigmask_put(t, m)",   -- 65
      .prim "sigmask_unsave(t)",   -- 66
      .jmp 68,   -- 67
      .jmp 0   -- 68
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 16000 in
theorem prog_length : progL.length = 69 := by decide

/-! ## The invariant -/

def InvCpu (c : Cpu) : Prop :=
  (c.pc = 7 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 8 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 9 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 10 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 16 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 17 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 18 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 19 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 27 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 28 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 29 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 30 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 35 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 36 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 37 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 38 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 42 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 43 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 44 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 45 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 53 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 54 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 55 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 56 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 62 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 63 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 64 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 65 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set")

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

/-- The closer for one pc, proc/exec_stack.lean's. -/
macro "sm_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      simp only [step, prog_eq, progL, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self, or_self,
                     or_false, false_or, or_true, true_or] at $hi:ident
      (try split)
        <;> (try simp only [InvCpu,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self,
                            or_self, or_false, false_or, or_true, true_or])
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false] at *)
        <;> (try split)
        <;> (try simp only [and_true, true_and])
        <;> (first | omega | trivial)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 12) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 0 .. 12 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 12 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 21) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 12 .. 21 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 21 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 32) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 21 .. 32 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w3 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 32 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 40) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 32 .. 40 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w4 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 40 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 49) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 40 .. 49 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w5 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 49 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 58) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 49 .. 58 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w6 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 58 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 100000) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 58 .. 69 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)
    | (have hc := h c
       have hnone : prog[(s.cpu c).pc]? = none := by
         rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
       simp only [step, hnone]; exact hc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    by_cases h0 : (s.cpu c).pc < 12
    · exact inv_step_w0 s c v h (by omega) h0
    by_cases h1 : (s.cpu c).pc < 21
    · exact inv_step_w1 s c v h (by omega) h1
    by_cases h2 : (s.cpu c).pc < 32
    · exact inv_step_w2 s c v h (by omega) h2
    by_cases h3 : (s.cpu c).pc < 40
    · exact inv_step_w3 s c v h (by omega) h3
    by_cases h4 : (s.cpu c).pc < 49
    · exact inv_step_w4 s c v h (by omega) h4
    by_cases h5 : (s.cpu c).pc < 58
    · exact inv_step_w5 s c v h (by omega) h5
    by_cases h9 : (s.cpu c).pc < 100000
    · exact inv_step_w6 s c v h (by omega) h9
    · have hc := h c
      have hnone : prog[(s.cpu c).pc]? = none := by
        rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
      simp only [step, hnone]; exact hc
  · rw [step_other s k c v hck]; exact h c

/-- In every reachable state of any number of CPUs, every CPU
satisfies the invariant. -/
theorem mask_inv (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-! ## The sites -/

/-- Bit `k` of `x`. -/
def bit (x k : Nat) : Nat := x / 2 ^ k % 2

/-- Read one pc's facts out of the invariant. -/
macro "at_site " hc:ident hs:ident : tactic =>
  `(tactic| (
      simp only [InvCpu] at $hc:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self, or_self,
                 or_false, false_or, or_true, true_or] at $hc:ident
      simp only [bit, Nat.reducePow]
      omega))

/-- The pcs of `sigmask_put`. -/
def PutSite (pc : Nat) : Prop :=
  pc = 10 ∨ pc = 19 ∨ pc = 30 ∨ pc = 38 ∨ pc = 45 ∨ pc = 56 ∨ pc = 65

/-- Every mask written has SIGKILL's bit and SIGSTOP's clear. -/
theorem put_clean (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : PutSite (s.cpu c).pc) :
    bit ((s.cpu c).l "m") 8 = 0 ∧ bit ((s.cpu c).l "m") 18 = 0 := by
  have hc := mask_inv n h c
  unfold PutSite at hs
  rcases hs with hs | hs | hs | hs | hs | hs | hs <;> at_site hc hs

/-- And is otherwise the set asked for. -/
theorem put_rest (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : PutSite (s.cpu c).pc) :
    (s.cpu c).l "m" + 256 * bit ((s.cpu c).l "set") 8 + 262144 * bit ((s.cpu c).l "set") 18 =
      (s.cpu c).l "set" := by
  have hc := mask_inv n h c
  unfold PutSite at hs
  rcases hs with hs | hs | hs | hs | hs | hs | hs <;> at_site hc hs

/-! ## No arithmetic wraps -/

/-- An expression's value in the model is its value in uint64_t. -/
def Fits (c : Cpu) : Expr → Prop
  | .add a b => Fits c a ∧ Fits c b ∧ a.eval c + b.eval c < 18446744073709551616
  | .mul a b => Fits c a ∧ Fits c b ∧ a.eval c * b.eval c < 18446744073709551616
  | .sub a b => Fits c a ∧ Fits c b ∧ b.eval c ≤ a.eval c
  | .mod a b => Fits c a ∧ Fits c b ∧ 0 < b.eval c
  | _ => True

def CondFits (c : Cpu) : Cond → Prop
  | .eq a b | .ne a b | .lt a b => Fits c a ∧ Fits c b
  | .and a b | .or a b => CondFits c a ∧ CondFits c b
  | .tt => True

def InstrFits (c : Cpu) : Instr → Prop
  | .assign _ e => Fits c e
  | .choose _ e => Fits c e
  | .br cnd _ => CondFits c cnd
  | _ => True

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- At every instruction of every reachable state, the arithmetic in
it does not wrap. -/
theorem no_wrap (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) {ins : Instr}
    (hins : prog[(s.cpu c).pc]? = some ins) : InstrFits (s.cpu c) ins := by
  have hi := mask_inv n h c
  simp only [InvCpu] at hi
  rw [prog_eq] at hins
  pc_cases (s.cpu c).pc : 69 with hp
  all_goals first
    | (simp only [progL, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hins
       subst hins
       try simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
         and_false, true_implies, false_implies, implies_true, and_self, or_self,
         or_false, false_or, or_true, true_or] at hi
       simp only [InstrFits, CondFits, Fits, Expr.eval, true_and, and_true, and_self] <;>
         (first | trivial | omega))
    | (have hnone : progL[(s.cpu c).pc]? = none := by
         apply List.getElem?_eq_none; rw [prog_length]; omega
       rw [hnone] at hins; cases hins)

/-- info: 'Proc.Sigmask.put_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms put_clean
/-- info: 'Proc.Sigmask.no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_wrap

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by rw [prog_eq]; decide

/-- The invariant under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem mask_inv_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    InvCpu (T.cpu c) :=
  mask_inv n (ReachT_storeFree prog_storeFree h).1 c

end Proc.Sigmask
