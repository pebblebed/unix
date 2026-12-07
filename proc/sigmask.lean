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
    sigmask_block(t, amask, flags, sig)
                              a handler's entry: the mask gains amask
                              and, unless flags has SA_NODEFER, sig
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
* `block_defer`, `block_nodefer`: a handler's entry adds the
  signal's own bit exactly when its flags lack SA_NODEFER.
* `no_wrap`: no arithmetic wraps.

The program has no shared memory, so it is store-free and the
theorems hold under x86-TSO as under SC (`mask_inv_tso`).

## What is read, not proved

* The primitives (proc/sigmask_prims.h): `sigmask_get` and
  `sigmask_put` read and write `t->sigmask`, `sigset_or` and
  `sigset_minus` are `|` and `& ~`, `SIGBIT(sig)` the signal's bit,
  `sigmask_save`, `sigmask_saved_p`,
  `sigmask_saved` and `sigmask_unsave` are the kept mask and its
  flag. The proofs use none of this: only that `sigmask_put` writes
  the value it is given.
* That nothing else writes `t->sigmask`, but for a new thread's copy
  of its creator's (scheduler/sched.c, from proc/proc.c's clone and
  fork), which is a value one of these wrote, or 0.
* SIGKILL is 9 and SIGSTOP 19, and SA_NODEFER64 is SA_NODEFER, bit
  30 (static asserts in the header).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Sigmask
open Model
variable {n : Nat}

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
def bitCall : String := "add = sigset_or(amask, SIGBIT(sig))"
def nodefer : Expr := .sym "SA_NODEFER64" 1073741824
def nodefer2 : Expr := .sym "2 * SA_NODEFER64" 2147483648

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

/-- `sigmask_block(t, amask, flags, sig)`: a handler's entry. The mask
gains the handler's `amask` and, unless `flags` has SA_NODEFER, the
signal's own bit; cut. -/
def blockS : Stmt := seqs [
  .assign "nd" (.sub (.mod (.var "flags") nodefer2) (.mod (.var "flags") nodefer)),
  .ite (.eq (.var "nd") (.lit 0))
    (.call bitCall (word "add"))
    (.assign "add" (.var "amask")),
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
    word "set", word "add", word "how", word "amask", word "flags",
    .ite (.eq (.var "op") (.lit 0)) setS
      (.ite (.eq (.var "op") (.lit 1)) blockS
        (.ite (.eq (.var "op") (.lit 2)) howS
          (.ite (.eq (.var "op") (.lit 3)) waitS resumeS))) ])

def prog : List Instr := compile test 0

/-- The flat program, as a literal. -/
def progL : List Instr :=
    [
      .br .tt 76,   -- 0
      .choose "op" (.lit 5),   -- 1
      .choose "set" (.lit 18446744073709551616),   -- 2
      .choose "add" (.lit 18446744073709551616),   -- 3
      .choose "how" (.lit 18446744073709551616),   -- 4
      .choose "amask" (.lit 18446744073709551616),   -- 5
      .choose "flags" (.lit 18446744073709551616),   -- 6
      .br (.eq (.var "op") (.lit 0)) 14,   -- 7
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 8
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 9
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 10
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 11
      .prim "sigmask_put(t, m)",   -- 12
      .jmp 75,   -- 13
      .br (.eq (.var "op") (.lit 1)) 28,   -- 14
      .assign "nd" (.sub (.mod (.var "flags") (.sym "2 * SA_NODEFER64" 2147483648)) (.mod (.var "flags") (.sym "SA_NODEFER64" 1073741824))),   -- 15
      .br (.eq (.var "nd") (.lit 0)) 19,   -- 16
      .choose "add" (.lit 18446744073709551616),   -- 17
      .jmp 20,   -- 18
      .assign "add" (.var "amask"),   -- 19
      .choose "old" (.lit 18446744073709551616),   -- 20
      .choose "set" (.lit 18446744073709551616),   -- 21
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 22
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 23
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 24
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 25
      .prim "sigmask_put(t, m)",   -- 26
      .jmp 75,   -- 27
      .br (.eq (.var "op") (.lit 2)) 56,   -- 28
      .assign "r" (.lit 0),   -- 29
      .choose "old" (.lit 18446744073709551616),   -- 30
      .br (.eq (.var "how") (.sym "SIG_BLOCK" 0)) 39,   -- 31
      .choose "set" (.lit 18446744073709551616),   -- 32
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 33
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 34
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 35
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 36
      .prim "sigmask_put(t, m)",   -- 37
      .jmp 55,   -- 38
      .br (.eq (.var "how") (.sym "SIG_UNBLOCK" 1)) 47,   -- 39
      .choose "set" (.lit 18446744073709551616),   -- 40
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 41
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 42
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 43
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 44
      .prim "sigmask_put(t, m)",   -- 45
      .jmp 55,   -- 46
      .br (.eq (.var "how") (.sym "SIG_SETMASK" 2)) 54,   -- 47
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 48
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 49
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 50
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 51
      .prim "sigmask_put(t, m)",   -- 52
      .jmp 55,   -- 53
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 54
      .jmp 75,   -- 55
      .br (.eq (.var "op") (.lit 3)) 65,   -- 56
      .choose "old" (.lit 18446744073709551616),   -- 57
      .prim "sigmask_save(t, old)",   -- 58
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 59
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 60
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 61
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 62
      .prim "sigmask_put(t, m)",   -- 63
      .jmp 75,   -- 64
      .choose "rs" (.lit 2),   -- 65
      .br (.ne (.var "rs") (.lit 0)) 75,   -- 66
      .choose "set" (.lit 18446744073709551616),   -- 67
      .assign "kb" (.sub (.mod (.var "set") (.sym "2 * SIGBIT(SIGKILL)" 512)) (.mod (.var "set") (.sym "SIGBIT(SIGKILL)" 256))),   -- 68
      .assign "m" (.sub (.var "set") (.var "kb")),   -- 69
      .assign "sb" (.sub (.mod (.var "m") (.sym "2 * SIGBIT(SIGSTOP)" 524288)) (.mod (.var "m") (.sym "SIGBIT(SIGSTOP)" 262144))),   -- 70
      .assign "m" (.sub (.var "m") (.var "sb")),   -- 71
      .prim "sigmask_put(t, m)",   -- 72
      .prim "sigmask_unsave(t)",   -- 73
      .jmp 75,   -- 74
      .jmp 0   -- 75
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 16000 in
theorem prog_length : progL.length = 76 := by decide

/-! ## The invariant -/

def InvCpu (c : Cpu) : Prop :=
  (16 ≤ c.pc ∧ c.pc ≤ 19 → c.l "nd" = 1073741824 * (c.l "flags" / 1073741824 % 2)) ∧
  (c.pc = 17 → c.l "nd" = 0) ∧
  (c.pc = 19 → c.l "nd" ≠ 0) ∧
  (c.pc = 9 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 10 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 11 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 12 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 23 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 24 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 25 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 26 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 34 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 35 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 36 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 37 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 42 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 43 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 44 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 45 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 49 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 50 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 51 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 52 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 60 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 61 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 62 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 63 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
    c.l "m" + 256 * (c.l "set" / 256 % 2) + 262144 * (c.l "set" / 262144 % 2) = c.l "set") ∧
  (c.pc = 69 → c.l "kb" = 256 * (c.l "set" / 256 % 2)) ∧
  (c.pc = 70 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0) ∧
  (c.pc = 71 → c.l "m" + 256 * (c.l "set" / 256 % 2) = c.l "set" ∧ c.l "m" / 256 % 2 = 0 ∧
    c.l "sb" = 262144 * (c.l "m" / 262144 % 2)) ∧
  (c.pc = 72 → c.l "m" / 256 % 2 = 0 ∧ c.l "m" / 262144 % 2 = 0 ∧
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
    (hlo : 0 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 14) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 0 .. 14 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 14 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 28) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 14 .. 28 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 28 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 39) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 28 .. 39 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w3 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 39 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 47) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 39 .. 47 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w4 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 47 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 56) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 47 .. 56 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w5 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 56 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 65) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 56 .. 65 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sm_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w6 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 65 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 100000) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 65 .. 76 with hp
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
    by_cases h0 : (s.cpu c).pc < 14
    · exact inv_step_w0 s c v h (by omega) h0
    by_cases h1 : (s.cpu c).pc < 28
    · exact inv_step_w1 s c v h (by omega) h1
    by_cases h2 : (s.cpu c).pc < 39
    · exact inv_step_w2 s c v h (by omega) h2
    by_cases h3 : (s.cpu c).pc < 47
    · exact inv_step_w3 s c v h (by omega) h3
    by_cases h4 : (s.cpu c).pc < 56
    · exact inv_step_w4 s c v h (by omega) h4
    by_cases h5 : (s.cpu c).pc < 65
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
  pc = 12 ∨ pc = 26 ∨ pc = 37 ∨ pc = 45 ∨ pc = 52 ∨ pc = 63 ∨ pc = 72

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

/-- A handler's entry adds the signal's own bit (the union drawn at
pc 17, `sigset_or(amask, SIGBIT(sig))`) exactly when its flags lack
SA_NODEFER (bit 30), and otherwise adds the handler's mask alone. -/
theorem block_defer (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 17) : bit ((s.cpu c).l "flags") 30 = 0 := by
  have hc := mask_inv n h c
  at_site hc hs

theorem block_nodefer (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 19) : bit ((s.cpu c).l "flags") 30 = 1 := by
  have hc := mask_inv n h c
  at_site hc hs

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
  pc_cases (s.cpu c).pc : 76 with hp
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
