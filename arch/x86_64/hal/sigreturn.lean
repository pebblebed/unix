-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# arch/x86_64/hal/sigreturn.lean

What rt_sigreturn restores. A handler returns through a frame on the
user's stack (hal/signal.c: Linux's `struct ucontext`), and every
word of that frame is the user's to write: the kernel wrote it once,
at delivery, and reads it back from memory ring 3 has had since. The
dispatcher copies it to kernel memory (syscall/dispatch.lean,
`siteSigreturnUc`); `signal_frame_restore(f, uc, mask)` then rewrites
the thread's ring-3 frame from the copy, and the thread leaves
through that frame by the interrupt return. Until this module the
rewriting was trusted C. Here it is written in `model/Lang.lean`,
proved against `model/Sem.lean`, and printed to `sigreturn.c` by
`sigreturn_gen.lean`.

The copy's instruction pointer and flags are drawn as any 64-bit
numbers. What is handed to the frame is:

    rip      the copy's, if it is below USER_TOP; else nothing is
             written and the result is false (the caller ends the
             group with SIGSEGV, as Linux does)
    rflags   RFLAGS_USER (IF and the reserved bit 1) and, of the
             copy's, the ten flags ring 3 may set itself: CF PF AF ZF
             SF TF DF OF AC ID
    cs, ss   USER_CS and USER_SS, whatever the copy's are

A flag is kept by `raw % (2 * F) - raw % F`, which is `raw & F` for
a power of two F: the language has no bitwise operators, and the
remainders are what `omega` reads.

## What is proved

In every reachable state of any number of CPUs, whatever the frame
holds:

* `restore_user`: at the write of the frame's privileged words
  (`sigctx_enter`), `rip < USER_TOP`, `cs = USER_CS`, `ss = USER_SS`,
  and of rflags: IF is set, the reserved bit 1 is set, IOPL is 0,
  NT, RF, VM, VIF, VIP and every bit from 22 up are clear, bits 3, 5
  and 15 are clear, and each of the ten flags is the copy's.
* `write_checked`: the general registers are written
  (`sigctx_regs`), and the mask handed back (`sigctx_mask`), only
  with `rip < USER_TOP`: a refused frame changes nothing.
* `no_wrap`: no arithmetic wraps, so the C computes what the model
  does.

The program has no shared memory, so it is store-free and the
theorems hold under x86-TSO as under SC (`restore_inv_tso`).

## What is read, not proved

* The primitives (hal/sigreturn_prims.h, in hal/signal.c):
  `sigctx_rip` and `sigctx_rflags` read the copy; `sigctx_regs`
  copies the sixteen general registers, which ring 3 may set to
  anything, and writes no other word of the frame; `sigctx_enter`
  writes rip, rflags, cs and ss as given and marks the frame to
  leave by the interrupt return, so rcx and r11 are the context's and
  the return is not sysret's; `sigctx_mask` hands uc_sigmask to the
  caller, which cuts it (proc/sigmask.lean).
* The numbers: USER_TOP is boot/layout.h's, USER_CS, USER_SS and
  RFLAGS_USER hal/user.h's, and the flags' bits the processor's
  (static asserts in hal/sigreturn_prims.h).
* The floating-point image the context names is copied in and cut by
  the dispatcher and hal/fpu_image.c before this is called.
* That a ring-3 frame with these four words is safe to return
  through is arch/x86_64/INVARIANTS.md's ("hal/signal.c").

## The check is the old one

The trusted C refused `rip >= USER_TOP`, wrote `(eflags &
0x240dd5) | RFLAGS_USER`, and forced the selectors: 0x240dd5 is the
ten flags' bits. No behaviour changes.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.Sigreturn
open Model

/-! ## The program -/

def userTop : Expr := .sym "USER_TOP" (2 ^ 47)
def userCs : Expr := .sym "USER_CS" 35
def userSs : Expr := .sym "USER_SS" 27
def rflagsUser : Expr := .sym "RFLAGS_USER" 514

def word (x : String) : Stmt := .choose x (.lit (2 ^ 64))

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def ripCall : String := "rip = sigctx_rip(uc)"
def flagsCall : String := "raw = sigctx_rflags(uc)"
def regsCall : String := "sigctx_regs(f, uc)"
def enterCall : String := "sigctx_enter(f, rip, fl, cs, ss)"
def maskCall : String := "sigctx_mask(uc, mask)"

/-- Keep one flag of `raw` in `fl`: `bit` is the flag's bit, a power
of two, and `raw % (2 * bit) - raw % bit` is `raw & bit`. (The double
is one symbol with its value: a sum of two large literals under
`Expr.eval` sends the kernel's definitional check into unary
arithmetic.) -/
def keep (name : String) (bit : Nat) : Stmt :=
  .assign "fl" (.add (.var "fl")
    (.sub (.mod (.var "raw") (.sym ("2 * " ++ name) (2 * bit))) (.mod (.var "raw") (.sym name bit))))

/-- `signal_frame_restore(f, uc, mask)`. -/
def restore : Stmt :=
  .block (seqs [
    .assign "ret" (.lit 0),
    .call ripCall (word "rip"),
    .ite (.lt (.var "rip") userTop)
      (seqs [
        .call flagsCall (word "raw"),
        .assign "fl" rflagsUser,
        keep "RFLAGS_CF" 1,
        keep "RFLAGS_PF" 4,
        keep "RFLAGS_AF" 16,
        keep "RFLAGS_ZF" 64,
        keep "RFLAGS_SF" 128,
        keep "RFLAGS_TF" 256,
        keep "RFLAGS_DF" 1024,
        keep "RFLAGS_OF" 2048,
        keep "RFLAGS_AC" 262144,
        keep "RFLAGS_ID" 2097152,
        .assign "cs" userCs,
        .assign "ss" userSs,
        .prim regsCall,
        .prim enterCall,
        .prim maskCall,
        .assign "ret" (.lit 1) ])
      .skip ])

/-- What every CPU in the proof runs, forever. -/
def test : Stmt := .«while» .tt restore

def prog : List Instr := compile test 0


/-- The flat program, as a literal. -/
def progL : List Instr :=
    [
      .br .tt 24,   -- 0
      .assign "ret" (.lit 0),   -- 1
      .choose "rip" (.lit 18446744073709551616),   -- 2
      .br (.lt (.var "rip") (.sym "USER_TOP" 140737488355328)) 23,   -- 3
      .choose "raw" (.lit 18446744073709551616),   -- 4
      .assign "fl" (.sym "RFLAGS_USER" 514),   -- 5
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_CF" 2)) (.mod (.var "raw") (.sym "RFLAGS_CF" 1)))),   -- 6
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_PF" 8)) (.mod (.var "raw") (.sym "RFLAGS_PF" 4)))),   -- 7
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_AF" 32)) (.mod (.var "raw") (.sym "RFLAGS_AF" 16)))),   -- 8
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_ZF" 128)) (.mod (.var "raw") (.sym "RFLAGS_ZF" 64)))),   -- 9
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_SF" 256)) (.mod (.var "raw") (.sym "RFLAGS_SF" 128)))),   -- 10
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_TF" 512)) (.mod (.var "raw") (.sym "RFLAGS_TF" 256)))),   -- 11
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_DF" 2048)) (.mod (.var "raw") (.sym "RFLAGS_DF" 1024)))),   -- 12
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_OF" 4096)) (.mod (.var "raw") (.sym "RFLAGS_OF" 2048)))),   -- 13
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_AC" 524288)) (.mod (.var "raw") (.sym "RFLAGS_AC" 262144)))),   -- 14
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_ID" 4194304)) (.mod (.var "raw") (.sym "RFLAGS_ID" 2097152)))),   -- 15
      .assign "cs" (.sym "USER_CS" 35),   -- 16
      .assign "ss" (.sym "USER_SS" 27),   -- 17
      .prim "sigctx_regs(f, uc)",   -- 18
      .prim "sigctx_enter(f, rip, fl, cs, ss)",   -- 19
      .prim "sigctx_mask(uc, mask)",   -- 20
      .assign "ret" (.lit 1),   -- 21
      .jmp 23,   -- 22
      .jmp 0   -- 23
    ]

theorem prog_eq : prog = progL := by decide

theorem prog_length : progL.length = 24 := by decide

/-! ## The invariant -/

/-- The flags after each `keep`: RFLAGS_USER, then one flag more of
`x` at a time. -/
def k0 (_ : Nat) : Nat := 514
def k1 (x : Nat) : Nat := k0 x + (x % 2 - x % 1)
def k2 (x : Nat) : Nat := k1 x + (x % 8 - x % 4)
def k3 (x : Nat) : Nat := k2 x + (x % 32 - x % 16)
def k4 (x : Nat) : Nat := k3 x + (x % 128 - x % 64)
def k5 (x : Nat) : Nat := k4 x + (x % 256 - x % 128)
def k6 (x : Nat) : Nat := k5 x + (x % 512 - x % 256)
def k7 (x : Nat) : Nat := k6 x + (x % 2048 - x % 1024)
def k8 (x : Nat) : Nat := k7 x + (x % 4096 - x % 2048)
def k9 (x : Nat) : Nat := k8 x + (x % 524288 - x % 262144)
def k10 (x : Nat) : Nat := k9 x + (x % 4194304 - x % 2097152)

def InvCpu (c : Cpu) : Prop :=
  (4 ≤ c.pc ∧ c.pc ≤ 22 → c.l "rip" < 140737488355328) ∧
  (5 ≤ c.pc ∧ c.pc ≤ 22 → c.l "raw" < 18446744073709551616) ∧
  (c.pc = 6 → c.l "fl" = k0 (c.l "raw") ∧ c.l "fl" ≤ 514) ∧
  (c.pc = 7 → c.l "fl" = k1 (c.l "raw") ∧ c.l "fl" ≤ 515) ∧
  (c.pc = 8 → c.l "fl" = k2 (c.l "raw") ∧ c.l "fl" ≤ 519) ∧
  (c.pc = 9 → c.l "fl" = k3 (c.l "raw") ∧ c.l "fl" ≤ 535) ∧
  (c.pc = 10 → c.l "fl" = k4 (c.l "raw") ∧ c.l "fl" ≤ 599) ∧
  (c.pc = 11 → c.l "fl" = k5 (c.l "raw") ∧ c.l "fl" ≤ 727) ∧
  (c.pc = 12 → c.l "fl" = k6 (c.l "raw") ∧ c.l "fl" ≤ 983) ∧
  (c.pc = 13 → c.l "fl" = k7 (c.l "raw") ∧ c.l "fl" ≤ 2007) ∧
  (c.pc = 14 → c.l "fl" = k8 (c.l "raw") ∧ c.l "fl" ≤ 4055) ∧
  (c.pc = 15 → c.l "fl" = k9 (c.l "raw") ∧ c.l "fl" ≤ 266199) ∧
  (16 ≤ c.pc ∧ c.pc ≤ 22 → c.l "fl" = k10 (c.l "raw") ∧ c.l "fl" ≤ 2363351) ∧
  (17 ≤ c.pc ∧ c.pc ≤ 22 → c.l "cs" = 35) ∧
  (18 ≤ c.pc ∧ c.pc ≤ 22 → c.l "ss" = 27)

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
macro "sr_closer " hp:ident hi:ident : tactic =>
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
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false,
                            Nat.reduceAdd] at *)
        <;> (try split)
        <;> (try simp only [and_true, true_and])
        <;> (first | omega | trivial | (simp only [k0, true_and, and_true, Nat.le_refl] <;> omega) | (simp only [k1] <;> omega) | (simp only [k2] <;> omega) | (simp only [k3] <;> omega) | (simp only [k4] <;> omega) | (simp only [k5] <;> omega) | (simp only [k6] <;> omega) | (simp only [k7] <;> omega) | (simp only [k8] <;> omega) | (simp only [k9] <;> omega) | (simp only [k10] <;> omega))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 6) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 0 .. 6 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 6 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 9) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 6 .. 9 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 9 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 12) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 9 .. 12 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w3 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 12 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 14) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 12 .. 14 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w4 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 14 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 16) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 14 .. 16 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w5 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 16 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 20) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 16 .. 20 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w6 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 20 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 100000) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 20 .. 24 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)
    | (have hc := h c
       have hnone : prog[(s.cpu c).pc]? = none := by
         rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
       simp only [step, hnone]; exact hc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    by_cases h0 : (s.cpu c).pc < 6
    · exact inv_step_w0 s c v h (by omega) h0
    by_cases h1 : (s.cpu c).pc < 9
    · exact inv_step_w1 s c v h (by omega) h1
    by_cases h2 : (s.cpu c).pc < 12
    · exact inv_step_w2 s c v h (by omega) h2
    by_cases h3 : (s.cpu c).pc < 14
    · exact inv_step_w3 s c v h (by omega) h3
    by_cases h4 : (s.cpu c).pc < 16
    · exact inv_step_w4 s c v h (by omega) h4
    by_cases h5 : (s.cpu c).pc < 20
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
theorem restore_inv (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-! ## The sites -/

/-- Read one pc's facts out of the invariant. -/
macro "at_site " hc:ident hs:ident : tactic =>
  `(tactic| (
      simp only [InvCpu] at $hc:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self, or_self,
                 or_false, false_or, or_true, true_or] at $hc:ident
      omega))

/-- Bit `k` of `x`. -/
def bit (x k : Nat) : Nat := x / 2 ^ k % 2

/-- The kept flags, bit by bit. -/
theorem k10_form (x : Nat) : k10 x = 514 + x % 2 + 4 * (x / 4 % 2) + 16 * (x / 16 % 2) + 64 * (x / 64 % 2) + 128 * (x / 128 % 2) + 256 * (x / 256 % 2) + 1024 * (x / 1024 % 2) + 2048 * (x / 2048 % 2) + 262144 * (x / 262144 % 2) + 2097152 * (x / 2097152 % 2) := by
  unfold k10 k9 k8 k7 k6 k5 k4 k3 k2 k1 k0
  have e0 : x % 2 - x % 1 = x % 2 := by omega
  have e1 : x % 8 - x % 4 = 4 * (x / 4 % 2) := by omega
  have e2 : x % 32 - x % 16 = 16 * (x / 16 % 2) := by omega
  have e3 : x % 128 - x % 64 = 64 * (x / 64 % 2) := by omega
  have e4 : x % 256 - x % 128 = 128 * (x / 128 % 2) := by omega
  have e5 : x % 512 - x % 256 = 256 * (x / 256 % 2) := by omega
  have e6 : x % 2048 - x % 1024 = 1024 * (x / 1024 % 2) := by omega
  have e7 : x % 4096 - x % 2048 = 2048 * (x / 2048 % 2) := by omega
  have e8 : x % 524288 - x % 262144 = 262144 * (x / 262144 % 2) := by omega
  have e9 : x % 4194304 - x % 2097152 = 2097152 * (x / 2097152 % 2) := by omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]

/-- A word that is RFLAGS_USER and ten bits: which of its bits are
set. -/
theorem flag_bits (b0 b2 b4 b6 b7 b8 b10 b11 b18 b21 f : Nat)
    (h0 : b0 ≤ 1) (h2 : b2 ≤ 1) (h4 : b4 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1) (h8 : b8 ≤ 1)
    (h10 : b10 ≤ 1) (h11 : b11 ≤ 1) (h18 : b18 ≤ 1) (h21 : b21 ≤ 1)
    (hf : f = 514 + b0 + 4 * b2 + 16 * b4 + 64 * b6 + 128 * b7 + 256 * b8 + 1024 * b10 + 2048 * b11
      + 262144 * b18 + 2097152 * b21) :
    f < 4194304 ∧ f / 512 % 2 = 1 ∧ f / 2 % 2 = 1 ∧ f / 4096 % 2 = 0 ∧ f / 8192 % 2 = 0 ∧
    f / 16384 % 2 = 0 ∧ f / 65536 % 2 = 0 ∧ f / 131072 % 2 = 0 ∧ f / 524288 % 2 = 0 ∧
    f / 1048576 % 2 = 0 ∧ f / 8 % 2 = 0 ∧ f / 32 % 2 = 0 ∧ f / 32768 % 2 = 0 ∧
    f % 2 = b0 ∧ f / 4 % 2 = b2 ∧ f / 16 % 2 = b4 ∧ f / 64 % 2 = b6 ∧ f / 128 % 2 = b7 ∧
    f / 256 % 2 = b8 ∧ f / 1024 % 2 = b10 ∧ f / 2048 % 2 = b11 ∧ f / 262144 % 2 = b18 ∧
    f / 2097152 % 2 = b21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    omega

/-- The frame's privileged words, whatever the user's copy holds:
an instruction pointer in the user half, ring 3's selectors, and
flags with IF and the reserved bit 1 set, IOPL 0, no NT, RF, VM, VIF
or VIP, nothing from bit 22 up, bits 3, 5 and 15 clear, and the ten
flags ring 3 may set as the copy has them. -/
theorem restore_user (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 19) :
    (s.cpu c).l "rip" < 140737488355328 ∧ (s.cpu c).l "cs" = 35 ∧ (s.cpu c).l "ss" = 27 ∧
    (s.cpu c).l "fl" < 2 ^ 22 ∧
    bit ((s.cpu c).l "fl") 9 = 1 ∧ bit ((s.cpu c).l "fl") 1 = 1 ∧
    bit ((s.cpu c).l "fl") 12 = 0 ∧ bit ((s.cpu c).l "fl") 13 = 0 ∧
    bit ((s.cpu c).l "fl") 14 = 0 ∧ bit ((s.cpu c).l "fl") 16 = 0 ∧
    bit ((s.cpu c).l "fl") 17 = 0 ∧ bit ((s.cpu c).l "fl") 19 = 0 ∧
    bit ((s.cpu c).l "fl") 20 = 0 ∧ bit ((s.cpu c).l "fl") 3 = 0 ∧
    bit ((s.cpu c).l "fl") 5 = 0 ∧ bit ((s.cpu c).l "fl") 15 = 0 ∧
    (∀ k, k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 10 ∨ k = 11 ∨ k = 18 ∨ k = 21 →
      bit ((s.cpu c).l "fl") k = bit ((s.cpu c).l "raw") k) := by
  have hc := restore_inv n h c
  simp only [InvCpu] at hc
  simp only [hs, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
             and_false, true_implies, false_implies, implies_true, and_self, or_self,
             or_false, false_or, or_true, true_or] at hc
  obtain ⟨h1, _, ⟨h3, _⟩, h4, h5⟩ := hc
  rw [k10_form] at h3
  have B := flag_bits _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h3
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, r0, r2, r4, r6, r7, r8, r10, r11,
    r18, r21⟩ := B
  simp only [bit, Nat.reducePow]
  refine ⟨h1, h4, h5, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, ?_⟩
  intro k hk
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk <;>
    (subst hk; simp only [Nat.reducePow, Nat.div_one]; first | assumption | omega)

/-- Nothing of the thread's frame is written, and no mask handed
back, for a context whose instruction pointer is refused. -/
theorem write_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 18 ∨ (s.cpu c).pc = 19 ∨ (s.cpu c).pc = 20) :
    (s.cpu c).l "rip" < 140737488355328 := by
  have hc := restore_inv n h c
  rcases hs with hs | hs | hs <;> at_site hc hs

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
  have hi := restore_inv n h c
  simp only [InvCpu] at hi
  rw [prog_eq] at hins
  pc_cases (s.cpu c).pc : 24 with hp
  all_goals first
    | (simp only [progL, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hins
       subst hins
       try simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
         and_false, true_implies, false_implies, implies_true, and_self, or_self,
         or_false, false_or, or_true, true_or] at hi
       simp only [InstrFits, CondFits, Fits, Expr.eval, true_and, and_true, and_self,
         Nat.reduceAdd] <;>
         (first | trivial | omega))
    | (have hnone : progL[(s.cpu c).pc]? = none := by
         apply List.getElem?_eq_none; rw [prog_length]; omega
       rw [hnone] at hins; cases hins)

/-- info: 'Arch.Sigreturn.restore_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restore_user
/-- info: 'Arch.Sigreturn.no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_wrap

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by rw [prog_eq]; decide

/-- The invariant under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem restore_inv_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    InvCpu (T.cpu c) :=
  restore_inv n (ReachT_storeFree prog_storeFree h).1 c

end Arch.Sigreturn
