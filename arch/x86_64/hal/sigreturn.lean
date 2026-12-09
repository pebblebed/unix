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

The copy's instruction pointer, flags, selectors and uc_flags, and
the flags of the frame the call came in on, are drawn as any numbers.
The context is refused, nothing written and the result false (the
caller ends the group with SIGSEGV), when

    rip is at or above USER_TOP;
    cs, its privilege bits aside, is not USER_CS;
    uc_flags has UC_STRICT_RESTORE_SS and ss, its privilege bits
    aside, is not USER_SS.

These are the contexts the reference kernel's return faults on (a
selector that is no user segment, an address that is not canonical)
or would run in the kernel half; it ends the process with SIGSEGV for
them too (user/t_sigret.c). Otherwise the frame gets

    rip      the copy's
    rflags   RFLAGS_USER (IF and the reserved bit 1); of the copy's,
             the ten flags Linux's FIX_EFLAGS names: CF PF AF ZF SF
             TF DF OF RF AC; and ID and NT as the calling frame has
             them
    cs, ss   USER_CS and USER_SS

A flag is kept by `x % (2 * F) - x % F`, which is `x & F` for a power
of two F, and a selector's index is `x - x % 4`, which is `x & ~3`:
the language has no bitwise operators, and the remainders are what
`omega` reads.

## What is proved

In every reachable state of any number of CPUs, whatever the frame
holds:

* `restore_user`: at the write of the frame's privileged words
  (`sigctx_enter`), `rip < USER_TOP`, `cs = USER_CS`, `ss = USER_SS`,
  and of rflags: IF is set, the reserved bit 1 is set, IOPL is 0,
  VM, VIF, VIP and every bit from 22 up are clear, bits 3, 5
  and 15 are clear, each of the ten flags is the copy's and ID and
  NT the calling frame's.
* `write_checked`: the general registers are written
  (`sigctx_regs`), and the mask handed back (`sigctx_mask`), only
  for a context that is not refused: a refused frame changes nothing.
* `no_wrap`: no arithmetic wraps, so the C computes what the model
  does.

The program has no shared memory, so it is store-free and the
theorems hold under x86-TSO as under SC (`restore_inv_tso`).

## What is read, not proved

* The primitives (hal/sigreturn_prims.h, in hal/signal.c):
  `sigctx_rip`, `sigctx_rflags`, `sigctx_cs`, `sigctx_ss` and
  `sigctx_uc_flags` read the copy, `sigctx_frame_rflags` the calling
  frame; `sigctx_regs` copies the sixteen general registers, which
  ring 3 may set to anything, and writes no other word of the frame;
  `sigctx_enter` writes rip, rflags, cs and ss as given and marks the
  frame to leave by the interrupt return, so rcx and r11 are the
  context's and the return is not sysret's; `sigctx_mask` hands
  uc_sigmask to the caller, which cuts it (proc/sigmask.lean).
* The numbers: USER_TOP is boot/layout.h's, USER_CS, USER_SS and
  RFLAGS_USER hal/user.h's, and the flags' bits the processor's
  (static asserts in hal/sigreturn_prims.h).
* The floating-point image the context names is copied in and checked
  against MXCSR_MASK by the dispatcher and hal/fpu_image.c before this
  is called.
* That a ring-3 frame with these four words is safe to return
  through is arch/x86_64/INVARIANTS.md's ("hal/signal.c"). The
  stack pointer is the context's, any value: the processor checks it
  when ring 3 uses it, not at the return.

## Against the reference kernel

The trusted C this replaces kept ID from the copy, dropped RF, and
forced the selectors whatever the copy's were. Linux keeps of the
copy's flags `FIX_EFLAGS` and the rest from the frame the call came
in on, and loads the copy's selectors, so a context naming no user
segment dies there at the return. user/t_sigret.c hands back hostile
contexts on both kernels; this is the behaviour they agree on. NT is
the calling frame's, as Linux leaves it (the owner's decision of
2026-11-12; until then this cleared it): the interrupt return that
leaves with it set is made with the kernel's NT clear (IA32_FMASK),
so only ring 3 sees it.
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
/-- A selector: sixteen bits. -/
def sel (x : String) : Stmt := .choose x (.lit 65536)

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def ripCall : String := "rip = sigctx_rip(uc)"
def csCall : String := "ucs = sigctx_cs(uc)"
def ssCall : String := "uss = sigctx_ss(uc)"
def ucFlagsCall : String := "ucf = sigctx_uc_flags(uc)"
def flagsCall : String := "raw = sigctx_rflags(uc)"
def curCall : String := "cur = sigctx_frame_rflags(f)"
def regsCall : String := "sigctx_regs(f, uc)"
def enterCall : String := "sigctx_enter(f, rip, fl, cs, ss)"
def maskCall : String := "sigctx_mask(uc, mask)"

/-- Keep one flag of `from` in `fl`: `bit` is the flag's bit, a power
of two, and `x % (2 * bit) - x % bit` is `x & bit`. (The double is
one symbol with its value: a sum of two large literals under
`Expr.eval` sends the kernel's definitional check into unary
arithmetic.) -/
def keep (src name : String) (bit : Nat) : Stmt :=
  .assign "fl" (.add (.var "fl")
    (.sub (.mod (.var src) (.sym ("2 * " ++ name) (2 * bit))) (.mod (.var src) (.sym name bit))))

/-- A selector with its two low bits, the requested privilege level,
cleared: `x & ~3`. -/
def index (x : String) : Expr := .sub (.var x) (.mod (.var x) (.lit 4))

/-- `signal_frame_restore(f, uc, mask)`. -/
def restore : Stmt :=
  .block (seqs [
    .assign "ret" (.lit 0),
    .call ripCall (word "rip"),
    .call csCall (sel "ucs"),
    .call ssCall (sel "uss"),
    .call ucFlagsCall (word "ucf"),
    .assign "strict" (.sub (.mod (.var "ucf") (.sym "2 * UC_STRICT_RESTORE_SS" 8))
                           (.mod (.var "ucf") (.sym "UC_STRICT_RESTORE_SS" 4))),
    .ite (.and (.lt (.var "rip") userTop)
           (.and (.eq (index "ucs") (.sym "USER_CS - 3" 32))
             (.or (.eq (.var "strict") (.lit 0)) (.eq (index "uss") (.sym "USER_SS - 3" 24)))))
      (seqs [
        .call flagsCall (word "raw"),
        .call curCall (word "cur"),
        .assign "fl" rflagsUser,
        keep "raw" "RFLAGS_CF" 1,
        keep "raw" "RFLAGS_PF" 4,
        keep "raw" "RFLAGS_AF" 16,
        keep "raw" "RFLAGS_ZF" 64,
        keep "raw" "RFLAGS_SF" 128,
        keep "raw" "RFLAGS_TF" 256,
        keep "raw" "RFLAGS_DF" 1024,
        keep "raw" "RFLAGS_OF" 2048,
        keep "raw" "RFLAGS_RF" 65536,
        keep "raw" "RFLAGS_AC" 262144,
        keep "cur" "RFLAGS_ID" 2097152,
        keep "cur" "RFLAGS_NT" 16384,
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
      .br .tt 31,   -- 0
      .assign "ret" (.lit 0),   -- 1
      .choose "rip" (.lit 18446744073709551616),   -- 2
      .choose "ucs" (.lit 65536),   -- 3
      .choose "uss" (.lit 65536),   -- 4
      .choose "ucf" (.lit 18446744073709551616),   -- 5
      .assign "strict" (.sub (.mod (.var "ucf") (.sym "2 * UC_STRICT_RESTORE_SS" 8)) (.mod (.var "ucf") (.sym "UC_STRICT_RESTORE_SS" 4))),   -- 6
      .br (.and (.lt (.var "rip") (.sym "USER_TOP" 140737488355328)) (.and (.eq (.sub (.var "ucs") (.mod (.var "ucs") (.lit 4))) (.sym "USER_CS - 3" 32)) (.or (.eq (.var "strict") (.lit 0)) (.eq (.sub (.var "uss") (.mod (.var "uss") (.lit 4))) (.sym "USER_SS - 3" 24))))) 30,   -- 7
      .choose "raw" (.lit 18446744073709551616),   -- 8
      .choose "cur" (.lit 18446744073709551616),   -- 9
      .assign "fl" (.sym "RFLAGS_USER" 514),   -- 10
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_CF" 2)) (.mod (.var "raw") (.sym "RFLAGS_CF" 1)))),   -- 11
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_PF" 8)) (.mod (.var "raw") (.sym "RFLAGS_PF" 4)))),   -- 12
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_AF" 32)) (.mod (.var "raw") (.sym "RFLAGS_AF" 16)))),   -- 13
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_ZF" 128)) (.mod (.var "raw") (.sym "RFLAGS_ZF" 64)))),   -- 14
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_SF" 256)) (.mod (.var "raw") (.sym "RFLAGS_SF" 128)))),   -- 15
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_TF" 512)) (.mod (.var "raw") (.sym "RFLAGS_TF" 256)))),   -- 16
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_DF" 2048)) (.mod (.var "raw") (.sym "RFLAGS_DF" 1024)))),   -- 17
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_OF" 4096)) (.mod (.var "raw") (.sym "RFLAGS_OF" 2048)))),   -- 18
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_RF" 131072)) (.mod (.var "raw") (.sym "RFLAGS_RF" 65536)))),   -- 19
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "raw") (.sym "2 * RFLAGS_AC" 524288)) (.mod (.var "raw") (.sym "RFLAGS_AC" 262144)))),   -- 20
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "cur") (.sym "2 * RFLAGS_ID" 4194304)) (.mod (.var "cur") (.sym "RFLAGS_ID" 2097152)))),   -- 21
      .assign "fl" (.add (.var "fl") (.sub (.mod (.var "cur") (.sym "2 * RFLAGS_NT" 32768)) (.mod (.var "cur") (.sym "RFLAGS_NT" 16384)))),   -- 22
      .assign "cs" (.sym "USER_CS" 35),   -- 23
      .assign "ss" (.sym "USER_SS" 27),   -- 24
      .prim "sigctx_regs(f, uc)",   -- 25
      .prim "sigctx_enter(f, rip, fl, cs, ss)",   -- 26
      .prim "sigctx_mask(uc, mask)",   -- 27
      .assign "ret" (.lit 1),   -- 28
      .jmp 30,   -- 29
      .jmp 0   -- 30
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 16000 in
theorem prog_length : progL.length = 31 := by decide

/-! ## The invariant -/

/-- The flags after each `keep`: RFLAGS_USER, then one flag more of
`x`, the copy's, at a time; last ID of `y`, the calling frame's. -/
def k0 (_ : Nat) : Nat := 514
def k1 (x : Nat) : Nat := k0 x + (x % 2 - x % 1)
def k2 (x : Nat) : Nat := k1 x + (x % 8 - x % 4)
def k3 (x : Nat) : Nat := k2 x + (x % 32 - x % 16)
def k4 (x : Nat) : Nat := k3 x + (x % 128 - x % 64)
def k5 (x : Nat) : Nat := k4 x + (x % 256 - x % 128)
def k6 (x : Nat) : Nat := k5 x + (x % 512 - x % 256)
def k7 (x : Nat) : Nat := k6 x + (x % 2048 - x % 1024)
def k8 (x : Nat) : Nat := k7 x + (x % 4096 - x % 2048)
def k9 (x : Nat) : Nat := k8 x + (x % 131072 - x % 65536)
def k10 (x : Nat) : Nat := k9 x + (x % 524288 - x % 262144)
def k11 (x y : Nat) : Nat := k10 x + (y % 4194304 - y % 2097152)
def k12 (x y : Nat) : Nat := k11 x y + (y % 32768 - y % 16384)

def InvCpu (c : Cpu) : Prop :=
  (7 ≤ c.pc ∧ c.pc ≤ 29 → c.l "strict" = 4 * (c.l "ucf" / 4 % 2)) ∧
  (8 ≤ c.pc ∧ c.pc ≤ 29 → c.l "rip" < 140737488355328 ∧ c.l "ucs" - c.l "ucs" % 4 = 32 ∧
    (c.l "strict" = 0 ∨ c.l "uss" - c.l "uss" % 4 = 24)) ∧
  (c.pc = 11 → c.l "fl" = k0 (c.l "raw") ∧ c.l "fl" ≤ 514) ∧
  (c.pc = 12 → c.l "fl" = k1 (c.l "raw") ∧ c.l "fl" ≤ 515) ∧
  (c.pc = 13 → c.l "fl" = k2 (c.l "raw") ∧ c.l "fl" ≤ 519) ∧
  (c.pc = 14 → c.l "fl" = k3 (c.l "raw") ∧ c.l "fl" ≤ 535) ∧
  (c.pc = 15 → c.l "fl" = k4 (c.l "raw") ∧ c.l "fl" ≤ 599) ∧
  (c.pc = 16 → c.l "fl" = k5 (c.l "raw") ∧ c.l "fl" ≤ 727) ∧
  (c.pc = 17 → c.l "fl" = k6 (c.l "raw") ∧ c.l "fl" ≤ 983) ∧
  (c.pc = 18 → c.l "fl" = k7 (c.l "raw") ∧ c.l "fl" ≤ 2007) ∧
  (c.pc = 19 → c.l "fl" = k8 (c.l "raw") ∧ c.l "fl" ≤ 4055) ∧
  (c.pc = 20 → c.l "fl" = k9 (c.l "raw") ∧ c.l "fl" ≤ 69591) ∧
  (c.pc = 21 → c.l "fl" = k10 (c.l "raw") ∧ c.l "fl" ≤ 331735) ∧
  (c.pc = 22 → c.l "fl" = k11 (c.l "raw") (c.l "cur") ∧ c.l "fl" ≤ 2428887) ∧
  (23 ≤ c.pc ∧ c.pc ≤ 29 → c.l "fl" = k12 (c.l "raw") (c.l "cur") ∧ c.l "fl" ≤ 2445271) ∧
  (24 ≤ c.pc ∧ c.pc ≤ 29 → c.l "cs" = 35) ∧
  (25 ≤ c.pc ∧ c.pc ≤ 29 → c.l "ss" = 27)

variable {n : Nat}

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

/-- The closer for one pc, proc/exec_stack.lean's, with the one
definition of the flags' sum unfolded that the pc adds to. -/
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
        <;> (first | omega | trivial | (simp only [k0, true_and, and_true, Nat.le_refl] <;> omega) | (simp only [k1] <;> omega) | (simp only [k2] <;> omega) | (simp only [k3] <;> omega) | (simp only [k4] <;> omega) | (simp only [k5] <;> omega) | (simp only [k6] <;> omega) | (simp only [k7] <;> omega) | (simp only [k8] <;> omega) | (simp only [k9] <;> omega) | (simp only [k10] <;> omega) | (simp only [k11] <;> omega) | (simp only [k12] <;> omega))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 8) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 0 .. 8 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 8 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 12) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 8 .. 12 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 12 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 15) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 12 .. 15 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w3 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 15 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 18) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 15 .. 18 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w4 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 18 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 20) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 18 .. 20 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w5 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 20 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 22) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 20 .. 22 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w6 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 22 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 27) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 22 .. 27 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sr_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w7 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 27 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 100000) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 27 .. 31 with hp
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
    by_cases h0 : (s.cpu c).pc < 8
    · exact inv_step_w0 s c v h (by omega) h0
    by_cases h1 : (s.cpu c).pc < 12
    · exact inv_step_w1 s c v h (by omega) h1
    by_cases h2 : (s.cpu c).pc < 15
    · exact inv_step_w2 s c v h (by omega) h2
    by_cases h3 : (s.cpu c).pc < 18
    · exact inv_step_w3 s c v h (by omega) h3
    by_cases h4 : (s.cpu c).pc < 20
    · exact inv_step_w4 s c v h (by omega) h4
    by_cases h5 : (s.cpu c).pc < 22
    · exact inv_step_w5 s c v h (by omega) h5
    by_cases h6 : (s.cpu c).pc < 27
    · exact inv_step_w6 s c v h (by omega) h6
    by_cases h9 : (s.cpu c).pc < 100000
    · exact inv_step_w7 s c v h (by omega) h9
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
theorem k12_form (x y : Nat) : k12 x y = 514 + x % 2 + 4 * (x / 4 % 2) + 16 * (x / 16 % 2) + 64 * (x / 64 % 2) + 128 * (x / 128 % 2) + 256 * (x / 256 % 2) + 1024 * (x / 1024 % 2) + 2048 * (x / 2048 % 2) + 65536 * (x / 65536 % 2) + 262144 * (x / 262144 % 2) + 2097152 * (y / 2097152 % 2) + 16384 * (y / 16384 % 2) := by
  unfold k12 k11 k10 k9 k8 k7 k6 k5 k4 k3 k2 k1 k0
  have e0 : x % 2 - x % 1 = x % 2 := by omega
  have e1 : x % 8 - x % 4 = 4 * (x / 4 % 2) := by omega
  have e2 : x % 32 - x % 16 = 16 * (x / 16 % 2) := by omega
  have e3 : x % 128 - x % 64 = 64 * (x / 64 % 2) := by omega
  have e4 : x % 256 - x % 128 = 128 * (x / 128 % 2) := by omega
  have e5 : x % 512 - x % 256 = 256 * (x / 256 % 2) := by omega
  have e6 : x % 2048 - x % 1024 = 1024 * (x / 1024 % 2) := by omega
  have e7 : x % 4096 - x % 2048 = 2048 * (x / 2048 % 2) := by omega
  have e8 : x % 131072 - x % 65536 = 65536 * (x / 65536 % 2) := by omega
  have e9 : x % 524288 - x % 262144 = 262144 * (x / 262144 % 2) := by omega
  have e10 : y % 4194304 - y % 2097152 = 2097152 * (y / 2097152 % 2) := by omega
  have e11 : y % 32768 - y % 16384 = 16384 * (y / 16384 % 2) := by omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

/-- A word that is RFLAGS_USER and twelve bits: which of its bits are
set. -/
theorem flag_bits (b0 b2 b4 b6 b7 b8 b10 b11 b16 b18 b21 b14 f : Nat)
    (h0 : b0 ≤ 1) (h2 : b2 ≤ 1) (h4 : b4 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1) (h8 : b8 ≤ 1)
    (h10 : b10 ≤ 1) (h11 : b11 ≤ 1) (h16 : b16 ≤ 1) (h18 : b18 ≤ 1) (h21 : b21 ≤ 1) (h14 : b14 ≤ 1)
    (hf : f = 514 + b0 + 4 * b2 + 16 * b4 + 64 * b6 + 128 * b7 + 256 * b8 + 1024 * b10 + 2048 * b11
      + 65536 * b16 + 262144 * b18 + 2097152 * b21 + 16384 * b14) :
    f < 4194304 ∧ f / 512 % 2 = 1 ∧ f / 2 % 2 = 1 ∧ f / 4096 % 2 = 0 ∧ f / 8192 % 2 = 0 ∧
    f / 131072 % 2 = 0 ∧ f / 524288 % 2 = 0 ∧
    f / 1048576 % 2 = 0 ∧ f / 8 % 2 = 0 ∧ f / 32 % 2 = 0 ∧ f / 32768 % 2 = 0 ∧
    f % 2 = b0 ∧ f / 4 % 2 = b2 ∧ f / 16 % 2 = b4 ∧ f / 64 % 2 = b6 ∧ f / 128 % 2 = b7 ∧
    f / 256 % 2 = b8 ∧ f / 1024 % 2 = b10 ∧ f / 2048 % 2 = b11 ∧ f / 65536 % 2 = b16 ∧
    f / 262144 % 2 = b18 ∧ f / 2097152 % 2 = b21 ∧ f / 16384 % 2 = b14 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    omega

/-- The frame's privileged words, whatever the user's copy holds:
an instruction pointer in the user half, ring 3's selectors, and
flags with IF and the reserved bit 1 set, IOPL 0, no VM, VIF or VIP,
nothing from bit 22 up, bits 3, 5 and 15 clear, the ten flags of
Linux's FIX_EFLAGS as the copy has them, and ID and NT as the frame
the call came in on has them. -/
theorem restore_user (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 26) :
    (s.cpu c).l "rip" < 140737488355328 ∧ (s.cpu c).l "cs" = 35 ∧ (s.cpu c).l "ss" = 27 ∧
    (s.cpu c).l "fl" < 2 ^ 22 ∧
    bit ((s.cpu c).l "fl") 9 = 1 ∧ bit ((s.cpu c).l "fl") 1 = 1 ∧
    bit ((s.cpu c).l "fl") 12 = 0 ∧ bit ((s.cpu c).l "fl") 13 = 0 ∧
    bit ((s.cpu c).l "fl") 17 = 0 ∧
    bit ((s.cpu c).l "fl") 19 = 0 ∧ bit ((s.cpu c).l "fl") 20 = 0 ∧
    bit ((s.cpu c).l "fl") 3 = 0 ∧ bit ((s.cpu c).l "fl") 5 = 0 ∧
    bit ((s.cpu c).l "fl") 15 = 0 ∧
    (∀ k, k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 10 ∨ k = 11 ∨ k = 16 ∨ k = 18 →
      bit ((s.cpu c).l "fl") k = bit ((s.cpu c).l "raw") k) ∧
    bit ((s.cpu c).l "fl") 21 = bit ((s.cpu c).l "cur") 21 ∧
    bit ((s.cpu c).l "fl") 14 = bit ((s.cpu c).l "cur") 14 := by
  have hc := restore_inv n h c
  simp only [InvCpu] at hc
  simp only [hs, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
             and_false, true_implies, false_implies, implies_true, and_self, or_self,
             or_false, false_or, or_true, true_or] at hc
  obtain ⟨_, ⟨h1, _, _⟩, ⟨h3, _⟩, h4, h5⟩ := hc
  rw [k12_form] at h3
  have B := flag_bits _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h3
  obtain ⟨q0, q1, q2, q3, q4, q6, q7, q8, q9, q10, q11, r0, r2, r4, r6, r7, r8, r10, r11,
    r16, r18, r21, r14⟩ := B
  simp only [bit, Nat.reducePow]
  refine ⟨h1, h4, h5, q0, q1, q2, q3, q4, q6, q7, q8, q9, q10, q11, ?_, r21, r14⟩
  intro k hk
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk <;>
    (subst hk; simp only [Nat.reducePow, Nat.div_one]; first | assumption | omega)

/-- Nothing of the thread's frame is written, and no mask handed
back, for a context that is refused: an instruction pointer at or
above USER_TOP, a code selector whose index is not USER_CS's, or,
when uc_flags has UC_STRICT_RESTORE_SS (bit 2), a stack selector
whose index is not USER_SS's. -/
theorem write_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 25 ∨ (s.cpu c).pc = 26 ∨ (s.cpu c).pc = 27) :
    (s.cpu c).l "rip" < 140737488355328 ∧ (s.cpu c).l "ucs" - (s.cpu c).l "ucs" % 4 = 32 ∧
    (bit ((s.cpu c).l "ucf") 2 = 0 ∨ (s.cpu c).l "uss" - (s.cpu c).l "uss" % 4 = 24) := by
  have hc := restore_inv n h c
  simp only [bit, Nat.reducePow]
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
  pc_cases (s.cpu c).pc : 31 with hp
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
