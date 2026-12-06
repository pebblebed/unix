-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# arch/x86_64/hal/sigframe.lean

Where a signal's frame goes. A handler is entered through a frame the
kernel writes on a user stack (hal/signal.c: Linux's `struct
rt_sigframe` with the FXSAVE image above it). Its address is the one
user address no system call names: the kernel computes it from the
interrupted stack pointer or the alternate stack's top, both of which
ring 3 chose, when the thread returns to ring 3. So the check on it
is outside the dispatcher's proof (syscall/INVARIANTS.md), and until
this module it was four comparisons in trusted C that had to be right
about unsigned wrap-around.

`signal_frame_put(sp, ...)` is that placement and the copy out, in
`model/Lang.lean`, proved against `model/Sem.lean`, and printed to
`sigframe.c` by `sigframe_gen.lean`. From `sp`, any 64-bit value:

    fp  = (sp - FPU_AREA_SIZE) rounded down to 64       the image
    fr  = (fp - RT_SIGFRAME_SIZE) rounded down to 16, less 8
                                                         the frame, as after a call
    end = fp + FPU_AREA_SIZE

with each subtraction made only after the comparison that says it
does not wrap, and the placement refused (the result 0) when one
would, or when `end` is above USER_TOP. Rounding down is written
`x - x % 64`, which is `x & ~63`. Then a trusted primitive composes
the frame in a kernel buffer (it is given `fr` and `fp` as numbers
and touches no user memory), and the buffer is copied out in the one
shape syscall/ucopy.lean's bodies use: `u = fr`, `len = end - fr`,
`left = uaccess_copy_out((void *)u, buf, len)`. The result is `fr`,
which is never 0, or 0 on a fault.

## What is proved

In every reachable state of any number of CPUs, under any `sp`:

* `frame_within`: at the copy, `u + len ≤ sp`, `sp ≤ u + FRAME_SPAN`
  (1038: the frame is below the stack pointer and within that many
  bytes of it), `u + len ≤ USER_TOP`, `len ≤ SIGFRAME_MAX` (1032, the
  kernel buffer), and `8 ≤ u`.
* `frame_layout`: at the fill and at the copy, `fr + RT_SIGFRAME_SIZE
  + 8 ≤ fp` (the frame's three structures end below the image),
  `fp + FPU_AREA_SIZE = end`, `end - fr ≤ SIGFRAME_MAX` (the image's
  512 bytes at `buf + (fp - fr)` end inside the buffer), `fp % 64 =
  0` and `fr % 16 = 8`.
* `no_wrap` is part of the invariant: at each subtraction its
  subtrahend is at most its minuend, and every sum is at most `sp`
  or USER_TOP + 1, so the C computes what the model does.

The program has no shared memory, so it is store-free and the
theorems hold under x86-TSO as under SC (`frame_within_tso`).

## The check is the old one

The trusted C computed the three values with wrapping arithmetic and
refused when `fp > sp || fr > fp || end > USER_TOP || end - fr >
SIGFRAME_MAX`. For 64-bit `sp` the two refuse the same placements:
`sp - 512` wraps exactly when `sp < 512`, and then the rounded value
is above `sp`; `fp - 440` wraps exactly when `fp < 440`, and then, or
when the rounded difference is below 8, `fr` is above `fp`; `end`
cannot wrap once `fp ≤ sp - 512`; and the last comparison never held.
So no behaviour changes, and test/diff's frame line (user/t_fault.c:
a handler on a stack with no access) is the same before and after.

## What is read, not proved

* `sp` is what hal/signal.c computes (`alt_sp + alt_size` or `rsp -
  128`, wrapping: any value is covered).
* The call's text passes `u` and `len`; `buf` is the caller's
  SIGFRAME_MAX bytes, mapped; `signal_frame_fill` writes only `buf`,
  the frame at its start and the image at `fp - fr`.
* The numbers: RT_SIGFRAME_SIZE is `sizeof(struct rt_sigframe)` and
  SIGFRAME_MAX the buffer (static asserts in hal/signal.c and
  hal/sigframe_prims.h); USER_TOP is boot/layout.h's.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.Sigframe
open Model

/-! ## The program -/

def fpuSize : Expr := .sym "FPU_AREA_SIZE" 512
def frameSize : Expr := .sym "RT_SIGFRAME_SIZE" 440
def userTop : Expr := .sym "USER_TOP" (2 ^ 47)

def USER_TOP : Nat := 2 ^ 47
def SIGFRAME_MAX : Nat := 1032
def FRAME_SPAN : Nat := 1038

def fillCall : String := "signal_frame_fill(buf, f, t, d, fr, fp)"
def copyCall : String := "left = uaccess_copy_out((void *)u, buf, len)"

/-- `x` rounded down to a multiple of `a`: `x & ~(a - 1)`. -/
def roundDown (x : String) (a : Nat) : Expr := .sub (.var x) (.mod (.var x) (.lit a))

/-- The placement and the copy. -/
def framePut : Stmt :=
  .seq (.assign "ret" (.lit 0))
  (.ite (.lt (.sub fpuSize (.lit 1)) (.var "sp"))
    (.seq (.assign "a" (.sub (.var "sp") fpuSize))
    (.seq (.assign "fp" (roundDown "a" 64))
    (.ite (.lt (.sub frameSize (.lit 1)) (.var "fp"))
      (.seq (.assign "b" (.sub (.var "fp") frameSize))
      (.seq (.assign "b" (roundDown "b" 16))
      (.ite (.lt (.lit 7) (.var "b"))
        (.seq (.assign "fr" (.sub (.var "b") (.lit 8)))
        (.seq (.assign "end" (.add (.var "fp") fpuSize))
        (.ite (.lt (.var "end") (.add userTop (.lit 1)))
          (.seq (.call fillCall .skip)
          (.seq (.assign "u" (.var "fr"))
          (.seq (.assign "len" (.sub (.var "end") (.var "fr")))
          (.seq (.call copyCall (.choose "left" (.lit 2)))
                (.ite (.eq (.var "left") (.lit 0)) (.assign "ret" (.var "fr")) .skip)))))
          .skip)))
        .skip)))
      .skip)))
    .skip)

/-- What every CPU in the proof runs, forever: any `sp`, then the
body. -/
def test : Stmt :=
  .«while» .tt (.seq (.choose "sp" (.lit (2 ^ 64))) framePut)

def prog : List Instr := compile test 0

theorem prog_eq : prog =
    [
      .br .tt 24,   -- 0
      .choose "sp" (.lit 18446744073709551616),   -- 1
      .assign "ret" (.lit 0),   -- 2
      .br (.lt (.sub (.sym "FPU_AREA_SIZE" 512) (.lit 1)) (.var "sp")) 23,   -- 3
      .assign "a" (.sub (.var "sp") (.sym "FPU_AREA_SIZE" 512)),   -- 4
      .assign "fp" (.sub (.var "a") (.mod (.var "a") (.lit 64))),   -- 5
      .br (.lt (.sub (.sym "RT_SIGFRAME_SIZE" 440) (.lit 1)) (.var "fp")) 22,   -- 6
      .assign "b" (.sub (.var "fp") (.sym "RT_SIGFRAME_SIZE" 440)),   -- 7
      .assign "b" (.sub (.var "b") (.mod (.var "b") (.lit 16))),   -- 8
      .br (.lt (.lit 7) (.var "b")) 21,   -- 9
      .assign "fr" (.sub (.var "b") (.lit 8)),   -- 10
      .assign "end" (.add (.var "fp") (.sym "FPU_AREA_SIZE" 512)),   -- 11
      .br (.lt (.var "end") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) 20,   -- 12
      .assign "u" (.var "fr"),   -- 13
      .assign "len" (.sub (.var "end") (.var "fr")),   -- 14
      .choose "left" (.lit 2),   -- 15
      .br (.eq (.var "left") (.lit 0)) 19,   -- 16
      .assign "ret" (.var "fr"),   -- 17
      .jmp 19,   -- 18
      .jmp 20,   -- 19
      .jmp 21,   -- 20
      .jmp 22,   -- 21
      .jmp 23,   -- 22
      .jmp 0   -- 23
    ] := by
  decide

/-! ## The sites -/

def siteFill : Nat := 13    -- signal_frame_fill(buf, f, t, d, fr, fp)
def siteCopy : Nat := 15    -- left = uaccess_copy_out((void *)u, buf, len)

theorem sites_are_calls :
    prog[siteFill]? = some (.assign "u" (.var "fr")) ∧
    prog[siteCopy - 1]? = some (.assign "len" (.sub (.var "end") (.var "fr"))) ∧
    prog[siteCopy]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

/-- The placement's bookkeeping, by pc (prog_eq). `sp` is not
written from the choice to the loop's end. Each subtraction is
reached under the comparison that keeps it from wrapping (4, 7, 10,
14); from the image's placement on `fp` is a multiple of 64 at most
575 below `sp`; from the frame's on `fr` is 8 past a multiple of 16
and between 448 and 463 below `fp`; and past the last comparison
`end` is at most USER_TOP. -/
def InvCpu (c : Cpu) : Prop :=
  (c.pc = 4 → 512 ≤ c.l "sp") ∧
  (c.pc = 5 → c.l "a" + 512 = c.l "sp") ∧
  (6 ≤ c.pc ∧ c.pc ≤ 18 →
     c.l "fp" + 512 ≤ c.l "sp" ∧ c.l "sp" ≤ c.l "fp" + 575 ∧ c.l "fp" % 64 = 0) ∧
  (c.pc = 7 → 440 ≤ c.l "fp") ∧
  (c.pc = 8 → c.l "b" + 440 = c.l "fp") ∧
  (9 ≤ c.pc ∧ c.pc ≤ 10 →
     c.l "b" + 440 ≤ c.l "fp" ∧ c.l "fp" ≤ c.l "b" + 455 ∧ c.l "b" % 16 = 0) ∧
  (c.pc = 10 → 8 ≤ c.l "b") ∧
  (11 ≤ c.pc ∧ c.pc ≤ 18 →
     c.l "fr" + 448 ≤ c.l "fp" ∧ c.l "fp" ≤ c.l "fr" + 463 ∧ c.l "fr" % 16 = 8) ∧
  (12 ≤ c.pc ∧ c.pc ≤ 18 → c.l "end" = c.l "fp" + 512) ∧
  (13 ≤ c.pc ∧ c.pc ≤ 18 → c.l "end" ≤ 2 ^ 47) ∧
  (14 ≤ c.pc ∧ c.pc ≤ 15 → c.l "u" = c.l "fr") ∧
  (c.pc = 15 → c.l "len" + c.l "fr" = c.l "end")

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

/-- The closer for one pc, files/rw.lean's. -/
macro "sf_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      simp only [step, prog_eq, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self] at $hi:ident
      (try split)
        <;> (try simp only [InvCpu,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self])
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false, and_true,
                            true_and, Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] at *)
        <;> (try split)
        <;> omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_cpu (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 24 with hp
  all_goals first
    | (have hi := h c
       simp only [InvCpu] at hi
       sf_closer hp hi)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    exact inv_step_cpu s c v h
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU
satisfies the invariant: no subtraction wraps (`no_wrap`). -/
theorem no_wrap (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-- Read one pc's facts out of the invariant. -/
macro "at_pc " hc:ident hs:ident : tactic =>
  `(tactic| (
      simp only [InvCpu, siteFill, siteCopy] at $hc:ident $hs:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self,
                 Nat.reducePow] at $hc:ident
      simp only [USER_TOP, SIGFRAME_MAX, FRAME_SPAN, Nat.reducePow]
      omega))

/-- The copy out: the range asked for is below `sp` and within
FRAME_SPAN bytes of it, ends at or below USER_TOP, is no longer than
the kernel buffer, and does not begin at 0. -/
theorem frame_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteCopy) :
    (s.cpu c).l "u" + (s.cpu c).l "len" ≤ (s.cpu c).l "sp" ∧
    (s.cpu c).l "sp" ≤ (s.cpu c).l "u" + FRAME_SPAN ∧
    (s.cpu c).l "u" + (s.cpu c).l "len" ≤ USER_TOP ∧
    (s.cpu c).l "len" ≤ SIGFRAME_MAX ∧ 8 ≤ (s.cpu c).l "u" := by
  have hc := no_wrap n h c
  at_pc hc hs

/-- The layout the fill is given and the copy moves: the frame's
structures end below the image, the image ends at `end`, all of it
inside SIGFRAME_MAX bytes from `fr`, aligned as the ABI wants. -/
theorem frame_layout (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteFill ∨ (s.cpu c).pc = siteCopy) :
    (s.cpu c).l "fr" + 440 + 8 ≤ (s.cpu c).l "fp" ∧
    (s.cpu c).l "fp" + 512 = (s.cpu c).l "end" ∧
    (s.cpu c).l "end" ≤ (s.cpu c).l "fr" + SIGFRAME_MAX ∧
    (s.cpu c).l "fp" % 64 = 0 ∧ (s.cpu c).l "fr" % 16 = 8 := by
  have hc := no_wrap n h c
  rcases hs with hs | hs
  · at_pc hc hs
  · at_pc hc hs

/-- info: 'Arch.Sigframe.frame_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_within
/-- info: 'Arch.Sigframe.frame_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_layout

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-- The copy's range under x86 total store order, by reduction: with
no store there is nothing to buffer. -/
theorem frame_within_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hs : (T.cpu c).pc = siteCopy) :
    (T.cpu c).l "u" + (T.cpu c).l "len" ≤ (T.cpu c).l "sp" ∧
    (T.cpu c).l "sp" ≤ (T.cpu c).l "u" + FRAME_SPAN ∧
    (T.cpu c).l "u" + (T.cpu c).l "len" ≤ USER_TOP ∧
    (T.cpu c).l "len" ≤ SIGFRAME_MAX ∧ 8 ≤ (T.cpu c).l "u" :=
  frame_within n (ReachT_storeFree prog_storeFree h).1 c hs

/-- info: 'Arch.Sigframe.frame_within_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_within_tso

/-! ## The calls -/

def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The body's two calls: the fill, which is given numbers, and the
one copy. -/
theorem calls_eq : callTexts framePut = [fillCall, copyCall] := by decide

end Arch.Sigframe
