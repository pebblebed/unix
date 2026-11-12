-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# arch/x86_64/hal/trap.lean

The exception and interrupt dispatch, `intr_dispatch(f)`, which
hal/entry.S calls with the frame it built. Until this module the
function was trusted C in hal/trap.c, read beside hal/entry.lean's
`fault_lands`, whose hypothesis `hd` says what the dispatch does to
the frame of a page fault in ring 0. It is here, in
`model/Lang.lean`, proved against `model/Sem.lean`, and printed to
`trap.c` by `trap_gen.lean`. The exception names, trap_frame_print,
the handler table and intr_register stay trusted C
(hal/trap_glue.c), behind the calls' texts.

## The dispatch

    ring = f->cs & 3; vec = f->vector
    from ring 3: fpu_user_entered()     before any handler can switch
    fn = intr_handlers[vec]
    a handler:              fn(f); return
    an exception (vec < FIRST_EXTERNAL):
      from ring 3:          user_fault(f); return
      a page fault:         fixed = uaccess_fixup(f); a landing: return
      otherwise:            smp_stop_others(); the dump; panic
    an external vector with no handler: reported

## The calls that may write the frame

Three calls are handed `f` writable: `fn(f)`, `user_fault(f)` and
`uaccess_fixup(f)`. Each is modelled by a body that records it in
the ghost local `w` (1, 2, 3: the writer of this round), so the
proofs see which of them was made; `trap_frame_print(f)` takes a
`const struct trap_frame *`, and the other calls are not given the
frame. `panic` does not return: its body is a loop that never exits.

## What is proved

For any number of CPUs, from any state in which every CPU is at the
top of the loop:

* `writer_calls`: `fn(f)` is called only with a handler registered;
  `user_fault(f)` only with none, for an exception from ring 3; and
  `uaccess_fixup(f)` only with none, for a page fault from ring 0
  (the vector VECTOR_PF).
* `dispatch_post`: a CPU at the body's end holds `Post`: the round
  made exactly one of the four, each on its own path: the handler,
  user_fault, uaccess_fixup with a landing, or none for an external
  vector with no handler.
* `kernel_fault`: so a round with no handler, a vector below
  FIRST_EXTERNAL and a frame of ring 0 returns only as a page fault
  that uaccess_fixup landed, and uaccess_fixup was the one call made
  that may write the frame. With hal/uaccess_fixup.lean (its one
  frame write is `f->rip = land`, `calls_eq`, with `land` the
  table's landing, `walk_is_fixup`), that is the frame
  hal/entry.lean's `fault_lands` supposes, `hd`.
* `panic_held`: and every other such exception is at the panic, with
  no writer but an unlanded uaccess_fixup at a page fault; the panic
  never ends the round (`panic_stays`).
* The program writes no shared word (`prog_storeFree`).

## What is read, not proved

* The texts of the calls (hal/trap_prims.h, hal/trap_glue.c,
  hal/user.h, hal/fpu.h, hal/smp.h): `ring = f->cs & 3` and
  `vec = f->vector` read the frame entry.S built; `fn =
  intr_handlers[vec]` reads the table intr_register writes at
  bring-up; the calls not given `f` do not write the frame; panic
  does not return.
* That the frame is written only through the pointer handed to the
  three writers (the C compiler, the trusted callees' contracts).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.Trap
open Model

def firstExternal : Expr := .sym "FIRST_EXTERNAL" 32
def vectorPF : Expr := .sym "VECTOR_PF" 14

def ringCall : String := "ring = f->cs & 3"
def vecCall : String := "vec = f->vector"
def fpuCall : String := "fpu_user_entered()"
def fnLoadCall : String := "fn = intr_handlers[vec]"
def fnCall : String := "fn(f)"
def userCall : String := "user_fault(f)"
def fixupCall : String := "fixed = uaccess_fixup(f)"
def stopCall : String := "smp_stop_others()"
def dumpCall : String :=
  "printk_nolock(\"\\npanic: exception %lu (%s)\\n\", vec, trap_exception_name(vec))"
def printCall : String := "trap_frame_print(f)"
def panicCall : String := "panic(\"unhandled exception\")"
def strayCall : String := "printk(\"unexpected interrupt: vector %lu\\n\", vec)"

def any (x : String) (b : Nat) : Stmt := .choose x (.lit b)

/-- A call that may write the frame, recorded in the ghost `w`. -/
def writer (text : String) (k : Nat) : Stmt := .call text (.ghost (.assign "w" (.lit k)))

def dispatchBody : Stmt := .block (
  .seq (.ghost (.assign "w" (.lit 0)))
  (.seq (.call ringCall (any "ring" 4))
  (.seq (.call vecCall (any "vec" (2 ^ 64)))
  (.seq (.ite (.eq (.var "ring") (.lit 3)) (.call fpuCall .skip) .skip)
  (.seq (.call fnLoadCall (any "fn" (2 ^ 64)))
  (.seq (.ite (.ne (.var "fn") (.lit 0)) (.seq (writer fnCall 1) .ret) .skip)
  (.ite (.lt (.var "vec") firstExternal)
    (.seq (.ite (.eq (.var "ring") (.lit 3)) (.seq (writer userCall 2) .ret) .skip)
    (.seq (.ite (.eq (.var "vec") vectorPF)
       (.seq (.call fixupCall (.seq (any "fixed" 2) (.ghost (.assign "w" (.lit 3)))))
         (.ite (.eq (.var "fixed") (.lit 1)) .ret .skip))
       .skip)
    (.seq (.call stopCall .skip)
    (.seq (.call dumpCall .skip)
    (.seq (.call printCall .skip)
    (.call panicCall (.«while» .tt .skip)))))))
    (.call strayCall .skip))))))))

/-- What every CPU in the proof runs, forever: the dispatch, under
any frame, vector, handler and fix-up answer (the calls' results). -/
def test : Stmt := .«while» .tt dispatchBody

def prog : List Instr := compile test 0

theorem prog_eq : prog =
    [
      .br .tt 27,   -- 0
      .assign "w" (.lit 0),   -- 1
      .choose "ring" (.lit 4),   -- 2
      .choose "vec" (.lit 18446744073709551616),   -- 3
      .br (.eq (.var "ring") (.lit 3)) 6,   -- 4
      .jmp 6,   -- 5
      .choose "fn" (.lit 18446744073709551616),   -- 6
      .br (.ne (.var "fn") (.lit 0)) 11,   -- 7
      .assign "w" (.lit 1),   -- 8
      .jmp 26,   -- 9
      .jmp 11,   -- 10
      .br (.lt (.var "vec") (.sym "FIRST_EXTERNAL" 32)) 26,   -- 11
      .br (.eq (.var "ring") (.lit 3)) 16,   -- 12
      .assign "w" (.lit 2),   -- 13
      .jmp 26,   -- 14
      .jmp 16,   -- 15
      .br (.eq (.var "vec") (.sym "VECTOR_PF" 14)) 23,   -- 16
      .choose "fixed" (.lit 2),   -- 17
      .assign "w" (.lit 3),   -- 18
      .br (.eq (.var "fixed") (.lit 1)) 22,   -- 19
      .jmp 26,   -- 20
      .jmp 22,   -- 21
      .jmp 23,   -- 22
      .br .tt 25,   -- 23
      .jmp 23,   -- 24
      .jmp 26,   -- 25
      .jmp 0   -- 26
    ] := by
  decide

/-! ## The invariant

The pcs that matter (prog_eq): 8 is `fn(f)`, 13 `user_fault(f)`, 17
and 18 `uaccess_fixup(f)` (its answer, then its record), 23 and 24
the panic's loop, 26 the body's end. 10, 15, 21 and 25 are the jumps
that end a branch after a `return` or the panic, and no CPU is there.
-/

/-- No handler, an exception, not from ring 3: the path of `hd`. -/
def KX (c : Cpu) : Prop := c.l "fn" = 0 ∧ c.l "vec" < 32 ∧ c.l "ring" ≠ 3

/-- At the panic: the path of `hd`, with no writer but an unlanded
fix-up at a page fault. -/
def Panic (c : Cpu) : Prop :=
  KX c ∧ ((c.l "vec" = 14 ∧ c.l "w" = 3 ∧ c.l "fixed" ≠ 1) ∨ (c.l "vec" ≠ 14 ∧ c.l "w" = 0))

/-- What the body returns with: exactly one writer, each on its own
path, or none for an external vector with no handler. -/
def Post (c : Cpu) : Prop :=
  (c.l "w" = 1 ∧ c.l "fn" ≠ 0) ∨
  (c.l "w" = 2 ∧ c.l "fn" = 0 ∧ c.l "vec" < 32 ∧ c.l "ring" = 3) ∨
  (c.l "w" = 3 ∧ KX c ∧ c.l "vec" = 14 ∧ c.l "fixed" = 1) ∨
  (c.l "w" = 0 ∧ c.l "fn" = 0 ∧ 32 ≤ c.l "vec")

/-- The dispatch's bookkeeping, by pc (prog_eq). -/
def InvCpu (c : Cpu) : Prop :=
  (2 ≤ c.pc ∧ c.pc ≤ 7 → c.l "w" = 0) ∧
  (c.pc = 8 → c.l "w" = 0 ∧ c.l "fn" ≠ 0) ∧
  (c.pc = 9 → c.l "w" = 1 ∧ c.l "fn" ≠ 0) ∧
  (c.pc = 11 → c.l "w" = 0 ∧ c.l "fn" = 0) ∧
  (c.pc = 12 → c.l "w" = 0 ∧ c.l "fn" = 0 ∧ c.l "vec" < 32) ∧
  (c.pc = 13 → c.l "w" = 0 ∧ c.l "fn" = 0 ∧ c.l "vec" < 32 ∧ c.l "ring" = 3) ∧
  (c.pc = 14 → c.l "w" = 2 ∧ c.l "fn" = 0 ∧ c.l "vec" < 32 ∧ c.l "ring" = 3) ∧
  (c.pc = 16 → c.l "w" = 0 ∧ KX c) ∧
  (17 ≤ c.pc ∧ c.pc ≤ 18 → c.l "w" = 0 ∧ KX c ∧ c.l "vec" = 14) ∧
  (c.pc = 19 → c.l "w" = 3 ∧ KX c ∧ c.l "vec" = 14) ∧
  (c.pc = 20 → c.l "w" = 3 ∧ KX c ∧ c.l "vec" = 14 ∧ c.l "fixed" = 1) ∧
  (c.pc = 22 → c.l "w" = 3 ∧ KX c ∧ c.l "vec" = 14 ∧ c.l "fixed" ≠ 1) ∧
  (23 ≤ c.pc ∧ c.pc ≤ 24 → Panic c) ∧
  (c.pc = 10 ∨ c.pc = 15 ∨ c.pc = 21 ∨ c.pc = 25 → False) ∧
  (c.pc = 26 → Post c)

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

/-- A step of CPU `k` leaves every other CPU as it was. -/
theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

/-- One step of the stepping CPU keeps its clauses. -/
theorem inv_step_cpu (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s) :
    InvCpu ((step prog s c v).cpu c) := by
  have hi := h c
  by_cases hlt : (s.cpu c).pc < 27
  · pc_cases (s.cpu c).pc : 27 with hp
    all_goals first
      | (exfalso; omega)
      | (simp only [InvCpu, hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                    and_false, true_implies, false_implies, implies_true, and_self, or_false,
                    false_or, or_true, true_or] at hi
         all_goals step_simp hp prog_eq
         all_goals (try split)
           <;> simp only [InvCpu, upd_same, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff,
                          true_and, and_true, false_and, and_false, true_implies, false_implies,
                          implies_true, and_self, or_false, false_or, or_true, true_or]
           <;> (try simp only [upd_apply, String.reduceEq, ite_false, ite_true, KX, Panic, Post,
                               Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
                               Bool.not_eq_true, Bool.decide_eq_false, not_and, Nat.not_lt,
                               ne_eq] at *)
           <;> first
             | omega
             | (simp_all; done)
             | (rename_i hb; have hb' := of_decide_eq_true hb; first | omega | (simp_all; done))
             | (rename_i hb; have hb' := of_decide_eq_false hb; first | omega | (simp_all; done)))
  · step_halted prog prog_eq hi (s.cpu c).pc

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · rw [hck]; exact inv_step_cpu s k v h
  · rw [step_other s k c v hck]; exact h c

theorem inv_start {s0 : Sys n} (h0 : ∀ c, (s0.cpu c).pc = 0) : Inv s0 := by
  intro c
  simp [InvCpu, h0 c]

theorem inv_reach {s0 s : Sys n} (h0 : ∀ c, (s0.cpu c).pc = 0) (h : Reach prog s0 s) : Inv s :=
  Reach.inv (P := Inv) (inv_start h0) (fun s k v hs => inv_step s k v hs) h

/-! ## The theorems -/

/-- The three calls that may write the frame are each made on their
own path only: `fn(f)` (pc 8) with a handler; `user_fault(f)` (pc 13)
with none, for an exception from ring 3; `uaccess_fixup(f)` (pc 17)
with none, for a page fault from ring 0. -/
theorem writer_calls {s0 s : Sys n} (h0 : ∀ c, (s0.cpu c).pc = 0) (h : Reach prog s0 s)
    (c : Fin n) :
    ((s.cpu c).pc = 8 → (s.cpu c).l "fn" ≠ 0) ∧
    ((s.cpu c).pc = 13 → (s.cpu c).l "fn" = 0 ∧ (s.cpu c).l "vec" < 32 ∧
       (s.cpu c).l "ring" = 3) ∧
    ((s.cpu c).pc = 17 → KX (s.cpu c) ∧ (s.cpu c).l "vec" = 14) := by
  have hc := inv_reach h0 h c
  simp only [InvCpu] at hc
  obtain ⟨_, h8, _, _, _, h13, _, _, h17, _⟩ := hc
  exact ⟨fun hp => (h8 hp).2, fun hp => (h13 hp).2,
         fun hp => ((h17 ⟨by omega, by omega⟩).2)⟩

/-- A CPU at the body's end has made exactly one writer's call, on
that writer's path, or none for an external vector. -/
theorem dispatch_post {s0 s : Sys n} (h0 : ∀ c, (s0.cpu c).pc = 0) (h : Reach prog s0 s)
    (c : Fin n) (hpc : (s.cpu c).pc = 26) : Post (s.cpu c) := by
  have hc := inv_reach h0 h c
  simp only [InvCpu] at hc
  exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hpc

/-- `hd`'s path: a round with no handler, a vector below
FIRST_EXTERNAL and a frame of ring 0 returns only as a page fault
(VECTOR_PF) that uaccess_fixup landed, and uaccess_fixup is the one
call made in it that may write the frame (`w = 3`). -/
theorem kernel_fault {s0 s : Sys n} (h0 : ∀ c, (s0.cpu c).pc = 0) (h : Reach prog s0 s)
    (c : Fin n) (hpc : (s.cpu c).pc = 26) (hk : KX (s.cpu c)) :
    (s.cpu c).l "w" = 3 ∧ (s.cpu c).l "vec" = 14 ∧ (s.cpu c).l "fixed" = 1 := by
  have hp := dispatch_post h0 h c hpc
  simp only [Post, KX] at hp hk
  omega

/-- Every other exception on that path is at the panic, with no
writer made but an unlanded uaccess_fixup at a page fault. -/
theorem panic_held {s0 s : Sys n} (h0 : ∀ c, (s0.cpu c).pc = 0) (h : Reach prog s0 s)
    (c : Fin n) (hpc : 23 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 24) : Panic (s.cpu c) := by
  have hc := inv_reach h0 h c
  simp only [InvCpu] at hc
  exact hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hpc

/-- The panic does not end the round: a CPU in its loop is there
after any step. -/
theorem panic_stays (s : Sys n) (k c : Fin n) (v : Nat)
    (hpc : 23 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 24) :
    23 ≤ ((step prog s k v).cpu c).pc ∧ ((step prog s k v).cpu c).pc ≤ 24 := by
  by_cases hck : c = k
  · subst hck
    have hp : (s.cpu c).pc = 23 ∨ (s.cpu c).pc = 24 := by omega
    rcases hp with hp | hp
    · step_simp hp prog_eq
      simp
    · step_simp hp prog_eq
      simp
  · rw [step_other s k c v hck]; exact hpc

/-- info: 'Arch.Trap.kernel_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_fault
/-- info: 'Arch.Trap.writer_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms writer_calls
/-- info: 'Arch.Trap.panic_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms panic_held
/-- info: 'Arch.Trap.panic_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms panic_stays

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-! ## The calls -/

def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The calls, in the order of the text; the frame's writers are
`fnCall`, `userCall` and `fixupCall`. -/
theorem calls_eq : callTexts dispatchBody =
    [ringCall, vecCall, fpuCall, fnLoadCall, fnCall, userCall, fixupCall, stopCall, dumpCall,
     printCall, panicCall, strayCall] := by decide

end Arch.Trap
