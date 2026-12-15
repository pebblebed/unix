-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# arch/x86_64/hal/uaccess_wrap.lean

The two copy wrappers, `uaccess_copy_in` and `uaccess_copy_out`: the
last C between a body that asks for a copy (syscall/ucopy.lean,
hal/sigframe.lean) and the raw routines hal/uaccess.lean models.
Written in `model/Lang.lean`, proved against `model/Sem.lean`, and
printed to `uaccess_wrap.c` by `uaccess_wrap_gen.lean`.

Each is the raw routine between the enter and the leave (preemption
off and the calling thread's space installed for its length:
hal/user.c, trusted), in a loop. A copy out, since copy-on-write:
the kernel's write to a shared page faults at the site as a user's
would, the raw routine reports a residue, and the wrapper, out of
the preemption-off window again, asks vm to make every page of the
range the thread's own (`uaccess_fault_in`: vm/space.h,
`space_fault_in`) and copies again, whole. A copy in, since PLAN.md's
m5b: a page of private anonymous memory has no present entry until
its first touch, the kernel's read of one faults at the site as a
user's would, and the wrapper asks vm to give every page of the
source what a read fault gives it (`uaccess_fault_in_read`) and
copies again, whole. One loop, `copyLoop`, with the raw call and the
fault-in as its two parameters. The tries are bounded by
UACCESS_COW_TRIES; past it, or when vm refuses (the fault is the
program's), or when the thread has no space or its caller had
preemption off, the residue is returned as any fault's.

## What is proved

In every reachable state of any number of CPUs, whatever the raw
routines, the leave and vm answer:

* `raw_calls_bounded`, `raw_in_calls_bounded`: a CPU at a copy's raw
  call has made at most UACCESS_COW_TRIES calls before it in this
  copy, and one that has left the loop at most UACCESS_COW_TRIES + 1
  in all: each loop ends.
* `fault_in_asked`, `fault_in_read_asked`: vm is asked only after a
  raw call that left a residue, with a try in hand, and when the
  leave allowed it.
* `args_kept`: no instruction of either body writes `dst`, `src` or
  `n`, and `calls_eq`: every raw call, and each fault-in, is given
  them as they came. So each try is a raw copy of the range the
  caller asked for, and hal/uaccess.lean's theorems hold of each
  (syscall/ucopy_sites.lean has them of the range): a retried copy
  out writes user memory only inside that range, every time, and a
  retried copy in reads it only there and writes the kernel buffer
  it was given.
* `result_is_last`: `left`, the result, is written only by the raw
  calls; what is returned is the last raw call's residue.

The program writes no shared word (`prog_storeFree`).

## What is assumed, for vm to discharge

That `uaccess_fault_in` returning true means every page of
`[dst, dst + n)` is writable in the thread's space when it returns,
and stays so unless that space's own operations fork, unmap or
protect the page meanwhile (vm/cow_thm.lean's model; another space's
fork, fault or exit never takes it away). Then a try
after a fault-in fails only on such a fork, or on a fault that is
not a share's, which the next fault-in refuses: two tries but for a
race, which UACCESS_COW_TRIES bounds. Likewise that
`uaccess_fault_in_read` returning true means every page of
`[src, src + n)` is readable then, and stays so unless the space's
own operations unmap it, protect it or give it back (MADV_DONTNEED).
Either refuses for want of a frame too (vm/space.h,
SPACE_FAULT_NOMEM): the copy then fails as for a fault that is the
program's. Nothing here depends on any of it: the theorems above
hold whatever vm answers. Also read: that the kernel buffer of a
copy out is not written between tries (it is the calling thread's
own: scratch, chunk, a local), so each try copies the same bytes,
and that a copy in's is the caller's alone, so a try that stopped
part way left in it only bytes the next try writes again; and the
texts of the calls.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.UaccessWrap
open Model

def tries : Expr := .sym "UACCESS_COW_TRIES" 4

def rawInCall : String := "left = uaccess_copy_in_raw(dst, src, n)"
def rawOutCall : String := "left = uaccess_copy_out_raw(dst, src, n)"
def leaveCall : String := "again = uaccess_leave_retry()"
def faultInCall : String := "ok = uaccess_fault_in(dst, n)"
def faultInReadCall : String := "ok = uaccess_fault_in_read(src, n)"

def any (x : String) : Stmt := .choose x (.lit (2 ^ 64))
def flag (x : String) : Stmt := .choose x (.lit 2)

/-- A copy: the raw routine, and after a residue the fault-in and
the raw routine again, at most UACCESS_COW_TRIES times more. -/
def copyLoop (raw faultIn : String) (leave : String := leaveCall) : Stmt :=
  .seq (.assign "t" (.lit 0))
  (.seq (.assign "more" (.lit 1))
  (.seq (.ghost (.assign "calls" (.lit 0)))
  (.«while» (.eq (.var "more") (.lit 1))
    (.seq (.prim "uaccess_enter")
    (.seq (.call raw (any "left"))
    (.seq (.ghost (.assign "calls" (.add (.var "calls") (.lit 1))))
    (.seq (.call leave (flag "again"))
    (.ite (.or (.eq (.var "left") (.lit 0)) (.or (.eq (.var "t") tries) (.eq (.var "again") (.lit 0))))
       (.assign "more" (.lit 0))
       (.seq (.call faultIn (flag "ok"))
       (.ite (.eq (.var "ok") (.lit 0))
          (.assign "more" (.lit 0))
          (.assign "t" (.add (.var "t") (.lit 1)))))))))))))

def copyInBody : Stmt := copyLoop rawInCall faultInReadCall
def copyOutBody : Stmt := copyLoop rawOutCall faultInCall

/-- The file variants mark a final residue even when COW tries
    run out. Their three primitive answers have the same domains. -/
def fileInBody : Stmt := copyLoop rawInCall "ok = uaccess_retry_in(src, n)"
  "again = uaccess_file_leave(src, n, left)"
def fileOutBody : Stmt := copyLoop rawOutCall "ok = uaccess_retry_out(dst, n)"
  "again = uaccess_file_leave(dst, n, left)"

def test : Stmt := .«while» .tt (.seq copyInBody copyOutBody)

def prog : List Instr := compile test 0

theorem same_file_program :
    compile (.«while» .tt (.seq fileInBody fileOutBody)) 0 = prog := by decide

theorem prog_eq : prog =
    [
      .br .tt 36,   -- 0
      .assign "t" (.lit 0),   -- 1
      .assign "more" (.lit 1),   -- 2
      .assign "calls" (.lit 0),   -- 3
      .br (.eq (.var "more") (.lit 1)) 18,   -- 4
      .prim "uaccess_enter",   -- 5
      .choose "left" (.lit 18446744073709551616),   -- 6
      .assign "calls" (.add (.var "calls") (.lit 1)),   -- 7
      .choose "again" (.lit 2),   -- 8
      .br (.or (.eq (.var "left") (.lit 0)) (.or (.eq (.var "t") (.sym "UACCESS_COW_TRIES" 4)) (.eq (.var "again") (.lit 0)))) 12,   -- 9
      .assign "more" (.lit 0),   -- 10
      .jmp 17,   -- 11
      .choose "ok" (.lit 2),   -- 12
      .br (.eq (.var "ok") (.lit 0)) 16,   -- 13
      .assign "more" (.lit 0),   -- 14
      .jmp 17,   -- 15
      .assign "t" (.add (.var "t") (.lit 1)),   -- 16
      .jmp 4,   -- 17
      .assign "t" (.lit 0),   -- 18
      .assign "more" (.lit 1),   -- 19
      .assign "calls" (.lit 0),   -- 20
      .br (.eq (.var "more") (.lit 1)) 35,   -- 21
      .prim "uaccess_enter",   -- 22
      .choose "left" (.lit 18446744073709551616),   -- 23
      .assign "calls" (.add (.var "calls") (.lit 1)),   -- 24
      .choose "again" (.lit 2),   -- 25
      .br (.or (.eq (.var "left") (.lit 0)) (.or (.eq (.var "t") (.sym "UACCESS_COW_TRIES" 4)) (.eq (.var "again") (.lit 0)))) 29,   -- 26
      .assign "more" (.lit 0),   -- 27
      .jmp 34,   -- 28
      .choose "ok" (.lit 2),   -- 29
      .br (.eq (.var "ok") (.lit 0)) 33,   -- 30
      .assign "more" (.lit 0),   -- 31
      .jmp 34,   -- 32
      .assign "t" (.add (.var "t") (.lit 1)),   -- 33
      .jmp 21,   -- 34
      .jmp 0   -- 35
    ] := by
  decide

/-! ## The invariant -/

def siteRawIn : Nat := 6          -- left = uaccess_copy_in_raw(dst, src, n)
def siteFaultInRead : Nat := 12   -- ok = uaccess_fault_in_read(src, n)
def siteInDone : Nat := 18        -- the copy in's return
def siteRawOut : Nat := 23        -- left = uaccess_copy_out_raw(dst, src, n)
def siteFaultIn : Nat := 29       -- ok = uaccess_fault_in(dst, n)
def siteDone : Nat := 35          -- the copy out's return

/-- The two loops' bookkeeping, by pc (prog_eq); the copy in's is
pcs 1 to 18 and the copy out's the same seventeen later. `calls` is
a ghost: the raw calls made in this copy. While a loop goes on it is
`t`, the tries used, at most UACCESS_COW_TRIES; from a raw call to
the loop's foot it is `t + 1`. -/
def InvCpu (c : Cpu) : Prop :=
  (2 ≤ c.pc ∧ c.pc ≤ 3 → c.l "t" = 0) ∧
  (c.pc = 4 ∨ c.pc = 17 → c.l "calls" ≤ 5 ∧ (c.l "more" = 1 → c.l "calls" = c.l "t" ∧ c.l "t" ≤ 4)) ∧
  (5 ≤ c.pc ∧ c.pc ≤ 7 → c.l "calls" = c.l "t" ∧ c.l "t" ≤ 4) ∧
  (8 ≤ c.pc ∧ c.pc ≤ 16 → c.l "calls" = c.l "t" + 1 ∧ c.l "t" ≤ 4) ∧
  (c.pc = 12 → c.l "left" ≠ 0 ∧ c.l "again" ≠ 0) ∧
  (c.pc = 12 ∨ c.pc = 13 ∨ c.pc = 16 → c.l "t" < 4) ∧
  (c.pc = 11 ∨ c.pc = 15 → c.l "more" = 0) ∧
  (c.pc = 18 → c.l "calls" ≤ 5) ∧
  (19 ≤ c.pc ∧ c.pc ≤ 20 → c.l "t" = 0) ∧
  (c.pc = 21 ∨ c.pc = 34 → c.l "calls" ≤ 5 ∧ (c.l "more" = 1 → c.l "calls" = c.l "t" ∧ c.l "t" ≤ 4)) ∧
  (22 ≤ c.pc ∧ c.pc ≤ 24 → c.l "calls" = c.l "t" ∧ c.l "t" ≤ 4) ∧
  (25 ≤ c.pc ∧ c.pc ≤ 33 → c.l "calls" = c.l "t" + 1 ∧ c.l "t" ≤ 4) ∧
  (c.pc = 29 → c.l "left" ≠ 0 ∧ c.l "again" ≠ 0) ∧
  (c.pc = 29 ∨ c.pc = 30 ∨ c.pc = 33 → c.l "t" < 4) ∧
  (c.pc = 28 ∨ c.pc = 32 → c.l "more" = 0) ∧
  (c.pc = 35 → c.l "calls" ≤ 5)

variable {n : Nat}

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init]

theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_cpu (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s) :
    InvCpu ((step prog s c v).cpu c) := by
  have hi := h c
  by_cases hlt : (s.cpu c).pc < 36
  · pc_cases (s.cpu c).pc : 36 with hp
    all_goals first
      | (exfalso; omega)
      | (simp only [InvCpu, hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                    and_false, true_implies, false_implies, implies_true, and_self, or_false,
                    false_or, or_true, true_or] at hi
         simp only [step, prog_eq, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                    beq_iff_eq, bne_iff_ne, upd_same]
         (try split)
           <;> (try simp only [InvCpu, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and,
                               and_true, false_and, and_false, true_implies, false_implies,
                               implies_true, and_self, or_false, false_or, or_true, true_or])
           <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false, and_true,
                               true_and, not_or] at *)
           <;> (try split)
           <;> omega)
  · step_halted prog prog_eq hi (s.cpu c).pc

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · rw [hck]; exact inv_step_cpu s k v h
  · rw [step_other s k c v hck]; exact h c

theorem inv_reach (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-! ## The theorems -/

/-- At the copy out's raw call at most UACCESS_COW_TRIES calls have
been made before it in this copy; at its return, at most one more. -/
theorem raw_calls_bounded (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = siteRawOut → (s.cpu c).l "calls" ≤ 4) ∧
    ((s.cpu c).pc = siteDone → (s.cpu c).l "calls" ≤ 5) := by
  have hc := inv_reach n h c
  simp only [InvCpu] at hc
  refine ⟨fun hp => ?_, fun hp => ?_⟩ <;>
    (simp only [siteRawOut, siteDone] at hp
     simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
                true_implies, false_implies, implies_true, and_self, or_false, false_or] at hc
     omega)

/-- The same of the copy in. -/
theorem raw_in_calls_bounded (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = siteRawIn → (s.cpu c).l "calls" ≤ 4) ∧
    ((s.cpu c).pc = siteInDone → (s.cpu c).l "calls" ≤ 5) := by
  have hc := inv_reach n h c
  simp only [InvCpu] at hc
  refine ⟨fun hp => ?_, fun hp => ?_⟩ <;>
    (simp only [siteRawIn, siteInDone] at hp
     simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
                true_implies, false_implies, implies_true, and_self, or_false, false_or] at hc
     omega)

/-- vm is asked to break the range's shares only after a raw call
left a residue, with a try in hand, and when the leave allowed it. -/
theorem fault_in_asked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = siteFaultIn) :
    (s.cpu c).l "left" ≠ 0 ∧ (s.cpu c).l "again" ≠ 0 ∧ (s.cpu c).l "t" < 4 := by
  have hc := inv_reach n h c
  simp only [InvCpu] at hc
  simp only [siteFaultIn] at hp
  simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
             true_implies, false_implies, implies_true, and_self, or_false, false_or, true_or] at hc
  omega

/-- vm is asked to make the source readable only after a raw call
left a residue, with a try in hand, and when the leave allowed it. -/
theorem fault_in_read_asked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = siteFaultInRead) :
    (s.cpu c).l "left" ≠ 0 ∧ (s.cpu c).l "again" ≠ 0 ∧ (s.cpu c).l "t" < 4 := by
  have hc := inv_reach n h c
  simp only [InvCpu] at hc
  simp only [siteFaultInRead] at hp
  simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
             true_implies, false_implies, implies_true, and_self, or_false, false_or, true_or] at hc
  omega

/-- The locals an instruction writes. -/
def written : Instr → List String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => [x]
  | _ => []

/-- No instruction writes the wrapper's arguments. -/
theorem args_kept :
    ∀ ins ∈ prog, "dst" ∉ written ins ∧ "src" ∉ written ins ∧ "n" ∉ written ins := by
  rw [prog_eq]; decide

/-- `left` is written at the two raw calls and nowhere else. -/
theorem result_is_last :
    (prog.zipIdx.filter fun x => (written x.1).contains "left").map (·.2) = [siteRawIn, siteRawOut] := by
  rw [prog_eq]; decide

/-- info: 'Arch.UaccessWrap.raw_calls_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raw_calls_bounded
/-- info: 'Arch.UaccessWrap.raw_in_calls_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raw_in_calls_bounded
/-- info: 'Arch.UaccessWrap.fault_in_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fault_in_asked
/-- info: 'Arch.UaccessWrap.fault_in_read_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fault_in_read_asked

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-! ## The calls -/

def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

theorem calls_eq :
    callTexts copyInBody =
      ["left = uaccess_copy_in_raw(dst, src, n)", "again = uaccess_leave_retry()",
       "ok = uaccess_fault_in_read(src, n)"] ∧
    callTexts copyOutBody =
      ["left = uaccess_copy_out_raw(dst, src, n)", "again = uaccess_leave_retry()",
       "ok = uaccess_fault_in(dst, n)"] := by decide

end Arch.UaccessWrap
