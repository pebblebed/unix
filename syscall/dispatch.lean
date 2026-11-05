-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics

/-!
# syscall/dispatch.lean

The system-call dispatcher (syscall/INVARIANTS.md): the first user
pointers the kernel ever takes, checked before use. Written in the
shared language of `model/Lang.lean`, proved against `model/Sem.lean`,
and printed to `dispatch.c` by `dispatch_gen.lean`.

The dispatcher takes the number and three arguments the HAL's entry
stub pulled from the user's registers and returns the value the stub
puts back. Two calls for now: `write` (SYS_write), which copies at most
SYS_WRITE_MAX bytes from the user's buffer and prints them, and `exit`
(SYS_exit), which ends the calling thread. Any other number is
ENOSYS. Errors are Linux's: `(uint64_t)-errno`.

What is proved: every user pointer is checked before use. The only
statement of the program that touches user memory is the call of the
copy primitive `sys_write_user(p, n)`, and at that statement, in every
reachable state of any number of CPUs under every choice of arguments,
`n ≤ SYS_WRITE_MAX` and `p + n ≤ USER_TOP`: the range `[p, p + n)` lies
inside the user half of the address space and is bounded. That is the
primitive's precondition (arch/INVARIANTS.md, "User memory access");
whether the range is mapped is the primitive's business, and it says
so by its return value, which the program turns into EFAULT.

The program has no shared memory: the dispatcher reads its arguments
and writes its result, all locals. So `storeFree` is trivial, the
theorem holds under every memory model, and the invariant is per CPU.

What is assumed beyond the model, stated once here:

* The arguments are natural numbers; in C they are uint64_t, which is
  what the ABI gives. The check `p < USER_TOP - n + 1` is evaluated in
  C only after `n < SYS_WRITE_MAX + 1` (the `&&` short-circuits, and the
  model evaluates both operands but conjoins them), so the subtraction
  does not wrap, and `p + n ≤ USER_TOP` holds in C as in the model.
* The primitives are trusted: `sys_write_user(p, n)` copies through a
  user-access site in the HAL's fix-up table and returns the count of
  bytes it could not copy (0 on success); `sys_exit(a0)` does not
  return. The model sees the first as a nondeterministic result below
  2 (`choose`, inside a `call` so no C is printed for it) and the
  second as a primitive with no effect.
* The HAL hands the dispatcher the user's registers unchanged and
  returns `ret` in rax (arch/x86_64/INVARIANTS.md, hal/user.S).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Syscall.Dispatch
open Model

/-! ## The program -/

/-- `USER_TOP`: the first address above the user half (2^47). -/
def userTop : Expr := .sym "USER_TOP" 0x0000800000000000
/-- `SYS_WRITE_MAX`: the most bytes one write takes. -/
def writeMax : Expr := .sym "SYS_WRITE_MAX" 256
def sysWrite : Expr := .sym "SYS_write" 1
def sysExit : Expr := .sym "SYS_exit" 60
/-- `(uint64_t)-EFAULT` and `(uint64_t)-ENOSYS`, as the ABI returns them. -/
def efault : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)
def enosys : Expr := .sym "ERR(ENOSYS)" (2 ^ 64 - 38)

/-- `[p, p + n)` is a bounded range inside the user half:
`n ≤ SYS_WRITE_MAX` and `p + n ≤ USER_TOP`, written with `<` and `+ 1`
because the language has `<` alone. -/
def inUser (p n : String) : Cond :=
  .and (.lt (.var n) (.add writeMax (.lit 1)))
       (.lt (.var p) (.add (.sub userTop (.var n)) (.lit 1)))

/-- The text of the one call that touches user memory. -/
def writeUserCall : String := "left = sys_write_user(p, n)"

/-- `write(fd, p, n)`: check the range, copy and print, return the
count or EFAULT. `fd` (a0) is ignored: everything is the console. -/
def write : Stmt :=
  .seq (.assign "p" (.var "a1"))
  (.seq (.assign "n" (.var "a2"))
  (.ite (inUser "p" "n")
     (.seq (.call writeUserCall (.choose "left" (.lit 2)))
           (.ite (.eq (.var "left") (.lit 0))
              (.assign "ret" (.var "n"))
              (.assign "ret" efault)))
     (.assign "ret" efault)))

/-- `syscall_dispatch(nr, a0, a1, a2)`. -/
def dispatch : Stmt :=
  .ite (.eq (.var "nr") sysWrite) write
    (.ite (.eq (.var "nr") sysExit)
       (.seq (.prim "sys_exit") (.assign "ret" (.lit 0)))
       (.assign "ret" enosys))

/-- What every CPU in the proof runs, forever: any number, any
arguments, then the dispatcher. -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "nr" (.lit (2 ^ 64)))
    (.seq (.choose "a0" (.lit (2 ^ 64)))
    (.seq (.choose "a1" (.lit (2 ^ 64)))
    (.seq (.choose "a2" (.lit (2 ^ 64)))
          dispatch))))

def prog : List Instr := compile test 0

/-- The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .br .tt 23,   -- 0
      .choose "nr" (.lit 18446744073709551616),   -- 1
      .choose "a0" (.lit 18446744073709551616),   -- 2
      .choose "a1" (.lit 18446744073709551616),   -- 3
      .choose "a2" (.lit 18446744073709551616),   -- 4
      .br (.eq (.var "nr") (.sym "SYS_write" 1)) 17,   -- 5
      .assign "p" (.var "a1"),   -- 6
      .assign "n" (.var "a2"),   -- 7
      .br (.and (.lt (.var "n") (.add (.sym "SYS_WRITE_MAX" 256) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 15,   -- 8
      .choose "left" (.lit 2),   -- 9
      .br (.eq (.var "left") (.lit 0)) 13,   -- 10
      .assign "ret" (.var "n"),   -- 11
      .jmp 14,   -- 12
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 13
      .jmp 16,   -- 14
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 15
      .jmp 22,   -- 16
      .br (.eq (.var "nr") (.sym "SYS_exit" 60)) 21,   -- 17
      .prim "sys_exit",   -- 18
      .assign "ret" (.lit 0),   -- 19
      .jmp 22,   -- 20
      .assign "ret" (.sym "ERR(ENOSYS)" 18446744073709551578),   -- 21
      .jmp 0   -- 22
    ] := by
  decide

/-- The user-access site: the one instruction of the flat program
that is the copy primitive's call. -/
def site : Nat := 9

theorem site_is_call : prog[site]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

/-- A CPU at the site holds a checked range. -/
def InvCpu (c : Cpu) : Prop :=
  c.pc = site → c.l "n" ≤ 256 ∧ c.l "p" + c.l "n" ≤ 0x0000800000000000

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

-- Name inequalities simp needs to see through `upd`.
@[simp] theorem p_ne_n : ("p" = "n") = False := by decide
@[simp] theorem n_ne_p : ("n" = "p") = False := by decide

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init, site]

/-- A step of CPU `k` leaves every other CPU as it was. -/
theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

/-- Only the branch into the site (pc 8, the check true) can put a CPU
at the site, and it changes no local; every other instruction leaves
the CPU elsewhere or is another CPU's. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    pc_cases (s.cpu c).pc : 23 with hp
    all_goals try (step_simp hp prog_eq; simp only [InvCpu, site, upd_same]
                   intro hh; (try split at hh) <;> omega)
    · -- 8: the check
      step_simp hp prog_eq
      simp only [InvCpu, site, upd_same]
      intro hh
      split at hh
      · rename_i hcond
        have h1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
        have h2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).2
        omega
      · omega
    · -- off the end
      have hc := h c
      step_halted prog prog_eq hc (s.cpu c).pc
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorem -/

/-- In every reachable state of any number of CPUs, a CPU at the
user-access site holds a range of at most SYS_WRITE_MAX bytes that
lies inside the user half: the copy primitive's precondition. -/
theorem site_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = site) :
    (s.cpu c).l "n" ≤ 256 ∧ (s.cpu c).l "p" + (s.cpu c).l "n" ≤ 0x0000800000000000 :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c hs

/-- info: 'Syscall.Dispatch.site_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms site_checked

/-! ## The site is the only one

Syntactically: the texts of the calls in `dispatch`, so a reader can
see that the copy primitive's call is the only call, hence the only
statement whose C touches memory the dispatcher does not own. The
primitives (`prim`) are `sys_exit` alone, which takes no pointer. -/

/-- The call texts of a statement, in order. -/
def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The primitive names of a statement, in order. -/
def primNames : Stmt → List String
  | .prim p => [p]
  | .seq a b => primNames a ++ primNames b
  | .ite _ t e => primNames t ++ primNames e
  | .«while» _ b | .ghost b | .block b | .call _ b => primNames b
  | _ => []

theorem calls_eq : callTexts dispatch = [writeUserCall] := by decide
theorem prims_eq : primNames dispatch = ["sys_exit"] := by decide

end Syscall.Dispatch
