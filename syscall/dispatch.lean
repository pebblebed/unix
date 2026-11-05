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
/-- `EXEC_STR_MAX`: the most bytes of an exec path or argument, NUL
included; `EXEC_ARGV_MAX` pointers are read from argv or envp, the
NUL terminator among them, so each vector is `EXEC_ARGV_BYTES` long. -/
def strMax : Expr := .sym "EXEC_STR_MAX" 256
def argvMax : Expr := .sym "EXEC_ARGV_MAX" 32
def argvBytes : Expr := .sym "EXEC_ARGV_BYTES" 256
/-- `ERR_FIRST`: the first of the 4095 error values at the top. -/
def errFirst : Expr := .sym "ERR_FIRST" (2 ^ 64 - 4095)
def sysWrite : Expr := .sym "SYS_write" 1
def sysGetpid : Expr := .sym "SYS_getpid" 39
def sysClone : Expr := .sym "SYS_clone" 56
def sysFork : Expr := .sym "SYS_fork" 57
def sysVfork : Expr := .sym "SYS_vfork" 58
def sysExecve : Expr := .sym "SYS_execve" 59
def sysExit : Expr := .sym "SYS_exit" 60
def sysWait4 : Expr := .sym "SYS_wait4" 61
def sysKill : Expr := .sym "SYS_kill" 62
def sysGettid : Expr := .sym "SYS_gettid" 186
def sysExitGroup : Expr := .sym "SYS_exit_group" 231
/-- `(uint64_t)-errno`, as the ABI returns them. -/
def efault : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)
def enosys : Expr := .sym "ERR(ENOSYS)" (2 ^ 64 - 38)
def e2big : Expr := .sym "ERR(E2BIG)" (2 ^ 64 - 7)

/-- `[p, p + bound)` lies inside the user half: `p + bound ≤ USER_TOP`,
written with `<` and `+ 1` because the language has `<` alone. -/
def below (p : String) (bound : Expr) : Cond :=
  .lt (.var p) (.add (.sub userTop bound) (.lit 1))

/-- `[p, p + n)` is a bounded range inside the user half:
`n ≤ SYS_WRITE_MAX` and `p + n ≤ USER_TOP`. -/
def inUser (p n : String) : Cond :=
  .and (.lt (.var n) (.add writeMax (.lit 1))) (below p (.var n))

/-- The texts of the calls that touch user memory: the user-access
sites' callers (arch/x86_64/hal/user.c). The exec copies return the
error they met (EFAULT, E2BIG) rather than a count, and the dispatcher
returns it; the model sees zero or not. -/
def writeUserCall : String := "left = sys_write_user(p, n)"
def execPathCall : String := "left = exec_path(p)"
def argWordCall : String := "left = copy_in_word(v + 8 * i, &w)"
def argStrCall : String := "left = exec_arg(i, w)"
def envWordCall : String := "left = copy_in_word(e + 8 * j, &w)"
def envStrCall : String := "left = exec_env(j, w)"
def waitStatusCall : String := "left = copy_out_word(p, st)"

/-- A chosen result: the primitive's answer, any value. -/
def result (x : String) : Stmt := .choose x (.lit (2 ^ 64))
/-- A chosen flag: the count a copy left, zero or not. -/
def flag (x : String) : Stmt := .choose x (.lit 2)

/-- `write(fd, p, n)`: check the range, copy and print, return the
count or EFAULT. `fd` (a0) is ignored: everything is the console. -/
def write : Stmt :=
  .seq (.assign "p" (.var "a1"))
  (.seq (.assign "n" (.var "a2"))
  (.ite (inUser "p" "n")
     (.seq (.call writeUserCall (flag "left"))
           (.ite (.eq (.var "left") (.lit 0))
              (.assign "ret" (.var "n"))
              (.assign "ret" efault)))
     (.assign "ret" efault)))

/-- One of execve's two vectors: read up to EXEC_ARGV_MAX pointers from
the vector (checked as a whole before the loop), stop at the NUL
pointer, check each string pointer and copy its string into the exec
buffer by `strCall`; `ret` becomes the error a copy reports (EFAULT
for a fault, E2BIG for a string that does not fit), EFAULT at a bad
pointer, and E2BIG when no NUL pointer came. `cnt` ends as the count.
The word read is one call with two results, the fault flag and the
word, so its body is two instructions; the site is the first. -/
def vecLoop (idx cnt : String) (wordCall strCall : String) : Stmt :=
  .seq (.assign idx (.lit 0))
  (.seq (.assign cnt argvMax)
  (.seq (.«while» (.and (.lt (.var idx) argvMax) (.eq (.var "ret") (.lit 0)))
     (.seq (.call wordCall (.seq (flag "left") (result "w")))
     (.ite (.ne (.var "left") (.lit 0))
        (.assign "ret" (.var "left"))
        (.ite (.eq (.var "w") (.lit 0))
           (.seq (.assign cnt (.var idx)) (.assign idx argvMax))
           (.ite (below "w" strMax)
              (.seq (.call strCall (flag "left"))
              (.seq (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" (.var "left")) .skip)
                    (.assign idx (.add (.var idx) (.lit 1)))))
              (.assign "ret" efault))))))
  (.ite (.and (.eq (.var "ret") (.lit 0)) (.eq (.var cnt) argvMax))
     (.assign "ret" e2big) .skip)))

/-- `execve(path, argv, envp)`: the three pointers checked, the path
and the two vectors copied into the thread's exec buffer through the
sites, then the image built and the frame rewritten by the trusted
`sys_exec_image`, which returns 0 or an error. -/
def execve : Stmt :=
  .seq (.assign "p" (.var "a0"))
  (.seq (.assign "v" (.var "a1"))
  (.seq (.assign "e" (.var "a2"))
  (.ite (.and (below "p" strMax) (.and (below "v" argvBytes) (below "e" argvBytes)))
     (.seq (.prim "exec_begin")
     (.seq (.call execPathCall (flag "left"))
     (.ite (.ne (.var "left") (.lit 0))
        (.assign "ret" (.var "left"))
        (.seq (.assign "ret" (.lit 0))
        (.seq (vecLoop "i" "argc" argWordCall argStrCall)
        (.seq (.ite (.eq (.var "ret") (.lit 0))
                 (vecLoop "j" "envc" envWordCall envStrCall) .skip)
              (.ite (.eq (.var "ret") (.lit 0))
                 (.call "ret = sys_exec_image(argc, envc)" (result "ret")) .skip)))))))
     (.assign "ret" efault))))

/-- `wait4(pid, status, options, rusage)`: the status pointer may be
NULL or must have four bytes inside the user half; the trusted wait
returns the pid or an error and leaves the status word in `st`, which
is copied out when asked and the wait succeeded. -/
def wait4 : Stmt :=
  .seq (.assign "p" (.var "a1"))
  (.ite (.or (.eq (.var "p") (.lit 0)) (below "p" (.lit 4)))
     (.seq (.call "ret = sys_wait4(a0, a2, a3, &st)" (result "ret"))
           (.ite (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") errFirst))
              (.seq (.call waitStatusCall (flag "left"))
                    (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
              .skip))
     (.assign "ret" efault))

/-- A call whose result is the trusted primitive's, with no pointer. -/
def plain (text : String) : Stmt := .call text (result "ret")

/-- `syscall_dispatch(nr, a0, a1, a2, a3, a4)`: the cases by number. -/
def dispatch : Stmt :=
  .ite (.eq (.var "nr") sysWrite) write
  (.ite (.eq (.var "nr") sysExecve) execve
  (.ite (.eq (.var "nr") sysWait4) wait4
  (.ite (.eq (.var "nr") sysExit) (.seq (.prim "sys_exit") (.assign "ret" (.lit 0)))
  (.ite (.eq (.var "nr") sysExitGroup) (.seq (.prim "sys_exit_group") (.assign "ret" (.lit 0)))
  (.ite (.eq (.var "nr") sysGetpid) (plain "ret = sys_getpid()")
  (.ite (.eq (.var "nr") sysGettid) (plain "ret = sys_gettid()")
  (.ite (.eq (.var "nr") sysClone) (plain "ret = sys_clone(a0, a1, a2, a3, a4)")
  (.ite (.eq (.var "nr") sysFork) (plain "ret = sys_fork()")
  (.ite (.eq (.var "nr") sysVfork) (plain "ret = sys_vfork()")
  (.ite (.eq (.var "nr") sysKill) (plain "ret = sys_kill(a0, a1)")
        (.assign "ret" enosys)))))))))))

/-- What every CPU in the proof runs, forever: any number, any
arguments, then the dispatcher. -/
def test : Stmt :=
  .«while» .tt
    (.seq (result "nr")
    (.seq (result "a0")
    (.seq (result "a1")
    (.seq (result "a2")
    (.seq (result "a3")
    (.seq (result "a4")
          dispatch))))))

def prog : List Instr := compile test 0

/-! The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
set_option maxRecDepth 8000 in
theorem prog_eq : prog =
    [
      .br .tt 127,   -- 0
      .choose "nr" (.lit 18446744073709551616),   -- 1
      .choose "a0" (.lit 18446744073709551616),   -- 2
      .choose "a1" (.lit 18446744073709551616),   -- 3
      .choose "a2" (.lit 18446744073709551616),   -- 4
      .choose "a3" (.lit 18446744073709551616),   -- 5
      .choose "a4" (.lit 18446744073709551616),   -- 6
      .br (.eq (.var "nr") (.sym "SYS_write" 1)) 19,   -- 7
      .assign "p" (.var "a1"),   -- 8
      .assign "n" (.var "a2"),   -- 9
      .br (.and (.lt (.var "n") (.add (.sym "SYS_WRITE_MAX" 256) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 17,   -- 10
      .choose "left" (.lit 2),   -- 11
      .br (.eq (.var "left") (.lit 0)) 15,   -- 12
      .assign "ret" (.var "n"),   -- 13
      .jmp 16,   -- 14
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 15
      .jmp 18,   -- 16
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 17
      .jmp 126,   -- 18
      .br (.eq (.var "nr") (.sym "SYS_execve" 59)) 86,   -- 19
      .assign "p" (.var "a0"),   -- 20
      .assign "v" (.var "a1"),   -- 21
      .assign "e" (.var "a2"),   -- 22
      .br (.and (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) (.and (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))) (.lt (.var "e") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))))) 84,   -- 23
      .prim "exec_begin",   -- 24
      .choose "left" (.lit 2),   -- 25
      .br (.ne (.var "left") (.lit 0)) 29,   -- 26
      .assign "ret" (.var "left"),   -- 27
      .jmp 83,   -- 28
      .assign "ret" (.lit 0),   -- 29
      .assign "i" (.lit 0),   -- 30
      .assign "argc" (.sym "EXEC_ARGV_MAX" 32),   -- 31
      .br (.and (.lt (.var "i") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 51,   -- 32
      .choose "left" (.lit 2),   -- 33
      .choose "w" (.lit 18446744073709551616),   -- 34
      .br (.ne (.var "left") (.lit 0)) 38,   -- 35
      .assign "ret" (.var "left"),   -- 36
      .jmp 50,   -- 37
      .br (.eq (.var "w") (.lit 0)) 42,   -- 38
      .assign "argc" (.var "i"),   -- 39
      .assign "i" (.sym "EXEC_ARGV_MAX" 32),   -- 40
      .jmp 50,   -- 41
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 49,   -- 42
      .choose "left" (.lit 2),   -- 43
      .br (.ne (.var "left") (.lit 0)) 47,   -- 44
      .assign "ret" (.var "left"),   -- 45
      .jmp 47,   -- 46
      .assign "i" (.add (.var "i") (.lit 1)),   -- 47
      .jmp 50,   -- 48
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 49
      .jmp 32,   -- 50
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "argc") (.sym "EXEC_ARGV_MAX" 32))) 54,   -- 51
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 52
      .jmp 54,   -- 53
      .br (.eq (.var "ret") (.lit 0)) 80,   -- 54
      .assign "j" (.lit 0),   -- 55
      .assign "envc" (.sym "EXEC_ARGV_MAX" 32),   -- 56
      .br (.and (.lt (.var "j") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 76,   -- 57
      .choose "left" (.lit 2),   -- 58
      .choose "w" (.lit 18446744073709551616),   -- 59
      .br (.ne (.var "left") (.lit 0)) 63,   -- 60
      .assign "ret" (.var "left"),   -- 61
      .jmp 75,   -- 62
      .br (.eq (.var "w") (.lit 0)) 67,   -- 63
      .assign "envc" (.var "j"),   -- 64
      .assign "j" (.sym "EXEC_ARGV_MAX" 32),   -- 65
      .jmp 75,   -- 66
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 74,   -- 67
      .choose "left" (.lit 2),   -- 68
      .br (.ne (.var "left") (.lit 0)) 72,   -- 69
      .assign "ret" (.var "left"),   -- 70
      .jmp 72,   -- 71
      .assign "j" (.add (.var "j") (.lit 1)),   -- 72
      .jmp 75,   -- 73
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 74
      .jmp 57,   -- 75
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "envc") (.sym "EXEC_ARGV_MAX" 32))) 79,   -- 76
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 77
      .jmp 79,   -- 78
      .jmp 80,   -- 79
      .br (.eq (.var "ret") (.lit 0)) 83,   -- 80
      .choose "ret" (.lit 18446744073709551616),   -- 81
      .jmp 83,   -- 82
      .jmp 85,   -- 83
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 84
      .jmp 126,   -- 85
      .br (.eq (.var "nr") (.sym "SYS_wait4" 61)) 99,   -- 86
      .assign "p" (.var "a1"),   -- 87
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 97,   -- 88
      .choose "ret" (.lit 18446744073709551616),   -- 89
      .br (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 96,   -- 90
      .choose "left" (.lit 2),   -- 91
      .br (.ne (.var "left") (.lit 0)) 95,   -- 92
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 93
      .jmp 95,   -- 94
      .jmp 96,   -- 95
      .jmp 98,   -- 96
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 97
      .jmp 126,   -- 98
      .br (.eq (.var "nr") (.sym "SYS_exit" 60)) 103,   -- 99
      .prim "sys_exit",   -- 100
      .assign "ret" (.lit 0),   -- 101
      .jmp 126,   -- 102
      .br (.eq (.var "nr") (.sym "SYS_exit_group" 231)) 107,   -- 103
      .prim "sys_exit_group",   -- 104
      .assign "ret" (.lit 0),   -- 105
      .jmp 126,   -- 106
      .br (.eq (.var "nr") (.sym "SYS_getpid" 39)) 110,   -- 107
      .choose "ret" (.lit 18446744073709551616),   -- 108
      .jmp 126,   -- 109
      .br (.eq (.var "nr") (.sym "SYS_gettid" 186)) 113,   -- 110
      .choose "ret" (.lit 18446744073709551616),   -- 111
      .jmp 126,   -- 112
      .br (.eq (.var "nr") (.sym "SYS_clone" 56)) 116,   -- 113
      .choose "ret" (.lit 18446744073709551616),   -- 114
      .jmp 126,   -- 115
      .br (.eq (.var "nr") (.sym "SYS_fork" 57)) 119,   -- 116
      .choose "ret" (.lit 18446744073709551616),   -- 117
      .jmp 126,   -- 118
      .br (.eq (.var "nr") (.sym "SYS_vfork" 58)) 122,   -- 119
      .choose "ret" (.lit 18446744073709551616),   -- 120
      .jmp 126,   -- 121
      .br (.eq (.var "nr") (.sym "SYS_kill" 62)) 125,   -- 122
      .choose "ret" (.lit 18446744073709551616),   -- 123
      .jmp 126,   -- 124
      .assign "ret" (.sym "ERR(ENOSYS)" 18446744073709551578),   -- 125
      .jmp 0   -- 126
    ] := by
  decide

/-! ## The sites

The pcs of the calls that touch user memory, each the `choose` its
call body compiles to. -/

def siteWrite : Nat := 11      -- left = sys_write_user(p, n)
def sitePath : Nat := 25       -- left = exec_path(p)
def siteArgWord : Nat := 33    -- left = copy_in_word(v + 8 * i, &w); its word is 34
def siteArg : Nat := 43        -- left = exec_arg(i, w)
def siteEnvWord : Nat := 58    -- left = copy_in_word(e + 8 * j, &w); its word is 59
def siteEnv : Nat := 68        -- left = exec_env(j, w)
def siteWaitStatus : Nat := 91 -- left = copy_out_word(p, st)

theorem sites_are_calls :
    prog[siteWrite]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePath]? = some (.choose "left" (.lit 2)) ∧
    prog[siteArgWord]? = some (.choose "left" (.lit 2)) ∧
    prog[siteArg]? = some (.choose "left" (.lit 2)) ∧
    prog[siteEnvWord]? = some (.choose "left" (.lit 2)) ∧
    prog[siteEnv]? = some (.choose "left" (.lit 2)) ∧
    prog[siteWaitStatus]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

local notation "T" => (140737488355328 : Nat)

/-- Inside execve after its three pointers passed the check (the
pointers are not written again there). -/
def execRange (pc : Nat) : Prop := 24 ≤ pc ∧ pc ≤ 83
/-- Inside wait4 after the status pointer passed the check. -/
def waitRange (pc : Nat) : Prop := 89 ≤ pc ∧ pc ≤ 90

/-- A CPU at a site holds that site's checked range; a CPU inside a
checked block still holds the block's pointers as checked. -/
def InvCpu (c : Cpu) : Prop :=
  (execRange c.pc → c.l "p" + 256 ≤ T ∧ c.l "v" + 256 ≤ T ∧ c.l "e" + 256 ≤ T) ∧
  (waitRange c.pc → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteWrite → c.l "n" ≤ 256 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePath → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteArgWord → c.l "v" + 8 * c.l "i" + 8 ≤ T) ∧
  (c.pc = siteArg → c.l "w" + 256 ≤ T) ∧
  (c.pc = siteEnvWord → c.l "e" + 8 * c.l "j" + 8 ≤ T) ∧
  (c.pc = siteEnv → c.l "w" + 256 ≤ T) ∧
  (c.pc = siteWaitStatus → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T)

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

-- Name inequalities simp needs to see through `upd`: a clause's local
-- against every local written while the clause holds.
@[simp] theorem p_ne_left : ("p" = "left") = False := by decide
@[simp] theorem p_ne_ret : ("p" = "ret") = False := by decide
@[simp] theorem p_ne_i : ("p" = "i") = False := by decide
@[simp] theorem p_ne_argc : ("p" = "argc") = False := by decide
@[simp] theorem p_ne_w : ("p" = "w") = False := by decide
@[simp] theorem p_ne_j : ("p" = "j") = False := by decide
@[simp] theorem p_ne_envc : ("p" = "envc") = False := by decide
@[simp] theorem v_ne_left : ("v" = "left") = False := by decide
@[simp] theorem v_ne_ret : ("v" = "ret") = False := by decide
@[simp] theorem v_ne_i : ("v" = "i") = False := by decide
@[simp] theorem v_ne_argc : ("v" = "argc") = False := by decide
@[simp] theorem v_ne_w : ("v" = "w") = False := by decide
@[simp] theorem v_ne_j : ("v" = "j") = False := by decide
@[simp] theorem v_ne_envc : ("v" = "envc") = False := by decide
@[simp] theorem e_ne_left : ("e" = "left") = False := by decide
@[simp] theorem e_ne_ret : ("e" = "ret") = False := by decide
@[simp] theorem e_ne_i : ("e" = "i") = False := by decide
@[simp] theorem e_ne_argc : ("e" = "argc") = False := by decide
@[simp] theorem e_ne_w : ("e" = "w") = False := by decide
@[simp] theorem e_ne_j : ("e" = "j") = False := by decide
@[simp] theorem e_ne_envc : ("e" = "envc") = False := by decide
@[simp] theorem n_ne_p : ("n" = "p") = False := by decide
@[simp] theorem p_ne_n : ("p" = "n") = False := by decide
@[simp] theorem i_ne_v : ("i" = "v") = False := by decide
@[simp] theorem j_ne_e : ("j" = "e") = False := by decide
@[simp] theorem w_ne_v : ("w" = "v") = False := by decide
@[simp] theorem w_ne_e : ("w" = "e") = False := by decide

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init, execRange, waitRange, siteWrite, sitePath, siteArgWord,
                 siteArg, siteEnvWord, siteEnv, siteWaitStatus]

/-- A step of CPU `k` leaves every other CPU as it was. -/
theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

/-- The closer for one pc: rewrite the step, open the invariant's
clauses, and for each clause either the new pc is outside its range
(`omega`), or the clause's locals are untouched (the `upd` lemmas), or
the step is the branch of the check that establishes it (the branch
condition, as Props, and the old clauses). -/
macro "site_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      -- the branch conditions become Props before `Expr.eval` opens
      -- them: afterwards the `decide` instance no longer matches
      -- (HACKING.md, traps)
      simp only [step, prog_eq, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name]
      simp only [InvCpu, execRange, waitRange, siteWrite, sitePath, siteArgWord, siteArg,
                 siteEnvWord, siteEnv, siteWaitStatus, upd_same]
      simp only [$hp:ident] at $hi:ident
      repeat' constructor
      -- split on the branch while its instance is consistent, then open
      -- the expressions
      all_goals (intro hh; (try split at hh)
                 <;> (try simp only [Expr.eval, upd_apply, ite_true, ite_false, p_ne_left, p_ne_ret, p_ne_i,
                                     p_ne_argc, p_ne_w, p_ne_j, p_ne_envc, v_ne_left, v_ne_ret,
                                     v_ne_i, v_ne_argc, v_ne_w, v_ne_j, v_ne_envc, e_ne_left,
                                     e_ne_ret, e_ne_i, e_ne_argc, e_ne_w, e_ne_j, e_ne_envc,
                                     n_ne_p, p_ne_n, i_ne_v, j_ne_e, w_ne_v, w_ne_e] at *)
                 <;> omega)
      done))

/-! The step theorem in four pc windows (HACKING.md, "pc windows"), so
one window is what Lean holds at a time. Every instruction either
leaves the CPU outside every clause's range, or keeps the clause's
locals, or is the branch of a check whose condition is the clause. -/
set_option maxHeartbeats 4000000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hw : (s.cpu c).pc < 32) : InvCpu ((step prog s c v).cpu c) := by
  have hi := h c
  simp only [InvCpu, execRange, waitRange, siteWrite, sitePath, siteArgWord, siteArg,
             siteEnvWord, siteEnv, siteWaitStatus] at hi
  pc_cases (s.cpu c).pc : 32 with hp
  all_goals try (site_closer hp hi)
  · exfalso; omega

set_option maxHeartbeats 4000000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 32 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 64) : InvCpu ((step prog s c v).cpu c) := by
  have hi := h c
  simp only [InvCpu, execRange, waitRange, siteWrite, sitePath, siteArgWord, siteArg,
             siteEnvWord, siteEnv, siteWaitStatus] at hi
  pc_cases (s.cpu c).pc : 32 .. 64 with hp
  · exfalso; omega
  all_goals try (site_closer hp hi)
  · exfalso; omega

set_option maxHeartbeats 4000000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 64 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 96) : InvCpu ((step prog s c v).cpu c) := by
  have hi := h c
  simp only [InvCpu, execRange, waitRange, siteWrite, sitePath, siteArgWord, siteArg,
             siteEnvWord, siteEnv, siteWaitStatus] at hi
  pc_cases (s.cpu c).pc : 64 .. 96 with hp
  · exfalso; omega
  all_goals try (site_closer hp hi)
  · exfalso; omega

set_option maxHeartbeats 4000000 in
theorem inv_step_w3 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 96 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  have hi := h c
  simp only [InvCpu, execRange, waitRange, siteWrite, sitePath, siteArgWord, siteArg,
             siteEnvWord, siteEnv, siteWaitStatus] at hi
  pc_cases (s.cpu c).pc : 96 .. 127 with hp
  · exfalso; omega
  all_goals try (site_closer hp hi)
  · -- off the end
    have hc := h c
    step_halted prog prog_eq hc (s.cpu c).pc

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 32 ∨ (32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 64) ∨
        (64 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 96) ∨ 96 ≤ (s.cpu c).pc) with hw | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw
    · exact inv_step_w0 s c v h hw
    · exact inv_step_w1 s c v h h1 h2
    · exact inv_step_w2 s c v h h1 h2
    · exact inv_step_w3 s c v h hw
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU satisfies
the invariant: at each user-access site the range it is about to pass
to the primitive is bounded and inside the user half. -/
theorem sites_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-- write's site: at most SYS_WRITE_MAX bytes, inside the user half. -/
theorem write_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteWrite) :
    (s.cpu c).l "n" ≤ 256 ∧ (s.cpu c).l "p" + (s.cpu c).l "n" ≤ T :=
  (sites_checked n h c).2.2.1 hs

/-- execve's argv read: the word at `v + 8 * i` is inside the user half. -/
theorem argv_word_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteArgWord) :
    (s.cpu c).l "v" + 8 * (s.cpu c).l "i" + 8 ≤ T :=
  (sites_checked n h c).2.2.2.2.1 hs

/-- info: 'Syscall.Dispatch.sites_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sites_checked

/-! ## The sites are the only ones

Syntactically: the texts of the calls in `dispatch`, so a reader can
see which calls there are, and that the seven that touch user memory
are the seven sites above; the others take no pointer. The primitives
(`prim`) take no pointer either. -/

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

theorem calls_eq : callTexts dispatch =
    [writeUserCall,
     execPathCall, argWordCall, argStrCall, envWordCall, envStrCall,
     "ret = sys_exec_image(argc, envc)",
     "ret = sys_wait4(a0, a2, a3, &st)", waitStatusCall,
     "ret = sys_getpid()", "ret = sys_gettid()", "ret = sys_clone(a0, a1, a2, a3, a4)",
     "ret = sys_fork()", "ret = sys_vfork()", "ret = sys_kill(a0, a1)"] := by decide
theorem prims_eq : primNames dispatch = ["exec_begin", "sys_exit", "sys_exit_group"] := by decide

end Syscall.Dispatch
