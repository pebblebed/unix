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

The dispatcher takes the number and the six arguments the HAL's entry
stub pulled from the user's registers and returns the value the stub
puts back. The calls are those syscall/ABI.md lists: write, writev,
execve, wait4, exit, exit_group, the ids, clone, fork, vfork, kill,
rt_sigaction, rt_sigprocmask, prlimit64, clock_gettime, nanosleep,
uname, getrandom, arch_prctl, set_tid_address, set_robust_list, brk,
mmap, munmap, madvise, ioctl, sched_yield, sigaltstack,
rt_sigreturn. Any other number is ENOSYS. Errors are Linux's: `(uint64_t)-errno`.

What is proved: every user pointer is checked before use. The
statements of the program that touch user memory are the calls of the
copy primitives (the sites, named by pc below), and at each, in every
reachable state of any number of CPUs under every choice of
arguments, the range the primitive receives is bounded and lies
inside the user half of the address space: a chunk of a write or a
getrandom is at most SYS_WRITE_MAX bytes of a range checked whole, an
iovec or a vector word is inside the vector's checked bytes, a string
has EXEC_STR_MAX bytes, a structure its fixed size, and an optional
pointer is NULL or checked. That is each primitive's precondition
(arch/INVARIANTS.md, "User memory access"); whether the range is
mapped is the primitive's business, and it says so by its return
value, which the program turns into EFAULT. set_tid_address keeps a
pointer for a later write, so its primitive is given NULL or a
checked word, which is a site too.

The program has no shared memory: the dispatcher reads its arguments
and writes its result, all locals. So `storeFree` is trivial, the
theorem holds under every memory model, and the invariant is per CPU.

What is assumed beyond the model, stated once here:

* The arguments are natural numbers; in C they are uint64_t, which is
  what the ABI gives. The check `p < USER_TOP - n + 1` is evaluated in
  C only after `n < USER_TOP + 1` (the `&&` short-circuits, and the
  model evaluates both operands but conjoins them), so the subtraction
  does not wrap, and `p + n ≤ USER_TOP` holds in C as in the model;
  `k = n - i` is taken with `i < n`, and `p + i` and `i + k` stay
  below USER_TOP, so no sum wraps either.
* The primitives are trusted: a copy primitive moves bytes through a
  user-access site in the HAL's fix-up table and returns the count it
  could not copy (0 on success); the others compute over the thread's
  scratch area or take numbers; `sys_exit(a0)` does not return. The
  model sees a copy as a nondeterministic result below 2 (`choose`,
  inside a `call` so no C is printed for it), a primitive's result as
  any value, and `prim` as a primitive with no effect.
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
/-- `SYS_WRITE_MAX`: the most bytes one copy of a write or a getrandom
takes; longer ranges go in chunks. -/
def writeMax : Expr := .sym "SYS_WRITE_MAX" 256
/-- `EXEC_STR_MAX`: the most bytes of an exec path or argument, NUL
included; `EXEC_ARGV_MAX` pointers are read from argv or envp, the
NUL terminator among them, so each vector is `EXEC_ARGV_BYTES` long. -/
def strMax : Expr := .sym "EXEC_STR_MAX" 256
def argvMax : Expr := .sym "EXEC_ARGV_MAX" 32
def argvBytes : Expr := .sym "EXEC_ARGV_BYTES" 256
/-- `WRITEV_IOV_MAX`: the most iovecs one writev takes (16 bytes each,
`WRITEV_IOV_BYTES` in all). -/
def iovMax : Expr := .sym "WRITEV_IOV_MAX" 16
def iovBytes : Expr := .sym "WRITEV_IOV_BYTES" 256
/-- The sizes of the structures copied whole: struct utsname, struct
timespec, a kernel sigset_t, struct kernel_sigaction, struct rlimit64. -/
def utsLen : Expr := .sym "UTS_LEN" 390
def timespecLen : Expr := .sym "TIMESPEC_LEN" 16
def sigsetLen : Expr := .sym "SIGSET_LEN" 8
def sigactionLen : Expr := .sym "SIGACTION_LEN" 32
def rlimitLen : Expr := .sym "RLIMIT_LEN" 16
/-- A stack_t; the part of a signal frame rt_sigreturn reads (a struct
ucontext); the floating-point image it points to. -/
def stackLen : Expr := .sym "STACK_T_LEN" 24
def ucLen : Expr := .sym "SIGFRAME_UC_LEN" 304
def fpLen : Expr := .sym "FPSTATE_LEN" 512
/-- `ERR_FIRST`: the first of the 4095 error values at the top. -/
def errFirst : Expr := .sym "ERR_FIRST" (2 ^ 64 - 4095)
def sysWrite : Expr := .sym "SYS_write" 1
def sysMmap : Expr := .sym "SYS_mmap" 9
def sysMprotect : Expr := .sym "SYS_mprotect" 10
def sysFutex : Expr := .sym "SYS_futex" 202
def sysTkill : Expr := .sym "SYS_tkill" 200
def sysClockNanosleep : Expr := .sym "SYS_clock_nanosleep" 230
def sysTgkill : Expr := .sym "SYS_tgkill" 234
def sysMunmap : Expr := .sym "SYS_munmap" 11
def sysBrk : Expr := .sym "SYS_brk" 12
def sysRtSigaction : Expr := .sym "SYS_rt_sigaction" 13
def sysRtSigprocmask : Expr := .sym "SYS_rt_sigprocmask" 14
def sysRtSigreturn : Expr := .sym "SYS_rt_sigreturn" 15
def sysIoctl : Expr := .sym "SYS_ioctl" 16
def sysWritev : Expr := .sym "SYS_writev" 20
def sysSchedYield : Expr := .sym "SYS_sched_yield" 24
def sysMadvise : Expr := .sym "SYS_madvise" 28
def sysNanosleep : Expr := .sym "SYS_nanosleep" 35
def sysGetpid : Expr := .sym "SYS_getpid" 39
def sysClone : Expr := .sym "SYS_clone" 56
def sysFork : Expr := .sym "SYS_fork" 57
def sysVfork : Expr := .sym "SYS_vfork" 58
def sysExecve : Expr := .sym "SYS_execve" 59
def sysExit : Expr := .sym "SYS_exit" 60
def sysWait4 : Expr := .sym "SYS_wait4" 61
def sysKill : Expr := .sym "SYS_kill" 62
def sysUname : Expr := .sym "SYS_uname" 63
def sysGetuid : Expr := .sym "SYS_getuid" 102
def sysGetgid : Expr := .sym "SYS_getgid" 104
def sysGeteuid : Expr := .sym "SYS_geteuid" 107
def sysGetegid : Expr := .sym "SYS_getegid" 108
def sysGetppid : Expr := .sym "SYS_getppid" 110
def sysSigaltstack : Expr := .sym "SYS_sigaltstack" 131
def sysArchPrctl : Expr := .sym "SYS_arch_prctl" 158
def sysGettid : Expr := .sym "SYS_gettid" 186
def sysSetTidAddress : Expr := .sym "SYS_set_tid_address" 218
def sysClockGettime : Expr := .sym "SYS_clock_gettime" 228
def sysExitGroup : Expr := .sym "SYS_exit_group" 231
def sysSetRobustList : Expr := .sym "SYS_set_robust_list" 273
def sysPrlimit64 : Expr := .sym "SYS_prlimit64" 302
def sysGetrandom : Expr := .sym "SYS_getrandom" 318
/-- `ARCH_GET_FS`: the one arch_prctl code with a pointer. -/
def archGetFs : Expr := .sym "ARCH_GET_FS" 0x1003
/-- `(uint64_t)-errno`, as the ABI returns them. -/
def efault : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)
def enosys : Expr := .sym "ERR(ENOSYS)" (2 ^ 64 - 38)
def e2big : Expr := .sym "ERR(E2BIG)" (2 ^ 64 - 7)
def einval : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)

/-- `[p, p + bound)` lies inside the user half: `p + bound ≤ USER_TOP`,
written with `<` and `+ 1` because the language has `<` alone. -/
def below (p : String) (bound : Expr) : Cond :=
  .lt (.var p) (.add (.sub userTop bound) (.lit 1))

/-- `[p, p + n)` is a range inside the user half, for a length of any
size: `n ≤ USER_TOP` first, so the subtraction cannot wrap in C, then
`p + n ≤ USER_TOP`. -/
def inUser (p n : String) : Cond :=
  .and (.lt (.var n) (.add userTop (.lit 1))) (below p (.var n))

/-- `p` is NULL, or `[p, p + bound)` is inside the user half. -/
def optBelow (p : String) (bound : Expr) : Cond :=
  .or (.eq (.var p) (.lit 0)) (below p bound)

/-- The texts of the calls that touch user memory: the user-access
sites' callers (arch/x86_64/hal/user.c, proc/sys.c). The exec copies
return the error they met (EFAULT, E2BIG) rather than a count, and the
dispatcher returns it; the model sees zero or not. The scratch copies
move a structure of a fixed size between user memory and the thread's
scratch area, which the primitive beside them reads or fills. -/
def writeUserCall : String := "left = sys_write_user(p + i, k)"
def randomCall : String := "left = copy_out_random(p + i, k)"
def execPathCall : String := "left = exec_path(p)"
def argWordCall : String := "left = copy_in_word(v + 8 * i, &w)"
def argStrCall : String := "left = exec_arg(i, w)"
def envWordCall : String := "left = copy_in_word(e + 8 * j, &w)"
def envStrCall : String := "left = exec_env(j, w)"
def waitStatusCall : String := "left = copy_out_word(p, st)"
def iovBaseCall : String := "left = copy_in_word(v + 16 * j, &w)"
def iovLenCall : String := "left = copy_in_word(v + 16 * j + 8, &w)"
def inCall (len : String) : String := s!"left = copy_in_scratch(p, {len})"
def outCall (len : String) : String := s!"left = copy_out_scratch(q, {len})"
def tidAddressCall : String := "ret = sys_set_tid_address(p)"
def fpInCall : String := "left = copy_in_fpu(w)"

/-- A chosen result: the primitive's answer, any value. -/
def result (x : String) : Stmt := .choose x (.lit (2 ^ 64))
/-- A chosen flag: the count a copy left, zero or not. -/
def flag (x : String) : Stmt := .choose x (.lit 2)

/-- The chunk loop: `[p, p + n)` has passed `inUser`; `site` moves
`k ≤ SYS_WRITE_MAX` bytes at `p + i`, `i` advancing by `k`, until `n`
bytes are done or a chunk faults. `ret` ends as `n`, or the bytes done
before the fault, or EFAULT when none were. -/
def chunkLoop (site : String) : Stmt :=
  .seq (.assign "i" (.lit 0))
  (.seq (.assign "left" (.lit 0))
  (.seq (.«while» (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0)))
     (.seq (.assign "k" (.sub (.var "n") (.var "i")))
     (.seq (.ite (.lt writeMax (.var "k")) (.assign "k" writeMax) .skip)
     (.seq (.call site (flag "left"))
           (.ite (.eq (.var "left") (.lit 0))
              (.assign "i" (.add (.var "i") (.var "k"))) .skip)))))
  (.ite (.eq (.var "left") (.lit 0))
     (.assign "ret" (.var "n"))
     (.ite (.eq (.var "i") (.lit 0)) (.assign "ret" efault) (.assign "ret" (.var "i"))))))

/-- `write(fd, p, n)`: check the range, copy and print it in chunks,
return the count or EFAULT. `fd` (a0) is one of the console's: the
case's condition says so (`cases`). -/
def write : Stmt :=
  .seq (.assign "p" (.var "a1"))
  (.seq (.assign "n" (.var "a2"))
  (.ite (inUser "p" "n") (chunkLoop writeUserCall) (.assign "ret" efault)))

/-- `getrandom(p, n, flags)`: the same shape, bytes going the other
way. -/
def getrandom : Stmt :=
  .seq (.assign "p" (.var "a0"))
  (.seq (.assign "n" (.var "a1"))
  (.ite (inUser "p" "n") (chunkLoop randomCall) (.assign "ret" efault)))

/-- writev's work for one iovec once its base and length are in `p`
and `n`: the range checked and written by the chunk loop, the count
added to `tot`; a short write or an error stops the loop. -/
def writevOne : Stmt :=
  .ite (inUser "p" "n")
     (.seq (chunkLoop writeUserCall)
        (.ite (.lt (.var "ret") errFirst)
           (.seq (.assign "tot" (.add (.var "tot") (.var "ret")))
              (.seq (.ite (.ne (.var "ret") (.var "n")) (.assign "ok" (.lit 0)) .skip)
                 (.assign "j" (.add (.var "j") (.lit 1)))))
           (.assign "ok" (.lit 0))))
     (.seq (.assign "ok" (.lit 0)) (.assign "ret" efault))

def writevFail : Stmt := .seq (.assign "ok" (.lit 0)) (.assign "ret" efault)

/-- The iovecs in turn: base and length each read by a site. -/
def writevLoop : Stmt :=
  .«while» (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1)))
    (.seq (.call iovBaseCall (.seq (flag "left") (result "w")))
       (.ite (.ne (.var "left") (.lit 0)) writevFail
          (.seq (.assign "p" (.var "w"))
             (.seq (.call iovLenCall (.seq (flag "left") (result "w")))
                (.ite (.ne (.var "left") (.lit 0)) writevFail
                   (.seq (.assign "n" (.var "w")) writevOne))))))

/-- `writev(fd, iov, cnt)`: at most WRITEV_IOV_MAX iovecs, the vector
checked as a whole; each iovec's base and length read by a site, its
range checked and written by the chunk loop; `tot` sums the counts.
A fault or a short write after some bytes went returns the bytes that
went, as Linux does; before any, the error. -/
def writev : Stmt :=
  .seq (.assign "v" (.var "a1"))
  (.seq (.assign "c" (.var "a2"))
  (.ite (.and (.lt (.var "c") (.add iovMax (.lit 1))) (below "v" iovBytes))
     (.seq (.assign "j" (.lit 0))
     (.seq (.assign "tot" (.lit 0))
     (.seq (.assign "ok" (.lit 1))
     (.seq (.assign "ret" (.lit 0))
     (.seq writevLoop
        (.ite (.ne (.var "tot") (.lit 0))
           (.assign "ret" (.var "tot"))
           (.ite (.eq (.var "ok") (.lit 1)) (.assign "ret" (.lit 0)) .skip)))))))
     (.assign "ret" einval)))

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
  (.ite (optBelow "p" (.lit 4))
     (.seq (.call "ret = sys_wait4(a0, a2, a3, &st)" (result "ret"))
           (.ite (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") errFirst))
              (.seq (.call waitStatusCall (flag "left"))
                    (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
              .skip))
     (.assign "ret" efault))

/-- `clone(flags, stack, ptid, ctid, tls)`: ptid, when given, is
written with the child's id after the call by clone_settid, which
writes only if CLONE_PARENT_SETTID was set (four bytes, as wait4's
status); ctid, when given, is kept by the child for the clear and
wake at its exit when CLONE_CHILD_CLEARTID was set, checked here as
set_tid_address's word is. -/
def cloneSettidCall : String := "left = clone_settid(p, ret)"
def clone : Stmt :=
  .seq (.assign "p" (.var "a2"))
  (.seq (.assign "q" (.var "a3"))
  (.ite (.and (optBelow "p" (.lit 4)) (optBelow "q" (.lit 4)))
     (.seq (.call "ret = sys_clone(a0, a1, a2, a3, a4)" (result "ret"))
           (.ite (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") errFirst))
              (.seq (.call cloneSettidCall (flag "left"))
                    (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
              .skip))
     (.assign "ret" efault)))

/-- A call that takes a structure in and gives one out, either optional:
`p` (NULL or `inLen` bytes) is copied into the thread's scratch area,
the primitive `prim` runs over the scratch, and `q` (NULL or `outLen`
bytes) is filled from it when the primitive succeeded. The primitive's
text names which of the two were given (`p != 0`, `q != 0`) in its
arguments, so it knows what to read and what to fill. -/
def inOut (inArg : Expr) (inLen : Expr) (inName : String)
          (outArg : Expr) (outLen : Expr) (outName : String) (prim : String) : Stmt :=
  .seq (.assign "p" inArg)
  (.seq (.assign "q" outArg)
  (.ite (.and (optBelow "p" inLen) (optBelow "q" outLen))
     (.seq (.assign "left" (.lit 0))
     (.seq (.ite (.ne (.var "p") (.lit 0)) (.call (inCall inName) (flag "left")) .skip)
     (.ite (.ne (.var "left") (.lit 0))
        (.assign "ret" efault)
        (.seq (.call prim (result "ret"))
              (.ite (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") errFirst))
                 (.seq (.call (outCall outName) (flag "left"))
                       (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
                 .skip)))))
     (.assign "ret" efault)))

/-- In only, optional: `p` is NULL or `inLen` bytes copied into the
scratch area; the primitive's text says whether it was given. -/
def inOpt (inArg : Expr) (inLen : Expr) (inName : String) (prim : String) : Stmt :=
  .seq (.assign "p" inArg)
  (.ite (optBelow "p" inLen)
     (.seq (.assign "left" (.lit 0))
     (.seq (.ite (.ne (.var "p") (.lit 0)) (.call (inCall inName) (flag "left")) .skip)
     (.ite (.ne (.var "left") (.lit 0))
        (.assign "ret" efault)
        (.call prim (result "ret")))))
     (.assign "ret" efault))

/-- Out only: `q` must be given. -/
def outOnly (outArg : Expr) (outLen : Expr) (outName : String) (prim : String) : Stmt :=
  .seq (.assign "q" outArg)
  (.ite (below "q" outLen)
     (.seq (.call prim (result "ret"))
           (.ite (.lt (.var "ret") errFirst)
              (.seq (.call (outCall outName) (flag "left"))
                    (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
              .skip))
     (.assign "ret" efault))

/-- In only: `p` must be given. -/
def inOnly (inArg : Expr) (inLen : Expr) (inName : String) (prim : String) : Stmt :=
  .seq (.assign "p" inArg)
  (.ite (below "p" inLen)
     (.seq (.call (inCall inName) (flag "left"))
           (.ite (.ne (.var "left") (.lit 0))
              (.assign "ret" efault)
              (.call prim (result "ret"))))
     (.assign "ret" efault))

/-- A call whose result is the trusted primitive's, with no pointer. -/
def plain (text : String) : Stmt := .call text (result "ret")

/-- `rt_sigaction(sig, act, oact, size)`. -/
def rtSigaction : Stmt :=
  inOut (.var "a1") sigactionLen "SIGACTION_LEN" (.var "a2") sigactionLen "SIGACTION_LEN"
        "ret = sys_rt_sigaction(a0, p != 0, q != 0, a3)"
/-- `rt_sigprocmask(how, set, oset, size)`. -/
def rtSigprocmask : Stmt :=
  inOut (.var "a1") sigsetLen "SIGSET_LEN" (.var "a2") sigsetLen "SIGSET_LEN"
        "ret = sys_rt_sigprocmask(a0, p != 0, q != 0, a3)"
/-- `prlimit64(pid, resource, new, old)`. -/
def prlimit64 : Stmt :=
  inOut (.var "a2") rlimitLen "RLIMIT_LEN" (.var "a3") rlimitLen "RLIMIT_LEN"
        "ret = sys_prlimit64(a0, a1, p != 0, q != 0)"
/-- `clock_gettime(clock, tp)`. -/
def clockGettime : Stmt :=
  outOnly (.var "a1") timespecLen "TIMESPEC_LEN" "ret = sys_clock_gettime(a0)"
/-- `uname(buf)`. -/
def uname : Stmt :=
  outOnly (.var "a0") utsLen "UTS_LEN" "ret = sys_uname()"
/-- `nanosleep(req, rem)`: rem is never written (no signal interrupts
a sleep yet). -/
def nanosleep : Stmt :=
  inOnly (.var "a0") timespecLen "TIMESPEC_LEN" "ret = sys_nanosleep()"
/-- `futex(uaddr, op, val, timeout, uaddr2, val3)`: the word at uaddr
is read under the sleep-queue lock through the non-faulting site
(proc/sys.c, scheduler/sleepq.c), so the dispatcher checks it as it
checks any pointer, four bytes inside the user half; for a wait the
fourth argument is a timespec copied in when given, for the other
operations a count. uaddr2 is a key, never accessed. -/
def futexWaitOp : Expr := .sym "FUTEX_WAIT" 0
def futexWaitPrivate : Expr := .sym "(FUTEX_WAIT | FUTEX_PRIVATE_FLAG)" 128
def futexIsWait : Cond := .or (.eq (.var "a1") futexWaitOp) (.eq (.var "a1") futexWaitPrivate)
def futex : Stmt :=
  .seq (.assign "w" (.var "a0"))
  (.ite (below "w" (.lit 4))
     (.ite futexIsWait
        (inOpt (.var "a3") timespecLen "TIMESPEC_LEN" "ret = sys_futex(w, a1, a2, p != 0, a3, a4, a5)")
        (plain "ret = sys_futex(w, a1, a2, false, a3, a4, a5)"))
     (.assign "ret" efault))
/-- `clock_nanosleep(clock, flags, req, rem)`: req copied in; rem is
not written (nothing is left: the call restarts or returns EINTR). -/
def clockNanosleep : Stmt :=
  inOnly (.var "a2") timespecLen "TIMESPEC_LEN" "ret = sys_clock_nanosleep(a0, a1)"
/-- `arch_prctl(code, addr)`: ARCH_GET_FS writes a word; the other
codes take addr as a value. -/
def archPrctl : Stmt :=
  .ite (.eq (.var "a0") archGetFs)
     (outOnly (.var "a1") (.lit 8) "8" "ret = sys_arch_prctl_get_fs()")
     (plain "ret = sys_arch_prctl(a0, a1)")
/-- `set_tid_address(p)`: the kernel writes the word at exit, so the
pointer is checked now (NULL, or four bytes inside the user half) and
the primitive keeps it; a bad one is kept as NULL, which Linux's exit
write would silently fail on. -/
def setTidAddress : Stmt :=
  .seq (.assign "p" (.var "a0"))
  (.seq (.ite (optBelow "p" (.lit 4)) .skip (.assign "p" (.lit 0)))
        (.call tidAddressCall (result "ret")))

/-- `sigaltstack(ss, old)`. -/
def sigaltstack : Stmt :=
  inOut (.var "a0") stackLen "STACK_T_LEN" (.var "a1") stackLen "STACK_T_LEN"
        "ret = sys_sigaltstack(p != 0, q != 0)"

/-- `rt_sigreturn()`: the frame is where the user's stack pointer is,
which the first primitive reports; whatever it reports is checked
like any pointer before the ucontext is copied into the scratch area.
The ucontext names the floating-point image by a pointer, which the
second primitive reads out of the scratch area and the dispatcher
checks before the image is copied; NULL means none. A frame that
fails a check or a copy ends the group with SIGSEGV
(`sys_sigreturn_fail`), as Linux does; otherwise the trusted
`sys_rt_sigreturn` rewrites the thread's frame from the scratch area
and returns the restored rax. -/
def rtSigreturn : Stmt :=
  .seq (.call "p = sys_sigreturn_sp()" (result "p"))
  (.ite (below "p" ucLen)
     (.seq (.call (inCall "SIGFRAME_UC_LEN") (flag "left"))
     (.ite (.ne (.var "left") (.lit 0))
        (.call "ret = sys_sigreturn_fail()" (result "ret"))
        (.seq (.call "w = sys_sigreturn_fpstate()" (result "w"))
        (.seq (.ite (.eq (.var "w") (.lit 0))
                 .skip
                 (.ite (below "w" fpLen)
                    (.call fpInCall (flag "left"))
                    (.assign "left" (.lit 1))))
              (.ite (.ne (.var "left") (.lit 0))
                 (.call "ret = sys_sigreturn_fail()" (result "ret"))
                 (.call "ret = sys_rt_sigreturn()" (result "ret")))))))
     (.call "ret = sys_sigreturn_fail()" (result "ret")))

/-- The call's number is `nr`. -/
def on (nr : Expr) : Cond := .eq (.var "nr") nr

/-- The descriptors that exist until files do (PLAN.md, item 13): 0,
1 and 2, the console. -/
def fdConsoleCount : Expr := .sym "FD_CONSOLE_COUNT" 3
def consoleFd : Cond := .lt (.var "a0") fdConsoleCount
def ebadf : Expr := .sym "ERR(EBADF)" (2 ^ 64 - 9)

/-- The cases in the order the dispatcher tests them. write and
writev are taken when the descriptor is one of the console's; any
other descriptor falls to their second cases at the end, EBADF,
whatever the pointer (the order Linux checks in). New cases go at
the end, so the pcs the proof names do not move. -/
def cases : List (Cond × Stmt) :=
  [(.and (on sysWrite) consoleFd, write),
   (.and (on sysWritev) consoleFd, writev),
   (on sysExecve, execve),
   (on sysWait4, wait4),
   (on sysExit, .seq (.prim "sys_exit") (.assign "ret" (.lit 0))),
   (on sysExitGroup, .seq (.prim "sys_exit_group") (.assign "ret" (.lit 0))),
   (on sysGetpid, plain "ret = sys_getpid()"),
   (on sysGettid, plain "ret = sys_gettid()"),
   (on sysGetppid, plain "ret = sys_getppid()"),
   (on sysClone, clone),
   (on sysFork, plain "ret = sys_fork()"),
   (on sysVfork, plain "ret = sys_vfork()"),
   (on sysKill, plain "ret = sys_kill(a0, a1)"),
   (on sysRtSigaction, rtSigaction),
   (on sysRtSigprocmask, rtSigprocmask),
   (on sysPrlimit64, prlimit64),
   (on sysClockGettime, clockGettime),
   (on sysNanosleep, nanosleep),
   (on sysUname, uname),
   (on sysGetrandom, getrandom),
   (on sysArchPrctl, archPrctl),
   (on sysSetTidAddress, setTidAddress),
   (on sysSetRobustList, plain "ret = sys_set_robust_list(a0, a1)"),
   (on sysBrk, plain "ret = sys_brk(a0)"),
   (on sysMmap, plain "ret = sys_mmap(a0, a1, a2, a3, a4, a5)"),
   (on sysMunmap, plain "ret = sys_munmap(a0, a1)"),
   (on sysMadvise, plain "ret = sys_madvise(a0, a1, a2)"),
   (on sysIoctl, plain "ret = sys_ioctl(a0, a1)"),
   (on sysSchedYield, plain "ret = sys_sched_yield()"),
   (on sysGetuid, plain "ret = sys_getuid()"),
   (on sysGeteuid, plain "ret = sys_getuid()"),
   (on sysGetgid, plain "ret = sys_getgid()"),
   (on sysGetegid, plain "ret = sys_getgid()"),
   (on sysSigaltstack, sigaltstack),
   (on sysRtSigreturn, rtSigreturn),
   (on sysWrite, .assign "ret" ebadf),
   (on sysWritev, .assign "ret" ebadf),
   (on sysMprotect, plain "ret = sys_mprotect(a0, a1, a2)"),
   (on sysFutex, futex),
   (on sysTkill, plain "ret = sys_tkill(a0, a1)"),
   (on sysTgkill, plain "ret = sys_tgkill(a0, a1, a2)"),
   (on sysClockNanosleep, clockNanosleep)]

/-- `syscall_dispatch(nr, a0, ..., a5)`: the cases in turn, ENOSYS for
any other number. -/
def dispatch : Stmt :=
  cases.foldr (fun c acc => .ite c.1 c.2 acc) (.assign "ret" enosys)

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
    (.seq (result "a5")
          dispatch)))))))

def prog : List Instr := compile test 0

/-! The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
set_option maxRecDepth 16000 in
theorem prog_eq : prog =
    [
      .br .tt 491,   -- 0
      .choose "nr" (.lit 18446744073709551616),   -- 1
      .choose "a0" (.lit 18446744073709551616),   -- 2
      .choose "a1" (.lit 18446744073709551616),   -- 3
      .choose "a2" (.lit 18446744073709551616),   -- 4
      .choose "a3" (.lit 18446744073709551616),   -- 5
      .choose "a4" (.lit 18446744073709551616),   -- 6
      .choose "a5" (.lit 18446744073709551616),   -- 7
      .br (.and (.eq (.var "nr") (.sym "SYS_write" 1)) (.lt (.var "a0") (.sym "FD_CONSOLE_COUNT" 3))) 34,   -- 8
      .assign "p" (.var "a1"),   -- 9
      .assign "n" (.var "a2"),   -- 10
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 32,   -- 11
      .assign "i" (.lit 0),   -- 12
      .assign "left" (.lit 0),   -- 13
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 24,   -- 14
      .assign "k" (.sub (.var "n") (.var "i")),   -- 15
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 19,   -- 16
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 17
      .jmp 19,   -- 18
      .choose "left" (.lit 2),   -- 19
      .br (.eq (.var "left") (.lit 0)) 23,   -- 20
      .assign "i" (.add (.var "i") (.var "k")),   -- 21
      .jmp 23,   -- 22
      .jmp 14,   -- 23
      .br (.eq (.var "left") (.lit 0)) 27,   -- 24
      .assign "ret" (.var "n"),   -- 25
      .jmp 31,   -- 26
      .br (.eq (.var "i") (.lit 0)) 30,   -- 27
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 28
      .jmp 31,   -- 29
      .assign "ret" (.var "i"),   -- 30
      .jmp 33,   -- 31
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 32
      .jmp 490,   -- 33
      .br (.and (.eq (.var "nr") (.sym "SYS_writev" 20)) (.lt (.var "a0") (.sym "FD_CONSOLE_COUNT" 3))) 98,   -- 34
      .assign "v" (.var "a1"),   -- 35
      .assign "c" (.var "a2"),   -- 36
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 96,   -- 37
      .assign "j" (.lit 0),   -- 38
      .assign "tot" (.lit 0),   -- 39
      .assign "ok" (.lit 1),   -- 40
      .assign "ret" (.lit 0),   -- 41
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 89,   -- 42
      .choose "left" (.lit 2),   -- 43
      .choose "w" (.lit 18446744073709551616),   -- 44
      .br (.ne (.var "left") (.lit 0)) 49,   -- 45
      .assign "ok" (.lit 0),   -- 46
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 47
      .jmp 88,   -- 48
      .assign "p" (.var "w"),   -- 49
      .choose "left" (.lit 2),   -- 50
      .choose "w" (.lit 18446744073709551616),   -- 51
      .br (.ne (.var "left") (.lit 0)) 56,   -- 52
      .assign "ok" (.lit 0),   -- 53
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 54
      .jmp 88,   -- 55
      .assign "n" (.var "w"),   -- 56
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 86,   -- 57
      .assign "i" (.lit 0),   -- 58
      .assign "left" (.lit 0),   -- 59
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 70,   -- 60
      .assign "k" (.sub (.var "n") (.var "i")),   -- 61
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 65,   -- 62
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 63
      .jmp 65,   -- 64
      .choose "left" (.lit 2),   -- 65
      .br (.eq (.var "left") (.lit 0)) 69,   -- 66
      .assign "i" (.add (.var "i") (.var "k")),   -- 67
      .jmp 69,   -- 68
      .jmp 60,   -- 69
      .br (.eq (.var "left") (.lit 0)) 73,   -- 70
      .assign "ret" (.var "n"),   -- 71
      .jmp 77,   -- 72
      .br (.eq (.var "i") (.lit 0)) 76,   -- 73
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 74
      .jmp 77,   -- 75
      .assign "ret" (.var "i"),   -- 76
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 84,   -- 77
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 78
      .br (.ne (.var "ret") (.var "n")) 82,   -- 79
      .assign "ok" (.lit 0),   -- 80
      .jmp 82,   -- 81
      .assign "j" (.add (.var "j") (.lit 1)),   -- 82
      .jmp 85,   -- 83
      .assign "ok" (.lit 0),   -- 84
      .jmp 88,   -- 85
      .assign "ok" (.lit 0),   -- 86
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 87
      .jmp 42,   -- 88
      .br (.ne (.var "tot") (.lit 0)) 92,   -- 89
      .assign "ret" (.var "tot"),   -- 90
      .jmp 95,   -- 91
      .br (.eq (.var "ok") (.lit 1)) 95,   -- 92
      .assign "ret" (.lit 0),   -- 93
      .jmp 95,   -- 94
      .jmp 97,   -- 95
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 96
      .jmp 490,   -- 97
      .br (.eq (.var "nr") (.sym "SYS_execve" 59)) 165,   -- 98
      .assign "p" (.var "a0"),   -- 99
      .assign "v" (.var "a1"),   -- 100
      .assign "e" (.var "a2"),   -- 101
      .br (.and (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) (.and (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))) (.lt (.var "e") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))))) 163,   -- 102
      .prim "exec_begin",   -- 103
      .choose "left" (.lit 2),   -- 104
      .br (.ne (.var "left") (.lit 0)) 108,   -- 105
      .assign "ret" (.var "left"),   -- 106
      .jmp 162,   -- 107
      .assign "ret" (.lit 0),   -- 108
      .assign "i" (.lit 0),   -- 109
      .assign "argc" (.sym "EXEC_ARGV_MAX" 32),   -- 110
      .br (.and (.lt (.var "i") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 130,   -- 111
      .choose "left" (.lit 2),   -- 112
      .choose "w" (.lit 18446744073709551616),   -- 113
      .br (.ne (.var "left") (.lit 0)) 117,   -- 114
      .assign "ret" (.var "left"),   -- 115
      .jmp 129,   -- 116
      .br (.eq (.var "w") (.lit 0)) 121,   -- 117
      .assign "argc" (.var "i"),   -- 118
      .assign "i" (.sym "EXEC_ARGV_MAX" 32),   -- 119
      .jmp 129,   -- 120
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 128,   -- 121
      .choose "left" (.lit 2),   -- 122
      .br (.ne (.var "left") (.lit 0)) 126,   -- 123
      .assign "ret" (.var "left"),   -- 124
      .jmp 126,   -- 125
      .assign "i" (.add (.var "i") (.lit 1)),   -- 126
      .jmp 129,   -- 127
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 128
      .jmp 111,   -- 129
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "argc") (.sym "EXEC_ARGV_MAX" 32))) 133,   -- 130
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 131
      .jmp 133,   -- 132
      .br (.eq (.var "ret") (.lit 0)) 159,   -- 133
      .assign "j" (.lit 0),   -- 134
      .assign "envc" (.sym "EXEC_ARGV_MAX" 32),   -- 135
      .br (.and (.lt (.var "j") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 155,   -- 136
      .choose "left" (.lit 2),   -- 137
      .choose "w" (.lit 18446744073709551616),   -- 138
      .br (.ne (.var "left") (.lit 0)) 142,   -- 139
      .assign "ret" (.var "left"),   -- 140
      .jmp 154,   -- 141
      .br (.eq (.var "w") (.lit 0)) 146,   -- 142
      .assign "envc" (.var "j"),   -- 143
      .assign "j" (.sym "EXEC_ARGV_MAX" 32),   -- 144
      .jmp 154,   -- 145
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 153,   -- 146
      .choose "left" (.lit 2),   -- 147
      .br (.ne (.var "left") (.lit 0)) 151,   -- 148
      .assign "ret" (.var "left"),   -- 149
      .jmp 151,   -- 150
      .assign "j" (.add (.var "j") (.lit 1)),   -- 151
      .jmp 154,   -- 152
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 153
      .jmp 136,   -- 154
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "envc") (.sym "EXEC_ARGV_MAX" 32))) 158,   -- 155
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 156
      .jmp 158,   -- 157
      .jmp 159,   -- 158
      .br (.eq (.var "ret") (.lit 0)) 162,   -- 159
      .choose "ret" (.lit 18446744073709551616),   -- 160
      .jmp 162,   -- 161
      .jmp 164,   -- 162
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 163
      .jmp 490,   -- 164
      .br (.eq (.var "nr") (.sym "SYS_wait4" 61)) 178,   -- 165
      .assign "p" (.var "a1"),   -- 166
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 176,   -- 167
      .choose "ret" (.lit 18446744073709551616),   -- 168
      .br (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 175,   -- 169
      .choose "left" (.lit 2),   -- 170
      .br (.ne (.var "left") (.lit 0)) 174,   -- 171
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 172
      .jmp 174,   -- 173
      .jmp 175,   -- 174
      .jmp 177,   -- 175
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 176
      .jmp 490,   -- 177
      .br (.eq (.var "nr") (.sym "SYS_exit" 60)) 182,   -- 178
      .prim "sys_exit",   -- 179
      .assign "ret" (.lit 0),   -- 180
      .jmp 490,   -- 181
      .br (.eq (.var "nr") (.sym "SYS_exit_group" 231)) 186,   -- 182
      .prim "sys_exit_group",   -- 183
      .assign "ret" (.lit 0),   -- 184
      .jmp 490,   -- 185
      .br (.eq (.var "nr") (.sym "SYS_getpid" 39)) 189,   -- 186
      .choose "ret" (.lit 18446744073709551616),   -- 187
      .jmp 490,   -- 188
      .br (.eq (.var "nr") (.sym "SYS_gettid" 186)) 192,   -- 189
      .choose "ret" (.lit 18446744073709551616),   -- 190
      .jmp 490,   -- 191
      .br (.eq (.var "nr") (.sym "SYS_getppid" 110)) 195,   -- 192
      .choose "ret" (.lit 18446744073709551616),   -- 193
      .jmp 490,   -- 194
      .br (.eq (.var "nr") (.sym "SYS_clone" 56)) 209,   -- 195
      .assign "p" (.var "a2"),   -- 196
      .assign "q" (.var "a3"),   -- 197
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))))) 207,   -- 198
      .choose "ret" (.lit 18446744073709551616),   -- 199
      .br (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 206,   -- 200
      .choose "left" (.lit 2),   -- 201
      .br (.ne (.var "left") (.lit 0)) 205,   -- 202
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 203
      .jmp 205,   -- 204
      .jmp 206,   -- 205
      .jmp 208,   -- 206
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 207
      .jmp 490,   -- 208
      .br (.eq (.var "nr") (.sym "SYS_fork" 57)) 212,   -- 209
      .choose "ret" (.lit 18446744073709551616),   -- 210
      .jmp 490,   -- 211
      .br (.eq (.var "nr") (.sym "SYS_vfork" 58)) 215,   -- 212
      .choose "ret" (.lit 18446744073709551616),   -- 213
      .jmp 490,   -- 214
      .br (.eq (.var "nr") (.sym "SYS_kill" 62)) 218,   -- 215
      .choose "ret" (.lit 18446744073709551616),   -- 216
      .jmp 490,   -- 217
      .br (.eq (.var "nr") (.sym "SYS_rt_sigaction" 13)) 239,   -- 218
      .assign "p" (.var "a1"),   -- 219
      .assign "q" (.var "a2"),   -- 220
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGACTION_LEN" 32)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGACTION_LEN" 32)) (.lit 1))))) 237,   -- 221
      .assign "left" (.lit 0),   -- 222
      .br (.ne (.var "p") (.lit 0)) 226,   -- 223
      .choose "left" (.lit 2),   -- 224
      .jmp 226,   -- 225
      .br (.ne (.var "left") (.lit 0)) 229,   -- 226
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 227
      .jmp 236,   -- 228
      .choose "ret" (.lit 18446744073709551616),   -- 229
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 236,   -- 230
      .choose "left" (.lit 2),   -- 231
      .br (.ne (.var "left") (.lit 0)) 235,   -- 232
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 233
      .jmp 235,   -- 234
      .jmp 236,   -- 235
      .jmp 238,   -- 236
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 237
      .jmp 490,   -- 238
      .br (.eq (.var "nr") (.sym "SYS_rt_sigprocmask" 14)) 260,   -- 239
      .assign "p" (.var "a1"),   -- 240
      .assign "q" (.var "a2"),   -- 241
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))))) 258,   -- 242
      .assign "left" (.lit 0),   -- 243
      .br (.ne (.var "p") (.lit 0)) 247,   -- 244
      .choose "left" (.lit 2),   -- 245
      .jmp 247,   -- 246
      .br (.ne (.var "left") (.lit 0)) 250,   -- 247
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 248
      .jmp 257,   -- 249
      .choose "ret" (.lit 18446744073709551616),   -- 250
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 257,   -- 251
      .choose "left" (.lit 2),   -- 252
      .br (.ne (.var "left") (.lit 0)) 256,   -- 253
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 254
      .jmp 256,   -- 255
      .jmp 257,   -- 256
      .jmp 259,   -- 257
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 258
      .jmp 490,   -- 259
      .br (.eq (.var "nr") (.sym "SYS_prlimit64" 302)) 281,   -- 260
      .assign "p" (.var "a2"),   -- 261
      .assign "q" (.var "a3"),   -- 262
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RLIMIT_LEN" 16)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RLIMIT_LEN" 16)) (.lit 1))))) 279,   -- 263
      .assign "left" (.lit 0),   -- 264
      .br (.ne (.var "p") (.lit 0)) 268,   -- 265
      .choose "left" (.lit 2),   -- 266
      .jmp 268,   -- 267
      .br (.ne (.var "left") (.lit 0)) 271,   -- 268
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 269
      .jmp 278,   -- 270
      .choose "ret" (.lit 18446744073709551616),   -- 271
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 278,   -- 272
      .choose "left" (.lit 2),   -- 273
      .br (.ne (.var "left") (.lit 0)) 277,   -- 274
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 275
      .jmp 277,   -- 276
      .jmp 278,   -- 277
      .jmp 280,   -- 278
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 279
      .jmp 490,   -- 280
      .br (.eq (.var "nr") (.sym "SYS_clock_gettime" 228)) 294,   -- 281
      .assign "q" (.var "a1"),   -- 282
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 292,   -- 283
      .choose "ret" (.lit 18446744073709551616),   -- 284
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 291,   -- 285
      .choose "left" (.lit 2),   -- 286
      .br (.ne (.var "left") (.lit 0)) 290,   -- 287
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 288
      .jmp 290,   -- 289
      .jmp 291,   -- 290
      .jmp 293,   -- 291
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 292
      .jmp 490,   -- 293
      .br (.eq (.var "nr") (.sym "SYS_nanosleep" 35)) 305,   -- 294
      .assign "p" (.var "a0"),   -- 295
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 303,   -- 296
      .choose "left" (.lit 2),   -- 297
      .br (.ne (.var "left") (.lit 0)) 301,   -- 298
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 299
      .jmp 302,   -- 300
      .choose "ret" (.lit 18446744073709551616),   -- 301
      .jmp 304,   -- 302
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 303
      .jmp 490,   -- 304
      .br (.eq (.var "nr") (.sym "SYS_uname" 63)) 318,   -- 305
      .assign "q" (.var "a0"),   -- 306
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "UTS_LEN" 390)) (.lit 1))) 316,   -- 307
      .choose "ret" (.lit 18446744073709551616),   -- 308
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 315,   -- 309
      .choose "left" (.lit 2),   -- 310
      .br (.ne (.var "left") (.lit 0)) 314,   -- 311
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 312
      .jmp 314,   -- 313
      .jmp 315,   -- 314
      .jmp 317,   -- 315
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 316
      .jmp 490,   -- 317
      .br (.eq (.var "nr") (.sym "SYS_getrandom" 318)) 344,   -- 318
      .assign "p" (.var "a0"),   -- 319
      .assign "n" (.var "a1"),   -- 320
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 342,   -- 321
      .assign "i" (.lit 0),   -- 322
      .assign "left" (.lit 0),   -- 323
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 334,   -- 324
      .assign "k" (.sub (.var "n") (.var "i")),   -- 325
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 329,   -- 326
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 327
      .jmp 329,   -- 328
      .choose "left" (.lit 2),   -- 329
      .br (.eq (.var "left") (.lit 0)) 333,   -- 330
      .assign "i" (.add (.var "i") (.var "k")),   -- 331
      .jmp 333,   -- 332
      .jmp 324,   -- 333
      .br (.eq (.var "left") (.lit 0)) 337,   -- 334
      .assign "ret" (.var "n"),   -- 335
      .jmp 341,   -- 336
      .br (.eq (.var "i") (.lit 0)) 340,   -- 337
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 338
      .jmp 341,   -- 339
      .assign "ret" (.var "i"),   -- 340
      .jmp 343,   -- 341
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 342
      .jmp 490,   -- 343
      .br (.eq (.var "nr") (.sym "SYS_arch_prctl" 158)) 360,   -- 344
      .br (.eq (.var "a0") (.sym "ARCH_GET_FS" 4099)) 358,   -- 345
      .assign "q" (.var "a1"),   -- 346
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 356,   -- 347
      .choose "ret" (.lit 18446744073709551616),   -- 348
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 355,   -- 349
      .choose "left" (.lit 2),   -- 350
      .br (.ne (.var "left") (.lit 0)) 354,   -- 351
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 352
      .jmp 354,   -- 353
      .jmp 355,   -- 354
      .jmp 357,   -- 355
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 356
      .jmp 359,   -- 357
      .choose "ret" (.lit 18446744073709551616),   -- 358
      .jmp 490,   -- 359
      .br (.eq (.var "nr") (.sym "SYS_set_tid_address" 218)) 367,   -- 360
      .assign "p" (.var "a0"),   -- 361
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 364,   -- 362
      .jmp 365,   -- 363
      .assign "p" (.lit 0),   -- 364
      .choose "ret" (.lit 18446744073709551616),   -- 365
      .jmp 490,   -- 366
      .br (.eq (.var "nr") (.sym "SYS_set_robust_list" 273)) 370,   -- 367
      .choose "ret" (.lit 18446744073709551616),   -- 368
      .jmp 490,   -- 369
      .br (.eq (.var "nr") (.sym "SYS_brk" 12)) 373,   -- 370
      .choose "ret" (.lit 18446744073709551616),   -- 371
      .jmp 490,   -- 372
      .br (.eq (.var "nr") (.sym "SYS_mmap" 9)) 376,   -- 373
      .choose "ret" (.lit 18446744073709551616),   -- 374
      .jmp 490,   -- 375
      .br (.eq (.var "nr") (.sym "SYS_munmap" 11)) 379,   -- 376
      .choose "ret" (.lit 18446744073709551616),   -- 377
      .jmp 490,   -- 378
      .br (.eq (.var "nr") (.sym "SYS_madvise" 28)) 382,   -- 379
      .choose "ret" (.lit 18446744073709551616),   -- 380
      .jmp 490,   -- 381
      .br (.eq (.var "nr") (.sym "SYS_ioctl" 16)) 385,   -- 382
      .choose "ret" (.lit 18446744073709551616),   -- 383
      .jmp 490,   -- 384
      .br (.eq (.var "nr") (.sym "SYS_sched_yield" 24)) 388,   -- 385
      .choose "ret" (.lit 18446744073709551616),   -- 386
      .jmp 490,   -- 387
      .br (.eq (.var "nr") (.sym "SYS_getuid" 102)) 391,   -- 388
      .choose "ret" (.lit 18446744073709551616),   -- 389
      .jmp 490,   -- 390
      .br (.eq (.var "nr") (.sym "SYS_geteuid" 107)) 394,   -- 391
      .choose "ret" (.lit 18446744073709551616),   -- 392
      .jmp 490,   -- 393
      .br (.eq (.var "nr") (.sym "SYS_getgid" 104)) 397,   -- 394
      .choose "ret" (.lit 18446744073709551616),   -- 395
      .jmp 490,   -- 396
      .br (.eq (.var "nr") (.sym "SYS_getegid" 108)) 400,   -- 397
      .choose "ret" (.lit 18446744073709551616),   -- 398
      .jmp 490,   -- 399
      .br (.eq (.var "nr") (.sym "SYS_sigaltstack" 131)) 421,   -- 400
      .assign "p" (.var "a0"),   -- 401
      .assign "q" (.var "a1"),   -- 402
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STACK_T_LEN" 24)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STACK_T_LEN" 24)) (.lit 1))))) 419,   -- 403
      .assign "left" (.lit 0),   -- 404
      .br (.ne (.var "p") (.lit 0)) 408,   -- 405
      .choose "left" (.lit 2),   -- 406
      .jmp 408,   -- 407
      .br (.ne (.var "left") (.lit 0)) 411,   -- 408
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 409
      .jmp 418,   -- 410
      .choose "ret" (.lit 18446744073709551616),   -- 411
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 418,   -- 412
      .choose "left" (.lit 2),   -- 413
      .br (.ne (.var "left") (.lit 0)) 417,   -- 414
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 415
      .jmp 417,   -- 416
      .jmp 418,   -- 417
      .jmp 420,   -- 418
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 419
      .jmp 490,   -- 420
      .br (.eq (.var "nr") (.sym "SYS_rt_sigreturn" 15)) 442,   -- 421
      .choose "p" (.lit 18446744073709551616),   -- 422
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGFRAME_UC_LEN" 304)) (.lit 1))) 440,   -- 423
      .choose "left" (.lit 2),   -- 424
      .br (.ne (.var "left") (.lit 0)) 428,   -- 425
      .choose "ret" (.lit 18446744073709551616),   -- 426
      .jmp 439,   -- 427
      .choose "w" (.lit 18446744073709551616),   -- 428
      .br (.eq (.var "w") (.lit 0)) 431,   -- 429
      .jmp 435,   -- 430
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "FPSTATE_LEN" 512)) (.lit 1))) 434,   -- 431
      .choose "left" (.lit 2),   -- 432
      .jmp 435,   -- 433
      .assign "left" (.lit 1),   -- 434
      .br (.ne (.var "left") (.lit 0)) 438,   -- 435
      .choose "ret" (.lit 18446744073709551616),   -- 436
      .jmp 439,   -- 437
      .choose "ret" (.lit 18446744073709551616),   -- 438
      .jmp 441,   -- 439
      .choose "ret" (.lit 18446744073709551616),   -- 440
      .jmp 490,   -- 441
      .br (.eq (.var "nr") (.sym "SYS_write" 1)) 445,   -- 442
      .assign "ret" (.sym "ERR(EBADF)" 18446744073709551607),   -- 443
      .jmp 490,   -- 444
      .br (.eq (.var "nr") (.sym "SYS_writev" 20)) 448,   -- 445
      .assign "ret" (.sym "ERR(EBADF)" 18446744073709551607),   -- 446
      .jmp 490,   -- 447
      .br (.eq (.var "nr") (.sym "SYS_mprotect" 10)) 451,   -- 448
      .choose "ret" (.lit 18446744073709551616),   -- 449
      .jmp 490,   -- 450
      .br (.eq (.var "nr") (.sym "SYS_futex" 202)) 472,   -- 451
      .assign "w" (.var "a0"),   -- 452
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 470,   -- 453
      .br (.or (.eq (.var "a1") (.sym "FUTEX_WAIT" 0)) (.eq (.var "a1") (.sym "(FUTEX_WAIT | FUTEX_PRIVATE_FLAG)" 128))) 468,   -- 454
      .assign "p" (.var "a3"),   -- 455
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 466,   -- 456
      .assign "left" (.lit 0),   -- 457
      .br (.ne (.var "p") (.lit 0)) 461,   -- 458
      .choose "left" (.lit 2),   -- 459
      .jmp 461,   -- 460
      .br (.ne (.var "left") (.lit 0)) 464,   -- 461
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 462
      .jmp 465,   -- 463
      .choose "ret" (.lit 18446744073709551616),   -- 464
      .jmp 467,   -- 465
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 466
      .jmp 469,   -- 467
      .choose "ret" (.lit 18446744073709551616),   -- 468
      .jmp 471,   -- 469
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 470
      .jmp 490,   -- 471
      .br (.eq (.var "nr") (.sym "SYS_tkill" 200)) 475,   -- 472
      .choose "ret" (.lit 18446744073709551616),   -- 473
      .jmp 490,   -- 474
      .br (.eq (.var "nr") (.sym "SYS_tgkill" 234)) 478,   -- 475
      .choose "ret" (.lit 18446744073709551616),   -- 476
      .jmp 490,   -- 477
      .br (.eq (.var "nr") (.sym "SYS_clock_nanosleep" 230)) 489,   -- 478
      .assign "p" (.var "a2"),   -- 479
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 487,   -- 480
      .choose "left" (.lit 2),   -- 481
      .br (.ne (.var "left") (.lit 0)) 485,   -- 482
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 483
      .jmp 486,   -- 484
      .choose "ret" (.lit 18446744073709551616),   -- 485
      .jmp 488,   -- 486
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 487
      .jmp 490,   -- 488
      .assign "ret" (.sym "ERR(ENOSYS)" 18446744073709551578),   -- 489
      .jmp 0   -- 490
    ] := by
  decide

/-! ## The sites

The pcs of the calls that touch user memory, each the `choose` its
call body compiles to, and the one call that keeps a pointer for a
later write (set_tid_address). -/

def siteWrite : Nat := 19        -- left = sys_write_user(p + i, k), write's chunk
def siteIovBase : Nat := 43      -- left = copy_in_word(v + 16 * j, &w); its word is 44
def siteIovLen : Nat := 50       -- left = copy_in_word(v + 16 * j + 8, &w); its word is 51
def siteWritevBuf : Nat := 65    -- left = sys_write_user(p + i, k), writev's chunk
def sitePath : Nat := 104        -- left = exec_path(p)
def siteArgWord : Nat := 112     -- left = copy_in_word(v + 8 * i, &w); its word is 113
def siteArg : Nat := 122         -- left = exec_arg(i, w)
def siteEnvWord : Nat := 137     -- left = copy_in_word(e + 8 * j, &w); its word is 138
def siteEnv : Nat := 147         -- left = exec_env(j, w)
def siteWaitStatus : Nat := 170  -- left = copy_out_word(p, st)
def siteSigactionIn : Nat := 224 -- left = copy_in_scratch(p, SIGACTION_LEN)
def siteSigactionOut : Nat := 231 -- left = copy_out_scratch(q, SIGACTION_LEN)
def siteSigmaskIn : Nat := 245   -- left = copy_in_scratch(p, SIGSET_LEN)
def siteSigmaskOut : Nat := 252  -- left = copy_out_scratch(q, SIGSET_LEN)
def siteRlimitIn : Nat := 266    -- left = copy_in_scratch(p, RLIMIT_LEN)
def siteRlimitOut : Nat := 273   -- left = copy_out_scratch(q, RLIMIT_LEN)
def siteClock : Nat := 286       -- left = copy_out_scratch(q, TIMESPEC_LEN)
def siteSleep : Nat := 297       -- left = copy_in_scratch(p, TIMESPEC_LEN)
def siteUname : Nat := 310       -- left = copy_out_scratch(q, UTS_LEN)
def siteRandom : Nat := 329      -- left = copy_out_random(p + i, k)
def siteGetFs : Nat := 350       -- left = copy_out_scratch(q, 8)
def siteTidAddress : Nat := 365  -- ret = sys_set_tid_address(p): the pointer kept for exit's write
def siteAltstackIn : Nat := 406  -- left = copy_in_scratch(p, STACK_T_LEN)
def siteAltstackOut : Nat := 413 -- left = copy_out_scratch(q, STACK_T_LEN)
def siteSigreturnUc : Nat := 424 -- left = copy_in_scratch(p, SIGFRAME_UC_LEN)
def siteSigreturnFp : Nat := 432 -- left = copy_in_fpu(w)
def siteCloneCtid : Nat := 199   -- ret = sys_clone(a0, a1, a2, a3, a4): q kept by the child for its exit's clear
def siteCloneTid : Nat := 201    -- left = clone_settid(p, ret)
def siteClockSleep : Nat := 481  -- left = copy_in_scratch(p, TIMESPEC_LEN), clock_nanosleep's
def siteFutexIn : Nat := 459     -- left = copy_in_scratch(p, TIMESPEC_LEN), the timeout
def siteFutex : Nat := 464       -- ret = sys_futex(w, ...): the word read under the sleepq lock

set_option maxRecDepth 100000 in
theorem sites_are_calls :
    prog[siteWrite]? = some (.choose "left" (.lit 2)) ∧
    prog[siteIovBase]? = some (.choose "left" (.lit 2)) ∧
    prog[siteIovLen]? = some (.choose "left" (.lit 2)) ∧
    prog[siteWritevBuf]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePath]? = some (.choose "left" (.lit 2)) ∧
    prog[siteArgWord]? = some (.choose "left" (.lit 2)) ∧
    prog[siteArg]? = some (.choose "left" (.lit 2)) ∧
    prog[siteEnvWord]? = some (.choose "left" (.lit 2)) ∧
    prog[siteEnv]? = some (.choose "left" (.lit 2)) ∧
    prog[siteWaitStatus]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSigactionIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSigactionOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSigmaskIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSigmaskOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRlimitIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRlimitOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteClock]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSleep]? = some (.choose "left" (.lit 2)) ∧
    prog[siteUname]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRandom]? = some (.choose "left" (.lit 2)) ∧
    prog[siteGetFs]? = some (.choose "left" (.lit 2)) ∧
    prog[siteTidAddress]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteAltstackIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteAltstackOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSigreturnUc]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSigreturnFp]? = some (.choose "left" (.lit 2)) ∧
    prog[siteCloneCtid]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteCloneTid]? = some (.choose "left" (.lit 2)) ∧
    prog[siteClockSleep]? = some (.choose "left" (.lit 2)) ∧
    prog[siteFutexIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteFutex]? = some (.choose "ret" (.lit 18446744073709551616)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

local notation "T" => (140737488355328 : Nat)

/-- Inside execve after its three pointers passed the check (the
pointers are not written again there). -/
def execRange (pc : Nat) : Prop := 103 ≤ pc ∧ pc ≤ 162
/-- Inside wait4 after the status pointer passed the check. -/
def waitRange (pc : Nat) : Prop := 168 ≤ pc ∧ pc ≤ 169

/-- A CPU at a site holds that site's checked range; a CPU inside a
checked block still holds the block's pointers as checked, and inside
a chunk loop the loop's bookkeeping: `i ≤ n` throughout, `i + k ≤ n`
once the chunk is cut (and `SYS_WRITE_MAX < k` at the instruction that
caps it), `k ≤ SYS_WRITE_MAX` once it is capped. The
blocks are named by pc (prog_eq): the chunk loops of write (12..23),
writev's buffer (58..69) and getrandom (311..322); writev's vector
(38..88, with `j < c` from the loop's test to its increment); the
in-and-out blocks of rt_sigaction (211..225), rt_sigprocmask
(232..246) and prlimit64 (253..267); the out blocks of clock_gettime
(273..280), uname (297..304) and arch_prctl's ARCH_GET_FS (337..344);
set_tid_address's kept pointer (352, 354); sigaltstack's in-and-out
block (393..407); and rt_sigreturn's two copies, each straight after
its check. -/
def InvCpu (c : Cpu) : Prop :=
  (12 ≤ c.pc ∧ c.pc ≤ 23 → c.l "p" + c.l "n" ≤ T) ∧
  (13 ≤ c.pc ∧ c.pc ≤ 23 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 15 → c.l "i" < c.l "n") ∧
  (c.pc = 16 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 17 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (18 ≤ c.pc ∧ c.pc ≤ 21 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteWrite → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (58 ≤ c.pc ∧ c.pc ≤ 69 → c.l "p" + c.l "n" ≤ T) ∧
  (59 ≤ c.pc ∧ c.pc ≤ 69 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 61 → c.l "i" < c.l "n") ∧
  (c.pc = 62 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 63 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (64 ≤ c.pc ∧ c.pc ≤ 67 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteWritevBuf → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (322 ≤ c.pc ∧ c.pc ≤ 333 → c.l "p" + c.l "n" ≤ T) ∧
  (323 ≤ c.pc ∧ c.pc ≤ 333 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 325 → c.l "i" < c.l "n") ∧
  (c.pc = 326 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 327 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (328 ≤ c.pc ∧ c.pc ≤ 331 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteRandom → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (38 ≤ c.pc ∧ c.pc ≤ 88 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (43 ≤ c.pc ∧ c.pc ≤ 82 → c.l "j" < c.l "c") ∧
  (c.pc = siteIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (execRange c.pc → c.l "p" + 256 ≤ T ∧ c.l "v" + 256 ≤ T ∧ c.l "e" + 256 ≤ T) ∧
  (c.pc = sitePath → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteArgWord → c.l "v" + 8 * c.l "i" + 8 ≤ T) ∧
  (c.pc = siteArg → c.l "w" + 256 ≤ T) ∧
  (c.pc = siteEnvWord → c.l "e" + 8 * c.l "j" + 8 ≤ T) ∧
  (c.pc = siteEnv → c.l "w" + 256 ≤ T) ∧
  (waitRange c.pc → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteWaitStatus → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (222 ≤ c.pc ∧ c.pc ≤ 236 → (c.l "p" = 0 ∨ c.l "p" + 32 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 32 ≤ T)) ∧
  (c.pc = siteSigactionIn → c.l "p" ≠ 0 ∧ c.l "p" + 32 ≤ T) ∧
  (c.pc = siteSigactionOut → c.l "q" ≠ 0 ∧ c.l "q" + 32 ≤ T) ∧
  (243 ≤ c.pc ∧ c.pc ≤ 257 → (c.l "p" = 0 ∨ c.l "p" + 8 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 8 ≤ T)) ∧
  (c.pc = siteSigmaskIn → c.l "p" ≠ 0 ∧ c.l "p" + 8 ≤ T) ∧
  (c.pc = siteSigmaskOut → c.l "q" ≠ 0 ∧ c.l "q" + 8 ≤ T) ∧
  (264 ≤ c.pc ∧ c.pc ≤ 278 → (c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 16 ≤ T)) ∧
  (c.pc = siteRlimitIn → c.l "p" ≠ 0 ∧ c.l "p" + 16 ≤ T) ∧
  (c.pc = siteRlimitOut → c.l "q" ≠ 0 ∧ c.l "q" + 16 ≤ T) ∧
  (284 ≤ c.pc ∧ c.pc ≤ 291 → c.l "q" + 16 ≤ T) ∧
  (c.pc = siteClock → c.l "q" + 16 ≤ T) ∧
  (308 ≤ c.pc ∧ c.pc ≤ 315 → c.l "q" + 390 ≤ T) ∧
  (c.pc = siteUname → c.l "q" + 390 ≤ T) ∧
  (348 ≤ c.pc ∧ c.pc ≤ 355 → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteGetFs → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSleep → c.l "p" + 16 ≤ T) ∧
  (c.pc = 363 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteTidAddress → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (404 ≤ c.pc ∧ c.pc ≤ 418 → (c.l "p" = 0 ∨ c.l "p" + 24 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 24 ≤ T)) ∧
  (c.pc = siteAltstackIn → c.l "p" ≠ 0 ∧ c.l "p" + 24 ≤ T) ∧
  (c.pc = siteAltstackOut → c.l "q" ≠ 0 ∧ c.l "q" + 24 ≤ T) ∧
  (c.pc = siteSigreturnUc → c.l "p" + 304 ≤ T) ∧
  (c.pc = siteSigreturnFp → c.l "w" + 512 ≤ T) ∧
  (454 ≤ c.pc ∧ c.pc ≤ 468 → c.l "w" + 4 ≤ T) ∧
  (457 ≤ c.pc ∧ c.pc ≤ 461 → c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧
  (c.pc = siteFutexIn → c.l "p" ≠ 0 ∧ c.l "p" + 16 ≤ T) ∧
  (199 ≤ c.pc ∧ c.pc ≤ 202 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteCloneCtid → c.l "q" = 0 ∨ c.l "q" + 4 ≤ T) ∧
  (c.pc = siteCloneTid → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteFutex → c.l "w" + 4 ≤ T) ∧
  (c.pc = siteClockSleep → c.l "p" + 16 ≤ T)

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteFutexIn, siteFutex, siteClockSleep]

/-- A step of CPU `k` leaves every other CPU as it was. -/
theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

/-- The closer for one pc. Rewrite the step to the new CPU record; cut
the old invariant down to the clauses whose range holds this pc (the
ranges are numerals, so the rest reduce to `True`); for a branch,
split into its two arms, each with a numeral pc and the arm's
condition as a hypothesis; cut the goal down the same way to the
clauses that hold at the new pc; open the expressions and the `upd`s
(the locals' names told apart by `String.reduceEq`); and leave the
arithmetic to `omega`, which then sees a handful of facts rather than
every clause of the invariant. The branch conditions become Props
before `Expr.eval` opens them: afterwards the `decide` instance no
longer matches (HACKING.md, traps). -/
macro "site_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      simp only [step, prog_eq, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self] at $hi:ident
      (try split)
        <;> (try simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteFutexIn, siteFutex, siteClockSleep,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self])
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false] at *)
        <;> omega))

/-! The step theorem in pc windows of 32 (HACKING.md, "pc windows"),
so one window is what Lean holds at a time. Every instruction either
leaves the CPU outside every clause's range, or keeps the clause's
locals, or is the branch of a check whose condition is the clause, or
the assignment the clause's arithmetic follows. A window's edge cases
(a pc outside it) are closed first, before the invariant is in the
context; a pc the closer cannot prove is an error, not a skipped
goal. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hw : (s.cpu c).pc < 32) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 32 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 32 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 64) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 32 .. 64 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 64 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 96) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 64 .. 96 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w3 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 96 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 128) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 96 .. 128 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w4 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 128 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 160) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 128 .. 160 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w5 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 160 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 192) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 160 .. 192 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w6 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 192 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 224) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 192 .. 224 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w7 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 224 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 256) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 224 .. 256 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w8 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 256 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 288) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 256 .. 288 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w9 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 288 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 320) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 288 .. 320 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w10 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 320 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 352) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 320 .. 352 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w11 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 352 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 384) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 352 .. 384 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w12 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 384 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 416) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 384 .. 416 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w13 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 416 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 448) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 416 .. 448 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w14 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 448 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 480) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 448 .. 480 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w15 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 480 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 480 .. 491 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex] at hi
       site_closer hp hi)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 32 ∨ (32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 64) ∨ (64 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 96) ∨ (96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 128) ∨ (128 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 160) ∨ (160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 192) ∨ (192 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 224) ∨ (224 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 256) ∨ (256 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 288) ∨ (288 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 320) ∨ (320 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 352) ∨ (352 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 384) ∨ (384 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 416) ∨ (416 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 448) ∨ (448 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 480) ∨ 480 ≤ (s.cpu c).pc) with hw | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw
    · exact inv_step_w0 s c v h hw
    · exact inv_step_w1 s c v h h1 h2
    · exact inv_step_w2 s c v h h1 h2
    · exact inv_step_w3 s c v h h1 h2
    · exact inv_step_w4 s c v h h1 h2
    · exact inv_step_w5 s c v h h1 h2
    · exact inv_step_w6 s c v h h1 h2
    · exact inv_step_w7 s c v h h1 h2
    · exact inv_step_w8 s c v h h1 h2
    · exact inv_step_w9 s c v h h1 h2
    · exact inv_step_w10 s c v h h1 h2
    · exact inv_step_w11 s c v h h1 h2
    · exact inv_step_w12 s c v h h1 h2
    · exact inv_step_w13 s c v h h1 h2
    · exact inv_step_w14 s c v h h1 h2
    · exact inv_step_w15 s c v h hw
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU satisfies
the invariant: at each user-access site the range it is about to pass
to the primitive is bounded and inside the user half. -/
theorem sites_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-- Read one pc's facts out of the invariant: the clauses whose range
holds the pc, the rest reduced away. -/
macro "at_site " hc:ident hs:ident : tactic =>
  `(tactic| (
      simp only [InvCpu, execRange, waitRange, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteFutexIn, siteFutex, siteClockSleep] at $hc:ident $hs:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self] at $hc:ident
      omega))

/-- write's site: a chunk of at most SYS_WRITE_MAX bytes at `p + i`,
inside the user half. -/
theorem write_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteWrite) :
    (s.cpu c).l "k" ≤ 256 ∧ (s.cpu c).l "p" + (s.cpu c).l "i" + (s.cpu c).l "k" ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- execve's argv read: the word at `v + 8 * i` is inside the user half. -/
theorem argv_word_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteArgWord) :
    (s.cpu c).l "v" + 8 * (s.cpu c).l "i" + 8 ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- A structure copy out: rt_sigaction's old disposition goes to a
pointer that is not NULL and has SIGACTION_LEN bytes inside the user
half. -/
theorem sigaction_out_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteSigactionOut) :
    (s.cpu c).l "q" ≠ 0 ∧ (s.cpu c).l "q" + 32 ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- set_tid_address: the pointer the primitive keeps for the write at
exit is NULL or has four bytes inside the user half. -/
theorem tid_address_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteTidAddress) :
    (s.cpu c).l "p" = 0 ∨ (s.cpu c).l "p" + 4 ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- info: 'Syscall.Dispatch.sites_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sites_checked

/-! ## The sites are the only ones

Syntactically: the texts of the calls in `dispatch`, so a reader can
see which calls there are, and that the sites above are the only calls
given a pointer; the others take numbers, and the primitives (`prim`)
take nothing. -/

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
     iovBaseCall, iovLenCall, writeUserCall,
     execPathCall, argWordCall, argStrCall, envWordCall, envStrCall,
     "ret = sys_exec_image(argc, envc)",
     "ret = sys_wait4(a0, a2, a3, &st)", waitStatusCall,
     "ret = sys_getpid()", "ret = sys_gettid()", "ret = sys_getppid()",
     "ret = sys_clone(a0, a1, a2, a3, a4)", cloneSettidCall,
     "ret = sys_fork()", "ret = sys_vfork()", "ret = sys_kill(a0, a1)",
     inCall "SIGACTION_LEN", "ret = sys_rt_sigaction(a0, p != 0, q != 0, a3)", outCall "SIGACTION_LEN",
     inCall "SIGSET_LEN", "ret = sys_rt_sigprocmask(a0, p != 0, q != 0, a3)", outCall "SIGSET_LEN",
     inCall "RLIMIT_LEN", "ret = sys_prlimit64(a0, a1, p != 0, q != 0)", outCall "RLIMIT_LEN",
     "ret = sys_clock_gettime(a0)", outCall "TIMESPEC_LEN",
     inCall "TIMESPEC_LEN", "ret = sys_nanosleep()",
     "ret = sys_uname()", outCall "UTS_LEN",
     randomCall,
     "ret = sys_arch_prctl_get_fs()", outCall "8", "ret = sys_arch_prctl(a0, a1)",
     tidAddressCall,
     "ret = sys_set_robust_list(a0, a1)", "ret = sys_brk(a0)",
     "ret = sys_mmap(a0, a1, a2, a3, a4, a5)", "ret = sys_munmap(a0, a1)",
     "ret = sys_madvise(a0, a1, a2)", "ret = sys_ioctl(a0, a1)", "ret = sys_sched_yield()",
     "ret = sys_getuid()", "ret = sys_getuid()", "ret = sys_getgid()", "ret = sys_getgid()",
     inCall "STACK_T_LEN", "ret = sys_sigaltstack(p != 0, q != 0)", outCall "STACK_T_LEN",
     "p = sys_sigreturn_sp()", inCall "SIGFRAME_UC_LEN", "ret = sys_sigreturn_fail()",
     "w = sys_sigreturn_fpstate()", fpInCall, "ret = sys_sigreturn_fail()", "ret = sys_rt_sigreturn()",
     "ret = sys_sigreturn_fail()", "ret = sys_mprotect(a0, a1, a2)",
     inCall "TIMESPEC_LEN", "ret = sys_futex(w, a1, a2, p != 0, a3, a4, a5)",
     "ret = sys_futex(w, a1, a2, false, a3, a4, a5)",
     "ret = sys_tkill(a0, a1)", "ret = sys_tgkill(a0, a1, a2)",
     inCall "TIMESPEC_LEN", "ret = sys_clock_nanosleep(a0, a1)"] := by
  decide
theorem prims_eq : primNames dispatch = ["exec_begin", "sys_exit", "sys_exit_group"] := by decide

end Syscall.Dispatch
