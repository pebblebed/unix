-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics
import model.Frame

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
rt_sigreturn, mprotect, futex, tkill, tgkill, clock_nanosleep, and
the file calls (item 13): read, readv, open, openat, close, lseek,
fstat, stat, lstat, newfstatat, getdents64, dup, dup2, dup3, fcntl,
access, faccessat, getcwd, chdir, readlinkat, readlink, pipe2, pipe,
poll, select, pselect6 and ppoll; and sched_getaffinity. Any other
number is ENOSYS. Errors are Linux's:
`(uint64_t)-errno`.

What is proved: every user pointer is checked before use. The
statements of the program that touch user memory are the calls of the
copy primitives (the sites, named by pc below), and at each, in every
reachable state of any number of CPUs under every choice of
arguments, the range the primitive receives is bounded and lies
inside the user half of the address space: the range of a read, a
write or a getdents64 is checked whole and handed to the file layer,
whose emitted copies stay inside it (files/rw.lean, `copy_within`:
the composition is the file layer's half of the argument); a chunk
of a getrandom is at most SYS_WRITE_MAX bytes of a range checked
whole; an iovec or a vector word is inside the vector's checked
bytes; a path or a string has EXEC_STR_MAX bytes; a structure its
fixed size; getcwd's copy out has the length its primitive reported,
drawn at most the checked size; sched_getaffinity's mask the count
its primitive answered, cut to CPUMASK_LEN; and an optional pointer
is NULL or checked. That is each primitive's precondition
(arch/INVARIANTS.md, "User memory access"); whether the range is
mapped is the primitive's business, and it says so by its return
value, which the program turns into EFAULT. set_tid_address keeps a
pointer for a later write, so its primitive is given NULL or a
checked word, which is a site too.

The program has no shared memory: the dispatcher reads its arguments
and writes its result, all locals. So the program is store-free
(`prog_storeFree`), the theorem holds under x86-TSO as under SC
(`sites_checked_tso`, by `Model.ReachT_storeFree`), and the invariant
is per CPU.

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
  could not copy (0 on success; syscall/dispatch_copy.lean carries
  each site's range through the site's two routines, proved as a
  machine in arch/x86_64/hal/uaccess.lean, so what is left to trust
  of a copy primitive is that it asks for a copy inside the range
  its site checked); the others compute over the thread's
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
timespec, a kernel sigset_t, struct kernel_sigaction, struct
rlimit64. -/
def utsLen : Expr := .sym "UTS_LEN" 390
def timespecLen : Expr := .sym "TIMESPEC_LEN" 16
def sigsetLen : Expr := .sym "SIGSET_LEN" 8
def sigactionLen : Expr := .sym "SIGACTION_LEN" 32
def rlimitLen : Expr := .sym "RLIMIT_LEN" 16
/-- A stack_t; the part of a signal frame rt_sigreturn reads (a struct
ucontext); the floating-point image it points to. -/
def stackLen : Expr := .sym "STACK_T_LEN" 24
/-- A struct stat; the scratch area's size, getcwd's bound. -/
def statLen : Expr := .sym "STAT_LEN" 144
def scratchLen : Expr := .sym "SCRATCH_LEN" 512
def ucLen : Expr := .sym "SIGFRAME_UC_LEN" 304
def fpLen : Expr := .sym "FPSTATE_LEN" 512
/-- `ERR_FIRST`: the first of the 4095 error values at the top. -/
def errFirst : Expr := .sym "ERR_FIRST" (2 ^ 64 - 4095)
def sysRead : Expr := .sym "SYS_read" 0
def sysPoll : Expr := .sym "SYS_poll" 7
def sysWrite : Expr := .sym "SYS_write" 1
def sysOpen : Expr := .sym "SYS_open" 2
def sysClose : Expr := .sym "SYS_close" 3
def sysStat : Expr := .sym "SYS_stat" 4
def sysFstat : Expr := .sym "SYS_fstat" 5
def sysLstat : Expr := .sym "SYS_lstat" 6
def sysLseek : Expr := .sym "SYS_lseek" 8
def sysReadv : Expr := .sym "SYS_readv" 19
def sysAccess : Expr := .sym "SYS_access" 21
def sysDup : Expr := .sym "SYS_dup" 32
def sysDup2 : Expr := .sym "SYS_dup2" 33
def sysFcntl : Expr := .sym "SYS_fcntl" 72
def sysGetcwd : Expr := .sym "SYS_getcwd" 79
def sysChdir : Expr := .sym "SYS_chdir" 80
def sysReadlink : Expr := .sym "SYS_readlink" 89
def sysGetdents64 : Expr := .sym "SYS_getdents64" 217
def sysOpenat : Expr := .sym "SYS_openat" 257
def sysNewfstatat : Expr := .sym "SYS_newfstatat" 262
def sysReadlinkat : Expr := .sym "SYS_readlinkat" 267
def sysFaccessat : Expr := .sym "SYS_faccessat" 269
def sysDup3 : Expr := .sym "SYS_dup3" 292
def sysPipe : Expr := .sym "SYS_pipe" 22
def sysPipe2 : Expr := .sym "SYS_pipe2" 293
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
def sysPause : Expr := .sym "SYS_pause" 34
def sysSetpgid : Expr := .sym "SYS_setpgid" 109
def sysGetpgrp : Expr := .sym "SYS_getpgrp" 111
def sysSetsid : Expr := .sym "SYS_setsid" 112
def sysGetpgid : Expr := .sym "SYS_getpgid" 121
def sysGetsid : Expr := .sym "SYS_getsid" 124
def sysRtSigsuspend : Expr := .sym "SYS_rt_sigsuspend" 130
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
def readCall : String := "ret = sys_read(a0, p, n)"
def writeCall : String := "ret = sys_write(a0, p, n)"
def getdentsCall : String := "ret = sys_getdents64(a0, p, n)"
def pathInCall : String := "left = vfs_path_in(p)"
def getcwdCall : String := "left = sys_getcwd(n, &len)"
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

/-- `read`, `write` and `getdents64` on any descriptor: the range
`[p, p + n)` checked whole and handed to the file layer, whose
emitted copies stay inside it (files/rw.lean, `copy_within`); the
call is a site, its range the hypothesis that theorem composes with.
A descriptor that is not open is the file layer's EBADF. -/
def rangeCall (text : String) : Stmt :=
  .seq (.assign "p" (.var "a1"))
  (.seq (.assign "n" (.var "a2"))
  (.ite (inUser "p" "n") (.call text (result "ret")) (.assign "ret" efault)))

def write : Stmt := rangeCall writeCall
def read : Stmt := rangeCall readCall
def getdents64 : Stmt := rangeCall getdentsCall

/-- `getrandom(p, n, flags)`, its flags taken (`grndOk`, the case's
condition): the range checked, then filled in
chunks of SYS_WRITE_MAX by the random source through its site. -/
def getrandom : Stmt :=
  .seq (.assign "p" (.var "a0"))
  (.seq (.assign "n" (.var "a1"))
  (.ite (inUser "p" "n") (chunkLoop randomCall) (.assign "ret" efault)))

/-- writev's and readv's work for one iovec once its base and length
are in `p` and `n`: the range checked and handed to the file layer,
the count added to `tot`; a short transfer or an error stops the
loop. -/
def vecOne (text : String) : Stmt :=
  .ite (inUser "p" "n")
     (.seq (.call text (result "ret"))
        (.ite (.lt (.var "ret") errFirst)
           (.seq (.assign "tot" (.add (.var "tot") (.var "ret")))
              (.seq (.ite (.ne (.var "ret") (.var "n")) (.assign "ok" (.lit 0)) .skip)
                 (.assign "j" (.add (.var "j") (.lit 1)))))
           (.assign "ok" (.lit 0))))
     (.seq (.assign "ok" (.lit 0)) (.assign "ret" efault))

def vecFail : Stmt := .seq (.assign "ok" (.lit 0)) (.assign "ret" efault)

/-- The iovecs in turn: base and length each read by a site. -/
def vecLoop' (text : String) : Stmt :=
  .«while» (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1)))
    (.seq (.call iovBaseCall (.seq (flag "left") (result "w")))
       (.ite (.ne (.var "left") (.lit 0)) vecFail
          (.seq (.assign "p" (.var "w"))
             (.seq (.call iovLenCall (.seq (flag "left") (result "w")))
                (.ite (.ne (.var "left") (.lit 0)) vecFail
                   (.seq (.assign "n" (.var "w")) (vecOne text)))))))

/-- What a vector that fails its check returns: EINVAL for a count
over the bound, as Linux has it, and EFAULT for a vector outside the
user half. One instruction, a result the proof asks nothing of. -/
def vecErrCall : String := "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)"

/-- `writev(fd, iov, cnt)` and `readv`: at most WRITEV_IOV_MAX iovecs,
the vector checked as a whole; each iovec's base and length read by
a site, its range checked and handed to the file layer; `tot` sums
the counts. A fault or a short transfer after some bytes went
returns the bytes that went, as Linux does; before any, the error. -/
def vec (text : String) : Stmt :=
  .seq (.assign "v" (.var "a1"))
  (.seq (.assign "c" (.var "a2"))
  (.ite (.and (.lt (.var "c") (.add iovMax (.lit 1))) (below "v" iovBytes))
     (.seq (.assign "j" (.lit 0))
     (.seq (.assign "tot" (.lit 0))
     (.seq (.assign "ok" (.lit 1))
     (.seq (.assign "ret" (.lit 0))
     (.seq (vecLoop' text)
        (.ite (.ne (.var "tot") (.lit 0))
           (.assign "ret" (.var "tot"))
           (.ite (.eq (.var "ok") (.lit 1)) (.assign "ret" (.lit 0)) .skip)))))))
     (.call vecErrCall (result "ret"))))

def writev : Stmt := vec writeCall
def readv : Stmt := vec readCall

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

/-- Out only, for a call in two halves (pipe2: descriptors reserved,
then installed): after the copy exactly one of two calls, `undo` when
the copy faulted, whose answer is EFAULT, and `commit` when it moved
every byte. The instructions are `outOnly`'s: a call's text is its
body's instructions, `undo`'s the assignment of EFAULT and `commit`'s
none. -/
def outThen (outArg : Expr) (outLen : Expr) (outName : String) (prim undo commit : String) : Stmt :=
  .seq (.assign "q" outArg)
  (.ite (below "q" outLen)
     (.seq (.call prim (result "ret"))
           (.ite (.lt (.var "ret") errFirst)
              (.seq (.call (outCall outName) (flag "left"))
                    (.ite (.ne (.var "left") (.lit 0))
                       (.call undo (.assign "ret" efault))
                       (.call commit .skip)))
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

/-- A call over a path: the pointer `arg` checked for EXEC_STR_MAX
bytes, the path copied into the thread's path buffer by its site
(`vfs_path_in`, exec's copy), then `body`, which names the buffer
by no pointer. -/
def withPath (arg : Expr) (body : Stmt) : Stmt :=
  .seq (.assign "p" arg)
  (.ite (below "p" strMax)
     (.seq (.call pathInCall (flag "left"))
           (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" (.var "left")) body))
     (.assign "ret" efault))

/-- `open(path, flags, mode)` and `openat(dirfd, path, flags, mode)`. -/
def «open» : Stmt := withPath (.var "a0") (plain "ret = sys_openat(AT_FDCWD, a1, a2)")
def openat : Stmt := withPath (.var "a1") (plain "ret = sys_openat(a0, a2, a3)")
/-- `stat`, `lstat` (no filesystem has links), `newfstatat(dirfd,
path, buf, flags)` and `fstat(fd, buf)`: the struct stat out of the
scratch area. -/
def stat : Stmt := withPath (.var "a0") (outOnly (.var "a1") statLen "STAT_LEN" "ret = sys_stat(AT_FDCWD, 0)")
def lstat : Stmt :=
  withPath (.var "a0") (outOnly (.var "a1") statLen "STAT_LEN" "ret = sys_stat(AT_FDCWD, AT_SYMLINK_NOFOLLOW)")
def newfstatat : Stmt := withPath (.var "a1") (outOnly (.var "a2") statLen "STAT_LEN" "ret = sys_stat(a0, a3)")
def fstat : Stmt := outOnly (.var "a1") statLen "STAT_LEN" "ret = sys_fstat(a0)"
/-- `access(path, mode)`, `faccessat(dirfd, path, mode)`, `chdir(path)`,
`readlinkat(dirfd, path, buf, size)`: the last never writes its
buffer, no filesystem having a link to read. -/
def access : Stmt := withPath (.var "a0") (plain "ret = sys_faccessat(AT_FDCWD, a1, 0)")
def faccessat : Stmt := withPath (.var "a1") (plain "ret = sys_faccessat(a0, a2, 0)")
def chdir : Stmt := withPath (.var "a0") (plain "ret = sys_chdir()")
def readlinkat : Stmt := withPath (.var "a1") (plain "ret = sys_readlinkat(a0)")
def readlink : Stmt := withPath (.var "a0") (plain "ret = sys_readlinkat(AT_FDCWD)")
/-- `ioctl(fd, req, arg)`: a request with a structure (the terminal's,
devices/tty/tty.h) has its size reported by `sys_ioctl_len`, at most
SCRATCH_LEN; the structure is copied into the scratch area by a site,
the file's operation runs over it, and it is copied back by another;
a request without one takes `arg` as a value. Both copies move the
whole structure whichever way the request does (a buffer given for a
result is readable too), which keeps one shape for every request. -/
def ioctlLenCall : String := "n = sys_ioctl_len(a1)"
def ioctl : Stmt :=
  .seq (.call ioctlLenCall (.choose "n" (.add scratchLen (.lit 1))))
  (.ite (.eq (.var "n") (.lit 0))
     (plain "ret = sys_ioctl(a0, a1, a2)")
     (.seq (.assign "p" (.var "a2"))
     (.ite (inUser "p" "n")
        (.seq (.call "left = copy_in_scratch(p, n)" (flag "left"))
        (.ite (.ne (.var "left") (.lit 0))
           (.assign "ret" efault)
           (.seq (.call "ret = sys_ioctl(a0, a1, a2)" (result "ret"))
              (.ite (.lt (.var "ret") errFirst)
                 (.seq (.call "left = copy_out_scratch(p, n)" (flag "left"))
                    (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
                 .skip))))
        (.assign "ret" efault))))

/-- `poll(fds, nfds, timeout)`: at most POLL_MAX_FDS pollfds of eight
bytes, which is FD_MAX and RLIMIT_NOFILE (1024), their range checked
and handed to the primitive, whose scans read them a pollfd at a time
and write each one's revents back (files/pollscan.lean: every copy
inside the range). -/
def pollMax : Expr := .sym "POLL_MAX_FDS" 1024
def pollCall : String := "ret = sys_poll(p, a1, a2)"
/-- What pollfds that fail their check return: EINVAL for a count
over the bound, EFAULT for a range outside the user half. -/
def pollErrCall : String := "ret = a1 > POLL_MAX_FDS ? ERR(EINVAL) : ERR(EFAULT)"
def poll : Stmt :=
  .seq (.assign "p" (.var "a0"))
  (.seq (.assign "n" (.mul (.var "a1") (.lit 8)))
  (.ite (.and (.lt (.var "a1") (.add pollMax (.lit 1))) (inUser "p" "n"))
     (.call pollCall (result "ret"))
     (.call pollErrCall (result "ret"))))

/-- `rt_sigsuspend(set, size)`: the set in, SIGSET_LEN bytes, then the
wait. -/
def rtSigsuspend : Stmt :=
  inOnly (.var "a0") sigsetLen "SIGSET_LEN" "ret = sys_rt_sigsuspend(a1)"

/-- `pipe(fds)` and `pipe2(fds, flags)`: the two descriptors out of the
scratch area, eight bytes, and then the call's second half: the two
are reserved, not installed, until the copy has moved every byte
(files/pipe2call.lean; a fault gives them back and answers EFAULT, as
Linux's do_pipe2). -/
def pipe2 : Stmt :=
  outThen (.var "a0") (.lit 8) "8" "ret = sys_pipe2(a1)" "ret = sys_pipe2_abort()" "sys_pipe2_commit()"
def pipe : Stmt :=
  outThen (.var "a0") (.lit 8) "8" "ret = sys_pipe2(0)" "ret = sys_pipe2_abort()" "sys_pipe2_commit()"
/-- `getcwd(buf, size)`: the size capped at the scratch area's, the
range checked, the path built in the scratch area with its length
`len` (at most `n`: the primitive's second result), then copied out
by its site; the result is the length with its NUL, as Linux's. -/
def getcwd : Stmt :=
  .seq (.assign "q" (.var "a0"))
  (.seq (.assign "n" (.var "a1"))
  (.seq (.ite (.lt scratchLen (.var "n")) (.assign "n" scratchLen) .skip)
  (.ite (inUser "q" "n")
     (.seq (.call getcwdCall (.seq (flag "left") (.choose "len" (.add (.var "n") (.lit 1)))))
        (.ite (.ne (.var "left") (.lit 0))
           (.assign "ret" (.var "left"))
           (.seq (.call "left = copy_out_scratch(q, len)" (flag "left"))
              (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) (.assign "ret" (.var "len"))))))
     (.assign "ret" efault))))

/-- The call's number is `nr`. -/
def on (nr : Expr) : Cond := .eq (.var "nr") nr

/-- getrandom with flags it takes: the flags are an `unsigned int`,
the register's low 32 bits (`GRND_FLAGS_WORD` is 2^32), and of
GRND_NONBLOCK (1), GRND_RANDOM (2) and GRND_INSECURE (4) every
combination is taken but RANDOM with INSECURE, so the flags taken
are those below `GRND_FLAGS_END` (6). Any other getrandom falls
through to the last case, EINVAL, before its range is looked at, as
the reference kernel checks its flags first. -/
def grndOk : Cond :=
  .and (on sysGetrandom)
    (.lt (.mod (.var "a2") (.sym "GRND_FLAGS_WORD" 4294967296)) (.sym "GRND_FLAGS_END" 6))

/-! ### select, pselect6 and ppoll

Their arguments beyond the descriptors are read a word at a time by
`copy_in_word` into locals and handed to the primitive as numbers:
a timeout's two words, pselect6's pair of a signal set's address and
size, and the set itself, eight bytes. pselect6's set is the pointer
read from user memory and then followed: the pair is read from `a5`,
its first word is the set's address, and that address is checked like
any other before the word at it is read. The descriptor sets and the
pollfds are handed to the primitive as poll's are. Each error is the
reference kernel's, in its order: the pair, the timeout, the set's
size (EINVAL) and the set, then the descriptors. -/

/-- `SEL_SET_BYTES`: the most bytes of one descriptor set, FD_MAX / 8
(files/calls.c asserts the value). -/
def selSetBytes : Expr := .sym "SEL_SET_BYTES" 128
def sysSelect : Expr := .sym "SYS_select" 23
def sysPselect6 : Expr := .sym "SYS_pselect6" 270
def sysPpoll : Expr := .sym "SYS_ppoll" 271

def wordCall : String := "left = copy_in_word(q, &w)"
def setInCall : String := "left = copy_in_scratch(p, n)"
def setOutCall : String := "left = copy_out_scratch(p, n)"
def selectLenCall : String := "n = sys_select_len(a0)"
def selectCall : String :=
  "ret = sys_select(a0, a1 != 0, a2 != 0, a3 != 0, a4 != 0, t0, t1, nr == SYS_pselect6, v != 0, m)"
def ppollCall : String := "ret = sys_ppoll(p, a1, a2 != 0, t0, t1, v != 0, m)"
def timeLeftCall : String := "sys_time_left()"

/-- Stop with an error: nothing further is read. -/
def stopWith (e : Expr) : Stmt := .seq (.assign "ok" (.lit 0)) (.assign "ret" e)
/-- Go on only while nothing has failed. -/
def whenOk (s : Stmt) : Stmt := .ite (.eq (.var "ok") (.lit 1)) s .skip

/-- The word at `p + off` into `dst` by its site, then `next`; a
fault stops with EFAULT. The caller has checked `p + off + 8`. -/
def wordAt (off : Nat) (dst : String) (next : Stmt) : Stmt :=
  .seq (.assign "q" (if off = 0 then .var "p" else .add (.var "p") (.lit off)))
  (.seq (.call wordCall (.seq (flag "left") (result "w")))
  (.ite (.ne (.var "left") (.lit 0)) (stopWith efault)
     (.seq (.assign dst (.var "w")) next)))

/-- Two words at `arg` into `x0` and `x1`; NULL reads nothing. -/
def pairIn (arg : Expr) (x0 x1 : String) : Stmt :=
  .seq (.assign "p" arg)
  (.ite (.ne (.var "p") (.lit 0))
     (.ite (below "p" (.lit 16))
        (wordAt 0 x0 (wordAt 8 x1 .skip))
        (stopWith efault))
     .skip)

/-- The signal set at the address in `v`, of `size` bytes, into `m`:
NULL is no set; a size that is not SIGSET_LEN is EINVAL; then the
address is checked and the word read. -/
def maskIn (size : Expr) : Stmt :=
  .ite (.ne (.var "v") (.lit 0))
    (.ite (.ne size sigsetLen) (stopWith einval)
       (.seq (.assign "p" (.var "v"))
       (.ite (below "p" sigsetLen) (wordAt 0 "m" .skip) (stopWith efault))))
    .skip

/-- The time left, written back where the timeout was read, as the
reference kernel does; a fault here is not an error. -/
def timeOut (arg : Expr) : Stmt :=
  .seq (.assign "q" arg)
  (.ite (.and (.ne (.var "q") (.lit 0)) (below "q" timespecLen))
     (.seq (.call timeLeftCall .skip) (.call (outCall "TIMESPEC_LEN") (flag "left")))
     .skip)

/-- One descriptor set in: `n` bytes at `arg` through the scratch
area to the primitive that keeps set `k`. NULL, or no bytes, reads
nothing. -/
def setIn (arg : Expr) (k : Nat) : Stmt :=
  whenOk
    (.seq (.assign "p" arg)
    (.ite (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0)))
       (.ite (inUser "p" "n")
          (.seq (.call setInCall (flag "left"))
          (.ite (.ne (.var "left") (.lit 0)) (stopWith efault) (.call s!"sys_select_set({k})" .skip)))
          (stopWith efault))
       .skip))

/-- One descriptor set out, the same way back. -/
def setOut (arg : Expr) (k : Nat) : Stmt :=
  .seq (.assign "p" arg)
  (.ite (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (inUser "p" "n"))
     (.seq (.call s!"sys_select_get({k})" .skip)
     (.seq (.call setOutCall (flag "left"))
           (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip)))
     .skip)

/-- The locals the three calls read their arguments into. -/
def argsClear (next : Stmt) : Stmt :=
  .seq (.assign "ok" (.lit 1)) (.seq (.assign "t0" (.lit 0)) (.seq (.assign "t1" (.lit 0))
  (.seq (.assign "m" (.lit 0)) (.seq (.assign "v" (.lit 0)) (.seq (.assign "c" (.lit 0)) next)))))

/-- `select(n, r, w, e, tv)` and `pselect6(n, r, w, e, ts, sig)`: the
sets are `n` bits each, `sys_select_len` giving their bytes (at most
SEL_SET_BYTES: the descriptor table's size, FD_MAX bits, bounds `n`,
and it is the reference kernel's FD_SETSIZE). -/
def select : Stmt :=
  argsClear
  (.seq (.ite (on sysPselect6) (pairIn (.var "a5") "v" "c") .skip)
  (.seq (whenOk (pairIn (.var "a4") "t0" "t1"))
  (.seq (whenOk (maskIn (.var "c")))
  (whenOk
    (.seq (.call selectLenCall (.choose "n" (.add selSetBytes (.lit 1))))
    (.seq (setIn (.var "a1") 0) (.seq (setIn (.var "a2") 1) (.seq (setIn (.var "a3") 2)
    (whenOk
      (.seq (.call selectCall (result "ret"))
      (.seq (.ite (.lt (.var "ret") errFirst)
               (.seq (setOut (.var "a1") 0) (.seq (setOut (.var "a2") 1) (setOut (.var "a3") 2)))
               .skip)
            (timeOut (.var "a4")))))))))))))

/-- `ppoll(fds, nfds, ts, sigmask, size)`: poll with a timespec and a
signal set. -/
def ppoll : Stmt :=
  argsClear
  (.seq (pairIn (.var "a2") "t0" "t1")
  (.seq (whenOk (.seq (.assign "v" (.var "a3")) (maskIn (.var "a4"))))
  (whenOk
    (.seq (.assign "p" (.var "a0"))
    (.seq (.assign "n" (.mul (.var "a1") (.lit 8)))
    (.ite (.and (.lt (.var "a1") (.add pollMax (.lit 1))) (inUser "p" "n"))
       (.seq (.call ppollCall (result "ret")) (timeOut (.var "a2")))
       (.call pollErrCall (result "ret"))))))))

/-- `sched_getaffinity(pid, len, mask)`: the primitive checks the
length and the pid as Linux does, writes the mask of online CPUs into
the scratch area and answers the bytes to copy out (at most
`CPUMASK_LEN`, the reference kernel's mask size, 32: its NR_CPUS of
256 bits); the count is cut to `CPUMASK_LEN` again here, which the
C never needs and the proof does, then the pointer is checked for
those bytes and they are copied out by the site. The pointer is
checked after the primitive so that the errors come in Linux's
order: EINVAL, ESRCH, then EFAULT. The answer is the count. -/
def cpumaskLen : Expr := .sym "CPUMASK_LEN" 32
def sysSchedGetaffinity : Expr := .sym "SYS_sched_getaffinity" 204
def affinityCall : String := "ret = sys_sched_getaffinity(a0, a1)"
def schedGetaffinity : Stmt :=
  .seq (.assign "q" (.var "a2"))
  (.seq (.call affinityCall (result "ret"))
  (.ite (.lt (.var "ret") errFirst)
     (.seq (.assign "n" (.var "ret"))
     (.seq (.ite (.lt cpumaskLen (.var "n")) (.assign "n" cpumaskLen) .skip)
     (.ite (inUser "q" "n")
        (.seq (.call "left = copy_out_scratch(q, n)" (flag "left"))
              (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
        (.assign "ret" efault))))
     .skip))

/-- The cases in the order the dispatcher tests them. New cases go
at the end, so the pcs the proof names do not move. -/
def cases : List (Cond × Stmt) :=
  [(on sysWrite, write),
   (on sysWritev, writev),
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
   (grndOk, getrandom),
   (on sysArchPrctl, archPrctl),
   (on sysSetTidAddress, setTidAddress),
   (on sysSetRobustList, plain "ret = sys_set_robust_list(a0, a1)"),
   (on sysBrk, plain "ret = sys_brk(a0)"),
   (on sysMmap, plain "ret = sys_mmap(a0, a1, a2, a3, a4, a5)"),
   (on sysMunmap, plain "ret = sys_munmap(a0, a1)"),
   (on sysMadvise, plain "ret = sys_madvise(a0, a1, a2)"),
   (on sysIoctl, ioctl),
   (on sysSchedYield, plain "ret = sys_sched_yield()"),
   (on sysGetuid, plain "ret = sys_getuid()"),
   (on sysGeteuid, plain "ret = sys_getuid()"),
   (on sysGetgid, plain "ret = sys_getgid()"),
   (on sysGetegid, plain "ret = sys_getgid()"),
   (on sysSigaltstack, sigaltstack),
   (on sysRtSigreturn, rtSigreturn),
   (on sysMprotect, plain "ret = sys_mprotect(a0, a1, a2)"),
   (on sysFutex, futex),
   (on sysTkill, plain "ret = sys_tkill(a0, a1)"),
   (on sysTgkill, plain "ret = sys_tgkill(a0, a1, a2)"),
   (on sysClockNanosleep, clockNanosleep),
   (on sysRead, read),
   (on sysReadv, readv),
   (on sysOpen, «open»),
   (on sysOpenat, openat),
   (on sysClose, plain "ret = sys_close(a0)"),
   (on sysLseek, plain "ret = sys_lseek(a0, a1, a2)"),
   (on sysFstat, fstat),
   (on sysStat, stat),
   (on sysLstat, lstat),
   (on sysNewfstatat, newfstatat),
   (on sysGetdents64, getdents64),
   (on sysDup, plain "ret = sys_dup(a0)"),
   (on sysDup2, plain "ret = sys_dup2(a0, a1)"),
   (on sysDup3, plain "ret = sys_dup3(a0, a1, a2)"),
   (on sysFcntl, plain "ret = sys_fcntl(a0, a1, a2)"),
   (on sysAccess, access),
   (on sysFaccessat, faccessat),
   (on sysGetcwd, getcwd),
   (on sysChdir, chdir),
   (on sysReadlinkat, readlinkat),
   (on sysReadlink, readlink),
   (on sysPipe2, pipe2),
   (on sysPipe, pipe),
   (on sysPoll, poll),
   (on sysSetpgid, plain "ret = sys_setpgid(a0, a1)"),
   (on sysGetpgid, plain "ret = sys_getpgid(a0)"),
   (on sysGetpgrp, plain "ret = sys_getpgid(0)"),
   (on sysSetsid, plain "ret = sys_setsid()"),
   (on sysGetsid, plain "ret = sys_getsid(a0)"),
   (on sysPause, plain "ret = sys_pause()"),
   (on sysRtSigsuspend, rtSigsuspend),
   (.or (on sysSelect) (on sysPselect6), select),
   (on sysPpoll, ppoll),
   (on sysSchedGetaffinity, schedGetaffinity),
   (on sysGetrandom, .assign "ret" einval)]

/-- `syscall_dispatch(nr, a0, ..., a5)`: the cases in turn, ENOSYS for
any other number. -/
def dispatch : Stmt :=
  cases.foldr (fun c acc => .ite c.1 c.2 acc) (.seq (.prim "sys_enosys") (.assign "ret" enosys))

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
      .br .tt 1023,   -- 0
      .choose "nr" (.lit 18446744073709551616),   -- 1
      .choose "a0" (.lit 18446744073709551616),   -- 2
      .choose "a1" (.lit 18446744073709551616),   -- 3
      .choose "a2" (.lit 18446744073709551616),   -- 4
      .choose "a3" (.lit 18446744073709551616),   -- 5
      .choose "a4" (.lit 18446744073709551616),   -- 6
      .choose "a5" (.lit 18446744073709551616),   -- 7
      .br (.eq (.var "nr") (.sym "SYS_write" 1)) 16,   -- 8
      .assign "p" (.var "a1"),   -- 9
      .assign "n" (.var "a2"),   -- 10
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 14,   -- 11
      .choose "ret" (.lit 18446744073709551616),   -- 12
      .jmp 15,   -- 13
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 14
      .jmp 1022,   -- 15
      .br (.eq (.var "nr") (.sym "SYS_writev" 20)) 62,   -- 16
      .assign "v" (.var "a1"),   -- 17
      .assign "c" (.var "a2"),   -- 18
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 60,   -- 19
      .assign "j" (.lit 0),   -- 20
      .assign "tot" (.lit 0),   -- 21
      .assign "ok" (.lit 1),   -- 22
      .assign "ret" (.lit 0),   -- 23
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 53,   -- 24
      .choose "left" (.lit 2),   -- 25
      .choose "w" (.lit 18446744073709551616),   -- 26
      .br (.ne (.var "left") (.lit 0)) 31,   -- 27
      .assign "ok" (.lit 0),   -- 28
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 29
      .jmp 52,   -- 30
      .assign "p" (.var "w"),   -- 31
      .choose "left" (.lit 2),   -- 32
      .choose "w" (.lit 18446744073709551616),   -- 33
      .br (.ne (.var "left") (.lit 0)) 38,   -- 34
      .assign "ok" (.lit 0),   -- 35
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 36
      .jmp 52,   -- 37
      .assign "n" (.var "w"),   -- 38
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 50,   -- 39
      .choose "ret" (.lit 18446744073709551616),   -- 40
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 48,   -- 41
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 42
      .br (.ne (.var "ret") (.var "n")) 46,   -- 43
      .assign "ok" (.lit 0),   -- 44
      .jmp 46,   -- 45
      .assign "j" (.add (.var "j") (.lit 1)),   -- 46
      .jmp 49,   -- 47
      .assign "ok" (.lit 0),   -- 48
      .jmp 52,   -- 49
      .assign "ok" (.lit 0),   -- 50
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 51
      .jmp 24,   -- 52
      .br (.ne (.var "tot") (.lit 0)) 56,   -- 53
      .assign "ret" (.var "tot"),   -- 54
      .jmp 59,   -- 55
      .br (.eq (.var "ok") (.lit 1)) 59,   -- 56
      .assign "ret" (.lit 0),   -- 57
      .jmp 59,   -- 58
      .jmp 61,   -- 59
      .choose "ret" (.lit 18446744073709551616),   -- 60
      .jmp 1022,   -- 61
      .br (.eq (.var "nr") (.sym "SYS_execve" 59)) 129,   -- 62
      .assign "p" (.var "a0"),   -- 63
      .assign "v" (.var "a1"),   -- 64
      .assign "e" (.var "a2"),   -- 65
      .br (.and (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) (.and (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))) (.lt (.var "e") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))))) 127,   -- 66
      .prim "exec_begin",   -- 67
      .choose "left" (.lit 2),   -- 68
      .br (.ne (.var "left") (.lit 0)) 72,   -- 69
      .assign "ret" (.var "left"),   -- 70
      .jmp 126,   -- 71
      .assign "ret" (.lit 0),   -- 72
      .assign "i" (.lit 0),   -- 73
      .assign "argc" (.sym "EXEC_ARGV_MAX" 32),   -- 74
      .br (.and (.lt (.var "i") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 94,   -- 75
      .choose "left" (.lit 2),   -- 76
      .choose "w" (.lit 18446744073709551616),   -- 77
      .br (.ne (.var "left") (.lit 0)) 81,   -- 78
      .assign "ret" (.var "left"),   -- 79
      .jmp 93,   -- 80
      .br (.eq (.var "w") (.lit 0)) 85,   -- 81
      .assign "argc" (.var "i"),   -- 82
      .assign "i" (.sym "EXEC_ARGV_MAX" 32),   -- 83
      .jmp 93,   -- 84
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 92,   -- 85
      .choose "left" (.lit 2),   -- 86
      .br (.ne (.var "left") (.lit 0)) 90,   -- 87
      .assign "ret" (.var "left"),   -- 88
      .jmp 90,   -- 89
      .assign "i" (.add (.var "i") (.lit 1)),   -- 90
      .jmp 93,   -- 91
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 92
      .jmp 75,   -- 93
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "argc") (.sym "EXEC_ARGV_MAX" 32))) 97,   -- 94
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 95
      .jmp 97,   -- 96
      .br (.eq (.var "ret") (.lit 0)) 123,   -- 97
      .assign "j" (.lit 0),   -- 98
      .assign "envc" (.sym "EXEC_ARGV_MAX" 32),   -- 99
      .br (.and (.lt (.var "j") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 119,   -- 100
      .choose "left" (.lit 2),   -- 101
      .choose "w" (.lit 18446744073709551616),   -- 102
      .br (.ne (.var "left") (.lit 0)) 106,   -- 103
      .assign "ret" (.var "left"),   -- 104
      .jmp 118,   -- 105
      .br (.eq (.var "w") (.lit 0)) 110,   -- 106
      .assign "envc" (.var "j"),   -- 107
      .assign "j" (.sym "EXEC_ARGV_MAX" 32),   -- 108
      .jmp 118,   -- 109
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 117,   -- 110
      .choose "left" (.lit 2),   -- 111
      .br (.ne (.var "left") (.lit 0)) 115,   -- 112
      .assign "ret" (.var "left"),   -- 113
      .jmp 115,   -- 114
      .assign "j" (.add (.var "j") (.lit 1)),   -- 115
      .jmp 118,   -- 116
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 117
      .jmp 100,   -- 118
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "envc") (.sym "EXEC_ARGV_MAX" 32))) 122,   -- 119
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 120
      .jmp 122,   -- 121
      .jmp 123,   -- 122
      .br (.eq (.var "ret") (.lit 0)) 126,   -- 123
      .choose "ret" (.lit 18446744073709551616),   -- 124
      .jmp 126,   -- 125
      .jmp 128,   -- 126
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 127
      .jmp 1022,   -- 128
      .br (.eq (.var "nr") (.sym "SYS_wait4" 61)) 142,   -- 129
      .assign "p" (.var "a1"),   -- 130
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 140,   -- 131
      .choose "ret" (.lit 18446744073709551616),   -- 132
      .br (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 139,   -- 133
      .choose "left" (.lit 2),   -- 134
      .br (.ne (.var "left") (.lit 0)) 138,   -- 135
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 136
      .jmp 138,   -- 137
      .jmp 139,   -- 138
      .jmp 141,   -- 139
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 140
      .jmp 1022,   -- 141
      .br (.eq (.var "nr") (.sym "SYS_exit" 60)) 146,   -- 142
      .prim "sys_exit",   -- 143
      .assign "ret" (.lit 0),   -- 144
      .jmp 1022,   -- 145
      .br (.eq (.var "nr") (.sym "SYS_exit_group" 231)) 150,   -- 146
      .prim "sys_exit_group",   -- 147
      .assign "ret" (.lit 0),   -- 148
      .jmp 1022,   -- 149
      .br (.eq (.var "nr") (.sym "SYS_getpid" 39)) 153,   -- 150
      .choose "ret" (.lit 18446744073709551616),   -- 151
      .jmp 1022,   -- 152
      .br (.eq (.var "nr") (.sym "SYS_gettid" 186)) 156,   -- 153
      .choose "ret" (.lit 18446744073709551616),   -- 154
      .jmp 1022,   -- 155
      .br (.eq (.var "nr") (.sym "SYS_getppid" 110)) 159,   -- 156
      .choose "ret" (.lit 18446744073709551616),   -- 157
      .jmp 1022,   -- 158
      .br (.eq (.var "nr") (.sym "SYS_clone" 56)) 173,   -- 159
      .assign "p" (.var "a2"),   -- 160
      .assign "q" (.var "a3"),   -- 161
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))))) 171,   -- 162
      .choose "ret" (.lit 18446744073709551616),   -- 163
      .br (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 170,   -- 164
      .choose "left" (.lit 2),   -- 165
      .br (.ne (.var "left") (.lit 0)) 169,   -- 166
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 167
      .jmp 169,   -- 168
      .jmp 170,   -- 169
      .jmp 172,   -- 170
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 171
      .jmp 1022,   -- 172
      .br (.eq (.var "nr") (.sym "SYS_fork" 57)) 176,   -- 173
      .choose "ret" (.lit 18446744073709551616),   -- 174
      .jmp 1022,   -- 175
      .br (.eq (.var "nr") (.sym "SYS_vfork" 58)) 179,   -- 176
      .choose "ret" (.lit 18446744073709551616),   -- 177
      .jmp 1022,   -- 178
      .br (.eq (.var "nr") (.sym "SYS_kill" 62)) 182,   -- 179
      .choose "ret" (.lit 18446744073709551616),   -- 180
      .jmp 1022,   -- 181
      .br (.eq (.var "nr") (.sym "SYS_rt_sigaction" 13)) 203,   -- 182
      .assign "p" (.var "a1"),   -- 183
      .assign "q" (.var "a2"),   -- 184
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGACTION_LEN" 32)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGACTION_LEN" 32)) (.lit 1))))) 201,   -- 185
      .assign "left" (.lit 0),   -- 186
      .br (.ne (.var "p") (.lit 0)) 190,   -- 187
      .choose "left" (.lit 2),   -- 188
      .jmp 190,   -- 189
      .br (.ne (.var "left") (.lit 0)) 193,   -- 190
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 191
      .jmp 200,   -- 192
      .choose "ret" (.lit 18446744073709551616),   -- 193
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 200,   -- 194
      .choose "left" (.lit 2),   -- 195
      .br (.ne (.var "left") (.lit 0)) 199,   -- 196
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 197
      .jmp 199,   -- 198
      .jmp 200,   -- 199
      .jmp 202,   -- 200
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 201
      .jmp 1022,   -- 202
      .br (.eq (.var "nr") (.sym "SYS_rt_sigprocmask" 14)) 224,   -- 203
      .assign "p" (.var "a1"),   -- 204
      .assign "q" (.var "a2"),   -- 205
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))))) 222,   -- 206
      .assign "left" (.lit 0),   -- 207
      .br (.ne (.var "p") (.lit 0)) 211,   -- 208
      .choose "left" (.lit 2),   -- 209
      .jmp 211,   -- 210
      .br (.ne (.var "left") (.lit 0)) 214,   -- 211
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 212
      .jmp 221,   -- 213
      .choose "ret" (.lit 18446744073709551616),   -- 214
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 221,   -- 215
      .choose "left" (.lit 2),   -- 216
      .br (.ne (.var "left") (.lit 0)) 220,   -- 217
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 218
      .jmp 220,   -- 219
      .jmp 221,   -- 220
      .jmp 223,   -- 221
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 222
      .jmp 1022,   -- 223
      .br (.eq (.var "nr") (.sym "SYS_prlimit64" 302)) 245,   -- 224
      .assign "p" (.var "a2"),   -- 225
      .assign "q" (.var "a3"),   -- 226
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RLIMIT_LEN" 16)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RLIMIT_LEN" 16)) (.lit 1))))) 243,   -- 227
      .assign "left" (.lit 0),   -- 228
      .br (.ne (.var "p") (.lit 0)) 232,   -- 229
      .choose "left" (.lit 2),   -- 230
      .jmp 232,   -- 231
      .br (.ne (.var "left") (.lit 0)) 235,   -- 232
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 233
      .jmp 242,   -- 234
      .choose "ret" (.lit 18446744073709551616),   -- 235
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 242,   -- 236
      .choose "left" (.lit 2),   -- 237
      .br (.ne (.var "left") (.lit 0)) 241,   -- 238
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 239
      .jmp 241,   -- 240
      .jmp 242,   -- 241
      .jmp 244,   -- 242
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 243
      .jmp 1022,   -- 244
      .br (.eq (.var "nr") (.sym "SYS_clock_gettime" 228)) 258,   -- 245
      .assign "q" (.var "a1"),   -- 246
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 256,   -- 247
      .choose "ret" (.lit 18446744073709551616),   -- 248
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 255,   -- 249
      .choose "left" (.lit 2),   -- 250
      .br (.ne (.var "left") (.lit 0)) 254,   -- 251
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 252
      .jmp 254,   -- 253
      .jmp 255,   -- 254
      .jmp 257,   -- 255
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 256
      .jmp 1022,   -- 257
      .br (.eq (.var "nr") (.sym "SYS_nanosleep" 35)) 269,   -- 258
      .assign "p" (.var "a0"),   -- 259
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 267,   -- 260
      .choose "left" (.lit 2),   -- 261
      .br (.ne (.var "left") (.lit 0)) 265,   -- 262
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 263
      .jmp 266,   -- 264
      .choose "ret" (.lit 18446744073709551616),   -- 265
      .jmp 268,   -- 266
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 267
      .jmp 1022,   -- 268
      .br (.eq (.var "nr") (.sym "SYS_uname" 63)) 282,   -- 269
      .assign "q" (.var "a0"),   -- 270
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "UTS_LEN" 390)) (.lit 1))) 280,   -- 271
      .choose "ret" (.lit 18446744073709551616),   -- 272
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 279,   -- 273
      .choose "left" (.lit 2),   -- 274
      .br (.ne (.var "left") (.lit 0)) 278,   -- 275
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 276
      .jmp 278,   -- 277
      .jmp 279,   -- 278
      .jmp 281,   -- 279
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 280
      .jmp 1022,   -- 281
      .br (.and (.eq (.var "nr") (.sym "SYS_getrandom" 318)) (.lt (.mod (.var "a2") (.sym "GRND_FLAGS_WORD" 4294967296)) (.sym "GRND_FLAGS_END" 6))) 308,   -- 282
      .assign "p" (.var "a0"),   -- 283
      .assign "n" (.var "a1"),   -- 284
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 306,   -- 285
      .assign "i" (.lit 0),   -- 286
      .assign "left" (.lit 0),   -- 287
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 298,   -- 288
      .assign "k" (.sub (.var "n") (.var "i")),   -- 289
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 293,   -- 290
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 291
      .jmp 293,   -- 292
      .choose "left" (.lit 2),   -- 293
      .br (.eq (.var "left") (.lit 0)) 297,   -- 294
      .assign "i" (.add (.var "i") (.var "k")),   -- 295
      .jmp 297,   -- 296
      .jmp 288,   -- 297
      .br (.eq (.var "left") (.lit 0)) 301,   -- 298
      .assign "ret" (.var "n"),   -- 299
      .jmp 305,   -- 300
      .br (.eq (.var "i") (.lit 0)) 304,   -- 301
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 302
      .jmp 305,   -- 303
      .assign "ret" (.var "i"),   -- 304
      .jmp 307,   -- 305
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 306
      .jmp 1022,   -- 307
      .br (.eq (.var "nr") (.sym "SYS_arch_prctl" 158)) 324,   -- 308
      .br (.eq (.var "a0") (.sym "ARCH_GET_FS" 4099)) 322,   -- 309
      .assign "q" (.var "a1"),   -- 310
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 320,   -- 311
      .choose "ret" (.lit 18446744073709551616),   -- 312
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 319,   -- 313
      .choose "left" (.lit 2),   -- 314
      .br (.ne (.var "left") (.lit 0)) 318,   -- 315
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 316
      .jmp 318,   -- 317
      .jmp 319,   -- 318
      .jmp 321,   -- 319
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 320
      .jmp 323,   -- 321
      .choose "ret" (.lit 18446744073709551616),   -- 322
      .jmp 1022,   -- 323
      .br (.eq (.var "nr") (.sym "SYS_set_tid_address" 218)) 331,   -- 324
      .assign "p" (.var "a0"),   -- 325
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 328,   -- 326
      .jmp 329,   -- 327
      .assign "p" (.lit 0),   -- 328
      .choose "ret" (.lit 18446744073709551616),   -- 329
      .jmp 1022,   -- 330
      .br (.eq (.var "nr") (.sym "SYS_set_robust_list" 273)) 334,   -- 331
      .choose "ret" (.lit 18446744073709551616),   -- 332
      .jmp 1022,   -- 333
      .br (.eq (.var "nr") (.sym "SYS_brk" 12)) 337,   -- 334
      .choose "ret" (.lit 18446744073709551616),   -- 335
      .jmp 1022,   -- 336
      .br (.eq (.var "nr") (.sym "SYS_mmap" 9)) 340,   -- 337
      .choose "ret" (.lit 18446744073709551616),   -- 338
      .jmp 1022,   -- 339
      .br (.eq (.var "nr") (.sym "SYS_munmap" 11)) 343,   -- 340
      .choose "ret" (.lit 18446744073709551616),   -- 341
      .jmp 1022,   -- 342
      .br (.eq (.var "nr") (.sym "SYS_madvise" 28)) 346,   -- 343
      .choose "ret" (.lit 18446744073709551616),   -- 344
      .jmp 1022,   -- 345
      .br (.eq (.var "nr") (.sym "SYS_ioctl" 16)) 367,   -- 346
      .choose "n" (.add (.sym "SCRATCH_LEN" 512) (.lit 1)),   -- 347
      .br (.eq (.var "n") (.lit 0)) 351,   -- 348
      .choose "ret" (.lit 18446744073709551616),   -- 349
      .jmp 366,   -- 350
      .assign "p" (.var "a2"),   -- 351
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 365,   -- 352
      .choose "left" (.lit 2),   -- 353
      .br (.ne (.var "left") (.lit 0)) 357,   -- 354
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 355
      .jmp 364,   -- 356
      .choose "ret" (.lit 18446744073709551616),   -- 357
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 364,   -- 358
      .choose "left" (.lit 2),   -- 359
      .br (.ne (.var "left") (.lit 0)) 363,   -- 360
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 361
      .jmp 363,   -- 362
      .jmp 364,   -- 363
      .jmp 366,   -- 364
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 365
      .jmp 1022,   -- 366
      .br (.eq (.var "nr") (.sym "SYS_sched_yield" 24)) 370,   -- 367
      .choose "ret" (.lit 18446744073709551616),   -- 368
      .jmp 1022,   -- 369
      .br (.eq (.var "nr") (.sym "SYS_getuid" 102)) 373,   -- 370
      .choose "ret" (.lit 18446744073709551616),   -- 371
      .jmp 1022,   -- 372
      .br (.eq (.var "nr") (.sym "SYS_geteuid" 107)) 376,   -- 373
      .choose "ret" (.lit 18446744073709551616),   -- 374
      .jmp 1022,   -- 375
      .br (.eq (.var "nr") (.sym "SYS_getgid" 104)) 379,   -- 376
      .choose "ret" (.lit 18446744073709551616),   -- 377
      .jmp 1022,   -- 378
      .br (.eq (.var "nr") (.sym "SYS_getegid" 108)) 382,   -- 379
      .choose "ret" (.lit 18446744073709551616),   -- 380
      .jmp 1022,   -- 381
      .br (.eq (.var "nr") (.sym "SYS_sigaltstack" 131)) 403,   -- 382
      .assign "p" (.var "a0"),   -- 383
      .assign "q" (.var "a1"),   -- 384
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STACK_T_LEN" 24)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STACK_T_LEN" 24)) (.lit 1))))) 401,   -- 385
      .assign "left" (.lit 0),   -- 386
      .br (.ne (.var "p") (.lit 0)) 390,   -- 387
      .choose "left" (.lit 2),   -- 388
      .jmp 390,   -- 389
      .br (.ne (.var "left") (.lit 0)) 393,   -- 390
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 391
      .jmp 400,   -- 392
      .choose "ret" (.lit 18446744073709551616),   -- 393
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 400,   -- 394
      .choose "left" (.lit 2),   -- 395
      .br (.ne (.var "left") (.lit 0)) 399,   -- 396
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 397
      .jmp 399,   -- 398
      .jmp 400,   -- 399
      .jmp 402,   -- 400
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 401
      .jmp 1022,   -- 402
      .br (.eq (.var "nr") (.sym "SYS_rt_sigreturn" 15)) 424,   -- 403
      .choose "p" (.lit 18446744073709551616),   -- 404
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGFRAME_UC_LEN" 304)) (.lit 1))) 422,   -- 405
      .choose "left" (.lit 2),   -- 406
      .br (.ne (.var "left") (.lit 0)) 410,   -- 407
      .choose "ret" (.lit 18446744073709551616),   -- 408
      .jmp 421,   -- 409
      .choose "w" (.lit 18446744073709551616),   -- 410
      .br (.eq (.var "w") (.lit 0)) 413,   -- 411
      .jmp 417,   -- 412
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "FPSTATE_LEN" 512)) (.lit 1))) 416,   -- 413
      .choose "left" (.lit 2),   -- 414
      .jmp 417,   -- 415
      .assign "left" (.lit 1),   -- 416
      .br (.ne (.var "left") (.lit 0)) 420,   -- 417
      .choose "ret" (.lit 18446744073709551616),   -- 418
      .jmp 421,   -- 419
      .choose "ret" (.lit 18446744073709551616),   -- 420
      .jmp 423,   -- 421
      .choose "ret" (.lit 18446744073709551616),   -- 422
      .jmp 1022,   -- 423
      .br (.eq (.var "nr") (.sym "SYS_mprotect" 10)) 427,   -- 424
      .choose "ret" (.lit 18446744073709551616),   -- 425
      .jmp 1022,   -- 426
      .br (.eq (.var "nr") (.sym "SYS_futex" 202)) 448,   -- 427
      .assign "w" (.var "a0"),   -- 428
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 446,   -- 429
      .br (.or (.eq (.var "a1") (.sym "FUTEX_WAIT" 0)) (.eq (.var "a1") (.sym "(FUTEX_WAIT | FUTEX_PRIVATE_FLAG)" 128))) 444,   -- 430
      .assign "p" (.var "a3"),   -- 431
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 442,   -- 432
      .assign "left" (.lit 0),   -- 433
      .br (.ne (.var "p") (.lit 0)) 437,   -- 434
      .choose "left" (.lit 2),   -- 435
      .jmp 437,   -- 436
      .br (.ne (.var "left") (.lit 0)) 440,   -- 437
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 438
      .jmp 441,   -- 439
      .choose "ret" (.lit 18446744073709551616),   -- 440
      .jmp 443,   -- 441
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 442
      .jmp 445,   -- 443
      .choose "ret" (.lit 18446744073709551616),   -- 444
      .jmp 447,   -- 445
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 446
      .jmp 1022,   -- 447
      .br (.eq (.var "nr") (.sym "SYS_tkill" 200)) 451,   -- 448
      .choose "ret" (.lit 18446744073709551616),   -- 449
      .jmp 1022,   -- 450
      .br (.eq (.var "nr") (.sym "SYS_tgkill" 234)) 454,   -- 451
      .choose "ret" (.lit 18446744073709551616),   -- 452
      .jmp 1022,   -- 453
      .br (.eq (.var "nr") (.sym "SYS_clock_nanosleep" 230)) 465,   -- 454
      .assign "p" (.var "a2"),   -- 455
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 463,   -- 456
      .choose "left" (.lit 2),   -- 457
      .br (.ne (.var "left") (.lit 0)) 461,   -- 458
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 459
      .jmp 462,   -- 460
      .choose "ret" (.lit 18446744073709551616),   -- 461
      .jmp 464,   -- 462
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 463
      .jmp 1022,   -- 464
      .br (.eq (.var "nr") (.sym "SYS_read" 0)) 473,   -- 465
      .assign "p" (.var "a1"),   -- 466
      .assign "n" (.var "a2"),   -- 467
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 471,   -- 468
      .choose "ret" (.lit 18446744073709551616),   -- 469
      .jmp 472,   -- 470
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 471
      .jmp 1022,   -- 472
      .br (.eq (.var "nr") (.sym "SYS_readv" 19)) 519,   -- 473
      .assign "v" (.var "a1"),   -- 474
      .assign "c" (.var "a2"),   -- 475
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 517,   -- 476
      .assign "j" (.lit 0),   -- 477
      .assign "tot" (.lit 0),   -- 478
      .assign "ok" (.lit 1),   -- 479
      .assign "ret" (.lit 0),   -- 480
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 510,   -- 481
      .choose "left" (.lit 2),   -- 482
      .choose "w" (.lit 18446744073709551616),   -- 483
      .br (.ne (.var "left") (.lit 0)) 488,   -- 484
      .assign "ok" (.lit 0),   -- 485
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 486
      .jmp 509,   -- 487
      .assign "p" (.var "w"),   -- 488
      .choose "left" (.lit 2),   -- 489
      .choose "w" (.lit 18446744073709551616),   -- 490
      .br (.ne (.var "left") (.lit 0)) 495,   -- 491
      .assign "ok" (.lit 0),   -- 492
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 493
      .jmp 509,   -- 494
      .assign "n" (.var "w"),   -- 495
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 507,   -- 496
      .choose "ret" (.lit 18446744073709551616),   -- 497
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 505,   -- 498
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 499
      .br (.ne (.var "ret") (.var "n")) 503,   -- 500
      .assign "ok" (.lit 0),   -- 501
      .jmp 503,   -- 502
      .assign "j" (.add (.var "j") (.lit 1)),   -- 503
      .jmp 506,   -- 504
      .assign "ok" (.lit 0),   -- 505
      .jmp 509,   -- 506
      .assign "ok" (.lit 0),   -- 507
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 508
      .jmp 481,   -- 509
      .br (.ne (.var "tot") (.lit 0)) 513,   -- 510
      .assign "ret" (.var "tot"),   -- 511
      .jmp 516,   -- 512
      .br (.eq (.var "ok") (.lit 1)) 516,   -- 513
      .assign "ret" (.lit 0),   -- 514
      .jmp 516,   -- 515
      .jmp 518,   -- 516
      .choose "ret" (.lit 18446744073709551616),   -- 517
      .jmp 1022,   -- 518
      .br (.eq (.var "nr") (.sym "SYS_open" 2)) 530,   -- 519
      .assign "p" (.var "a0"),   -- 520
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 528,   -- 521
      .choose "left" (.lit 2),   -- 522
      .br (.ne (.var "left") (.lit 0)) 526,   -- 523
      .assign "ret" (.var "left"),   -- 524
      .jmp 527,   -- 525
      .choose "ret" (.lit 18446744073709551616),   -- 526
      .jmp 529,   -- 527
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 528
      .jmp 1022,   -- 529
      .br (.eq (.var "nr") (.sym "SYS_openat" 257)) 541,   -- 530
      .assign "p" (.var "a1"),   -- 531
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 539,   -- 532
      .choose "left" (.lit 2),   -- 533
      .br (.ne (.var "left") (.lit 0)) 537,   -- 534
      .assign "ret" (.var "left"),   -- 535
      .jmp 538,   -- 536
      .choose "ret" (.lit 18446744073709551616),   -- 537
      .jmp 540,   -- 538
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 539
      .jmp 1022,   -- 540
      .br (.eq (.var "nr") (.sym "SYS_close" 3)) 544,   -- 541
      .choose "ret" (.lit 18446744073709551616),   -- 542
      .jmp 1022,   -- 543
      .br (.eq (.var "nr") (.sym "SYS_lseek" 8)) 547,   -- 544
      .choose "ret" (.lit 18446744073709551616),   -- 545
      .jmp 1022,   -- 546
      .br (.eq (.var "nr") (.sym "SYS_fstat" 5)) 560,   -- 547
      .assign "q" (.var "a1"),   -- 548
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 558,   -- 549
      .choose "ret" (.lit 18446744073709551616),   -- 550
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 557,   -- 551
      .choose "left" (.lit 2),   -- 552
      .br (.ne (.var "left") (.lit 0)) 556,   -- 553
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 554
      .jmp 556,   -- 555
      .jmp 557,   -- 556
      .jmp 559,   -- 557
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 558
      .jmp 1022,   -- 559
      .br (.eq (.var "nr") (.sym "SYS_stat" 4)) 581,   -- 560
      .assign "p" (.var "a0"),   -- 561
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 579,   -- 562
      .choose "left" (.lit 2),   -- 563
      .br (.ne (.var "left") (.lit 0)) 567,   -- 564
      .assign "ret" (.var "left"),   -- 565
      .jmp 578,   -- 566
      .assign "q" (.var "a1"),   -- 567
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 577,   -- 568
      .choose "ret" (.lit 18446744073709551616),   -- 569
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 576,   -- 570
      .choose "left" (.lit 2),   -- 571
      .br (.ne (.var "left") (.lit 0)) 575,   -- 572
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 573
      .jmp 575,   -- 574
      .jmp 576,   -- 575
      .jmp 578,   -- 576
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 577
      .jmp 580,   -- 578
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 579
      .jmp 1022,   -- 580
      .br (.eq (.var "nr") (.sym "SYS_lstat" 6)) 602,   -- 581
      .assign "p" (.var "a0"),   -- 582
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 600,   -- 583
      .choose "left" (.lit 2),   -- 584
      .br (.ne (.var "left") (.lit 0)) 588,   -- 585
      .assign "ret" (.var "left"),   -- 586
      .jmp 599,   -- 587
      .assign "q" (.var "a1"),   -- 588
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 598,   -- 589
      .choose "ret" (.lit 18446744073709551616),   -- 590
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 597,   -- 591
      .choose "left" (.lit 2),   -- 592
      .br (.ne (.var "left") (.lit 0)) 596,   -- 593
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 594
      .jmp 596,   -- 595
      .jmp 597,   -- 596
      .jmp 599,   -- 597
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 598
      .jmp 601,   -- 599
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 600
      .jmp 1022,   -- 601
      .br (.eq (.var "nr") (.sym "SYS_newfstatat" 262)) 623,   -- 602
      .assign "p" (.var "a1"),   -- 603
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 621,   -- 604
      .choose "left" (.lit 2),   -- 605
      .br (.ne (.var "left") (.lit 0)) 609,   -- 606
      .assign "ret" (.var "left"),   -- 607
      .jmp 620,   -- 608
      .assign "q" (.var "a2"),   -- 609
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 619,   -- 610
      .choose "ret" (.lit 18446744073709551616),   -- 611
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 618,   -- 612
      .choose "left" (.lit 2),   -- 613
      .br (.ne (.var "left") (.lit 0)) 617,   -- 614
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 615
      .jmp 617,   -- 616
      .jmp 618,   -- 617
      .jmp 620,   -- 618
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 619
      .jmp 622,   -- 620
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 621
      .jmp 1022,   -- 622
      .br (.eq (.var "nr") (.sym "SYS_getdents64" 217)) 631,   -- 623
      .assign "p" (.var "a1"),   -- 624
      .assign "n" (.var "a2"),   -- 625
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 629,   -- 626
      .choose "ret" (.lit 18446744073709551616),   -- 627
      .jmp 630,   -- 628
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 629
      .jmp 1022,   -- 630
      .br (.eq (.var "nr") (.sym "SYS_dup" 32)) 634,   -- 631
      .choose "ret" (.lit 18446744073709551616),   -- 632
      .jmp 1022,   -- 633
      .br (.eq (.var "nr") (.sym "SYS_dup2" 33)) 637,   -- 634
      .choose "ret" (.lit 18446744073709551616),   -- 635
      .jmp 1022,   -- 636
      .br (.eq (.var "nr") (.sym "SYS_dup3" 292)) 640,   -- 637
      .choose "ret" (.lit 18446744073709551616),   -- 638
      .jmp 1022,   -- 639
      .br (.eq (.var "nr") (.sym "SYS_fcntl" 72)) 643,   -- 640
      .choose "ret" (.lit 18446744073709551616),   -- 641
      .jmp 1022,   -- 642
      .br (.eq (.var "nr") (.sym "SYS_access" 21)) 654,   -- 643
      .assign "p" (.var "a0"),   -- 644
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 652,   -- 645
      .choose "left" (.lit 2),   -- 646
      .br (.ne (.var "left") (.lit 0)) 650,   -- 647
      .assign "ret" (.var "left"),   -- 648
      .jmp 651,   -- 649
      .choose "ret" (.lit 18446744073709551616),   -- 650
      .jmp 653,   -- 651
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 652
      .jmp 1022,   -- 653
      .br (.eq (.var "nr") (.sym "SYS_faccessat" 269)) 665,   -- 654
      .assign "p" (.var "a1"),   -- 655
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 663,   -- 656
      .choose "left" (.lit 2),   -- 657
      .br (.ne (.var "left") (.lit 0)) 661,   -- 658
      .assign "ret" (.var "left"),   -- 659
      .jmp 662,   -- 660
      .choose "ret" (.lit 18446744073709551616),   -- 661
      .jmp 664,   -- 662
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 663
      .jmp 1022,   -- 664
      .br (.eq (.var "nr") (.sym "SYS_getcwd" 79)) 685,   -- 665
      .assign "q" (.var "a0"),   -- 666
      .assign "n" (.var "a1"),   -- 667
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 671,   -- 668
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 669
      .jmp 671,   -- 670
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 683,   -- 671
      .choose "left" (.lit 2),   -- 672
      .choose "len" (.add (.var "n") (.lit 1)),   -- 673
      .br (.ne (.var "left") (.lit 0)) 677,   -- 674
      .assign "ret" (.var "left"),   -- 675
      .jmp 682,   -- 676
      .choose "left" (.lit 2),   -- 677
      .br (.ne (.var "left") (.lit 0)) 681,   -- 678
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 679
      .jmp 682,   -- 680
      .assign "ret" (.var "len"),   -- 681
      .jmp 684,   -- 682
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 683
      .jmp 1022,   -- 684
      .br (.eq (.var "nr") (.sym "SYS_chdir" 80)) 696,   -- 685
      .assign "p" (.var "a0"),   -- 686
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 694,   -- 687
      .choose "left" (.lit 2),   -- 688
      .br (.ne (.var "left") (.lit 0)) 692,   -- 689
      .assign "ret" (.var "left"),   -- 690
      .jmp 693,   -- 691
      .choose "ret" (.lit 18446744073709551616),   -- 692
      .jmp 695,   -- 693
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 694
      .jmp 1022,   -- 695
      .br (.eq (.var "nr") (.sym "SYS_readlinkat" 267)) 707,   -- 696
      .assign "p" (.var "a1"),   -- 697
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 705,   -- 698
      .choose "left" (.lit 2),   -- 699
      .br (.ne (.var "left") (.lit 0)) 703,   -- 700
      .assign "ret" (.var "left"),   -- 701
      .jmp 704,   -- 702
      .choose "ret" (.lit 18446744073709551616),   -- 703
      .jmp 706,   -- 704
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 705
      .jmp 1022,   -- 706
      .br (.eq (.var "nr") (.sym "SYS_readlink" 89)) 718,   -- 707
      .assign "p" (.var "a0"),   -- 708
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 716,   -- 709
      .choose "left" (.lit 2),   -- 710
      .br (.ne (.var "left") (.lit 0)) 714,   -- 711
      .assign "ret" (.var "left"),   -- 712
      .jmp 715,   -- 713
      .choose "ret" (.lit 18446744073709551616),   -- 714
      .jmp 717,   -- 715
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 716
      .jmp 1022,   -- 717
      .br (.eq (.var "nr") (.sym "SYS_pipe2" 293)) 731,   -- 718
      .assign "q" (.var "a0"),   -- 719
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 729,   -- 720
      .choose "ret" (.lit 18446744073709551616),   -- 721
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 728,   -- 722
      .choose "left" (.lit 2),   -- 723
      .br (.ne (.var "left") (.lit 0)) 727,   -- 724
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 725
      .jmp 727,   -- 726
      .jmp 728,   -- 727
      .jmp 730,   -- 728
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 729
      .jmp 1022,   -- 730
      .br (.eq (.var "nr") (.sym "SYS_pipe" 22)) 744,   -- 731
      .assign "q" (.var "a0"),   -- 732
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 742,   -- 733
      .choose "ret" (.lit 18446744073709551616),   -- 734
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 741,   -- 735
      .choose "left" (.lit 2),   -- 736
      .br (.ne (.var "left") (.lit 0)) 740,   -- 737
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 738
      .jmp 740,   -- 739
      .jmp 741,   -- 740
      .jmp 743,   -- 741
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 742
      .jmp 1022,   -- 743
      .br (.eq (.var "nr") (.sym "SYS_poll" 7)) 752,   -- 744
      .assign "p" (.var "a0"),   -- 745
      .assign "n" (.mul (.var "a1") (.lit 8)),   -- 746
      .br (.and (.lt (.var "a1") (.add (.sym "POLL_MAX_FDS" 1024) (.lit 1))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 750,   -- 747
      .choose "ret" (.lit 18446744073709551616),   -- 748
      .jmp 751,   -- 749
      .choose "ret" (.lit 18446744073709551616),   -- 750
      .jmp 1022,   -- 751
      .br (.eq (.var "nr") (.sym "SYS_setpgid" 109)) 755,   -- 752
      .choose "ret" (.lit 18446744073709551616),   -- 753
      .jmp 1022,   -- 754
      .br (.eq (.var "nr") (.sym "SYS_getpgid" 121)) 758,   -- 755
      .choose "ret" (.lit 18446744073709551616),   -- 756
      .jmp 1022,   -- 757
      .br (.eq (.var "nr") (.sym "SYS_getpgrp" 111)) 761,   -- 758
      .choose "ret" (.lit 18446744073709551616),   -- 759
      .jmp 1022,   -- 760
      .br (.eq (.var "nr") (.sym "SYS_setsid" 112)) 764,   -- 761
      .choose "ret" (.lit 18446744073709551616),   -- 762
      .jmp 1022,   -- 763
      .br (.eq (.var "nr") (.sym "SYS_getsid" 124)) 767,   -- 764
      .choose "ret" (.lit 18446744073709551616),   -- 765
      .jmp 1022,   -- 766
      .br (.eq (.var "nr") (.sym "SYS_pause" 34)) 770,   -- 767
      .choose "ret" (.lit 18446744073709551616),   -- 768
      .jmp 1022,   -- 769
      .br (.eq (.var "nr") (.sym "SYS_rt_sigsuspend" 130)) 781,   -- 770
      .assign "p" (.var "a0"),   -- 771
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 779,   -- 772
      .choose "left" (.lit 2),   -- 773
      .br (.ne (.var "left") (.lit 0)) 777,   -- 774
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 775
      .jmp 778,   -- 776
      .choose "ret" (.lit 18446744073709551616),   -- 777
      .jmp 780,   -- 778
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 779
      .jmp 1022,   -- 780
      .br (.or (.eq (.var "nr") (.sym "SYS_select" 23)) (.eq (.var "nr") (.sym "SYS_pselect6" 270))) 935,   -- 781
      .assign "ok" (.lit 1),   -- 782
      .assign "t0" (.lit 0),   -- 783
      .assign "t1" (.lit 0),   -- 784
      .assign "m" (.lit 0),   -- 785
      .assign "v" (.lit 0),   -- 786
      .assign "c" (.lit 0),   -- 787
      .br (.eq (.var "nr") (.sym "SYS_pselect6" 270)) 813,   -- 788
      .assign "p" (.var "a5"),   -- 789
      .br (.ne (.var "p") (.lit 0)) 812,   -- 790
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 809,   -- 791
      .assign "q" (.var "p"),   -- 792
      .choose "left" (.lit 2),   -- 793
      .choose "w" (.lit 18446744073709551616),   -- 794
      .br (.ne (.var "left") (.lit 0)) 799,   -- 795
      .assign "ok" (.lit 0),   -- 796
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 797
      .jmp 808,   -- 798
      .assign "v" (.var "w"),   -- 799
      .assign "q" (.add (.var "p") (.lit 8)),   -- 800
      .choose "left" (.lit 2),   -- 801
      .choose "w" (.lit 18446744073709551616),   -- 802
      .br (.ne (.var "left") (.lit 0)) 807,   -- 803
      .assign "ok" (.lit 0),   -- 804
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 805
      .jmp 808,   -- 806
      .assign "c" (.var "w"),   -- 807
      .jmp 811,   -- 808
      .assign "ok" (.lit 0),   -- 809
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 810
      .jmp 812,   -- 811
      .jmp 813,   -- 812
      .br (.eq (.var "ok") (.lit 1)) 838,   -- 813
      .assign "p" (.var "a4"),   -- 814
      .br (.ne (.var "p") (.lit 0)) 837,   -- 815
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 834,   -- 816
      .assign "q" (.var "p"),   -- 817
      .choose "left" (.lit 2),   -- 818
      .choose "w" (.lit 18446744073709551616),   -- 819
      .br (.ne (.var "left") (.lit 0)) 824,   -- 820
      .assign "ok" (.lit 0),   -- 821
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 822
      .jmp 833,   -- 823
      .assign "t0" (.var "w"),   -- 824
      .assign "q" (.add (.var "p") (.lit 8)),   -- 825
      .choose "left" (.lit 2),   -- 826
      .choose "w" (.lit 18446744073709551616),   -- 827
      .br (.ne (.var "left") (.lit 0)) 832,   -- 828
      .assign "ok" (.lit 0),   -- 829
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 830
      .jmp 833,   -- 831
      .assign "t1" (.var "w"),   -- 832
      .jmp 836,   -- 833
      .assign "ok" (.lit 0),   -- 834
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 835
      .jmp 837,   -- 836
      .jmp 838,   -- 837
      .br (.eq (.var "ok") (.lit 1)) 859,   -- 838
      .br (.ne (.var "v") (.lit 0)) 858,   -- 839
      .br (.ne (.var "c") (.sym "SIGSET_LEN" 8)) 844,   -- 840
      .assign "ok" (.lit 0),   -- 841
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 842
      .jmp 857,   -- 843
      .assign "p" (.var "v"),   -- 844
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 855,   -- 845
      .assign "q" (.var "p"),   -- 846
      .choose "left" (.lit 2),   -- 847
      .choose "w" (.lit 18446744073709551616),   -- 848
      .br (.ne (.var "left") (.lit 0)) 853,   -- 849
      .assign "ok" (.lit 0),   -- 850
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 851
      .jmp 854,   -- 852
      .assign "m" (.var "w"),   -- 853
      .jmp 857,   -- 854
      .assign "ok" (.lit 0),   -- 855
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 856
      .jmp 858,   -- 857
      .jmp 859,   -- 858
      .br (.eq (.var "ok") (.lit 1)) 934,   -- 859
      .choose "n" (.add (.sym "SEL_SET_BYTES" 128) (.lit 1)),   -- 860
      .br (.eq (.var "ok") (.lit 1)) 875,   -- 861
      .assign "p" (.var "a1"),   -- 862
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 874,   -- 863
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 871,   -- 864
      .choose "left" (.lit 2),   -- 865
      .br (.ne (.var "left") (.lit 0)) 870,   -- 866
      .assign "ok" (.lit 0),   -- 867
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 868
      .jmp 870,   -- 869
      .jmp 873,   -- 870
      .assign "ok" (.lit 0),   -- 871
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 872
      .jmp 874,   -- 873
      .jmp 875,   -- 874
      .br (.eq (.var "ok") (.lit 1)) 889,   -- 875
      .assign "p" (.var "a2"),   -- 876
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 888,   -- 877
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 885,   -- 878
      .choose "left" (.lit 2),   -- 879
      .br (.ne (.var "left") (.lit 0)) 884,   -- 880
      .assign "ok" (.lit 0),   -- 881
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 882
      .jmp 884,   -- 883
      .jmp 887,   -- 884
      .assign "ok" (.lit 0),   -- 885
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 886
      .jmp 888,   -- 887
      .jmp 889,   -- 888
      .br (.eq (.var "ok") (.lit 1)) 903,   -- 889
      .assign "p" (.var "a3"),   -- 890
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 902,   -- 891
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 899,   -- 892
      .choose "left" (.lit 2),   -- 893
      .br (.ne (.var "left") (.lit 0)) 898,   -- 894
      .assign "ok" (.lit 0),   -- 895
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 896
      .jmp 898,   -- 897
      .jmp 901,   -- 898
      .assign "ok" (.lit 0),   -- 899
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 900
      .jmp 902,   -- 901
      .jmp 903,   -- 902
      .br (.eq (.var "ok") (.lit 1)) 933,   -- 903
      .choose "ret" (.lit 18446744073709551616),   -- 904
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 928,   -- 905
      .assign "p" (.var "a1"),   -- 906
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 913,   -- 907
      .choose "left" (.lit 2),   -- 908
      .br (.ne (.var "left") (.lit 0)) 912,   -- 909
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 910
      .jmp 912,   -- 911
      .jmp 913,   -- 912
      .assign "p" (.var "a2"),   -- 913
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 920,   -- 914
      .choose "left" (.lit 2),   -- 915
      .br (.ne (.var "left") (.lit 0)) 919,   -- 916
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 917
      .jmp 919,   -- 918
      .jmp 920,   -- 919
      .assign "p" (.var "a3"),   -- 920
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 927,   -- 921
      .choose "left" (.lit 2),   -- 922
      .br (.ne (.var "left") (.lit 0)) 926,   -- 923
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 924
      .jmp 926,   -- 925
      .jmp 927,   -- 926
      .jmp 928,   -- 927
      .assign "q" (.var "a4"),   -- 928
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 932,   -- 929
      .choose "left" (.lit 2),   -- 930
      .jmp 932,   -- 931
      .jmp 933,   -- 932
      .jmp 934,   -- 933
      .jmp 1022,   -- 934
      .br (.eq (.var "nr") (.sym "SYS_ppoll" 271)) 1000,   -- 935
      .assign "ok" (.lit 1),   -- 936
      .assign "t0" (.lit 0),   -- 937
      .assign "t1" (.lit 0),   -- 938
      .assign "m" (.lit 0),   -- 939
      .assign "v" (.lit 0),   -- 940
      .assign "c" (.lit 0),   -- 941
      .assign "p" (.var "a2"),   -- 942
      .br (.ne (.var "p") (.lit 0)) 965,   -- 943
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 962,   -- 944
      .assign "q" (.var "p"),   -- 945
      .choose "left" (.lit 2),   -- 946
      .choose "w" (.lit 18446744073709551616),   -- 947
      .br (.ne (.var "left") (.lit 0)) 952,   -- 948
      .assign "ok" (.lit 0),   -- 949
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 950
      .jmp 961,   -- 951
      .assign "t0" (.var "w"),   -- 952
      .assign "q" (.add (.var "p") (.lit 8)),   -- 953
      .choose "left" (.lit 2),   -- 954
      .choose "w" (.lit 18446744073709551616),   -- 955
      .br (.ne (.var "left") (.lit 0)) 960,   -- 956
      .assign "ok" (.lit 0),   -- 957
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 958
      .jmp 961,   -- 959
      .assign "t1" (.var "w"),   -- 960
      .jmp 964,   -- 961
      .assign "ok" (.lit 0),   -- 962
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 963
      .jmp 965,   -- 964
      .br (.eq (.var "ok") (.lit 1)) 987,   -- 965
      .assign "v" (.var "a3"),   -- 966
      .br (.ne (.var "v") (.lit 0)) 986,   -- 967
      .br (.ne (.var "a4") (.sym "SIGSET_LEN" 8)) 972,   -- 968
      .assign "ok" (.lit 0),   -- 969
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 970
      .jmp 985,   -- 971
      .assign "p" (.var "v"),   -- 972
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 983,   -- 973
      .assign "q" (.var "p"),   -- 974
      .choose "left" (.lit 2),   -- 975
      .choose "w" (.lit 18446744073709551616),   -- 976
      .br (.ne (.var "left") (.lit 0)) 981,   -- 977
      .assign "ok" (.lit 0),   -- 978
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 979
      .jmp 982,   -- 980
      .assign "m" (.var "w"),   -- 981
      .jmp 985,   -- 982
      .assign "ok" (.lit 0),   -- 983
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 984
      .jmp 986,   -- 985
      .jmp 987,   -- 986
      .br (.eq (.var "ok") (.lit 1)) 999,   -- 987
      .assign "p" (.var "a0"),   -- 988
      .assign "n" (.mul (.var "a1") (.lit 8)),   -- 989
      .br (.and (.lt (.var "a1") (.add (.sym "POLL_MAX_FDS" 1024) (.lit 1))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 997,   -- 990
      .choose "ret" (.lit 18446744073709551616),   -- 991
      .assign "q" (.var "a2"),   -- 992
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 996,   -- 993
      .choose "left" (.lit 2),   -- 994
      .jmp 996,   -- 995
      .jmp 998,   -- 996
      .choose "ret" (.lit 18446744073709551616),   -- 997
      .jmp 999,   -- 998
      .jmp 1022,   -- 999
      .br (.eq (.var "nr") (.sym "SYS_sched_getaffinity" 204)) 1017,   -- 1000
      .assign "q" (.var "a2"),   -- 1001
      .choose "ret" (.lit 18446744073709551616),   -- 1002
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1016,   -- 1003
      .assign "n" (.var "ret"),   -- 1004
      .br (.lt (.sym "CPUMASK_LEN" 32) (.var "n")) 1008,   -- 1005
      .assign "n" (.sym "CPUMASK_LEN" 32),   -- 1006
      .jmp 1008,   -- 1007
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1014,   -- 1008
      .choose "left" (.lit 2),   -- 1009
      .br (.ne (.var "left") (.lit 0)) 1013,   -- 1010
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1011
      .jmp 1013,   -- 1012
      .jmp 1015,   -- 1013
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1014
      .jmp 1016,   -- 1015
      .jmp 1022,   -- 1016
      .br (.eq (.var "nr") (.sym "SYS_getrandom" 318)) 1020,   -- 1017
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1018
      .jmp 1022,   -- 1019
      .prim "sys_enosys",   -- 1020
      .assign "ret" (.sym "ERR(ENOSYS)" 18446744073709551578),   -- 1021
      .jmp 0   -- 1022
    ] := by
  decide

/-! ## The sites

The pcs of the calls that touch user memory, or hand a checked range
to the file layer: each the `choose` its call body compiles to, and
the calls that keep a pointer for a later use (set_tid_address,
clone's ctid, futex's word). -/

def sitePath : Nat := 68          -- left = exec_path(p)
def siteArgWord : Nat := 76       -- left = copy_in_word(v + 8 * i, &w); its word is 113
def siteArg : Nat := 86           -- left = exec_arg(i, w)
def siteEnvWord : Nat := 101      -- left = copy_in_word(e + 8 * j, &w); its word is 138
def siteEnv : Nat := 111          -- left = exec_env(j, w)
def siteWaitStatus : Nat := 134   -- left = copy_out_word(p, st)
def siteSigactionIn : Nat := 188  -- left = copy_in_scratch(p, SIGACTION_LEN)
def siteSigactionOut : Nat := 195 -- left = copy_out_scratch(q, SIGACTION_LEN)
def siteSigmaskIn : Nat := 209    -- left = copy_in_scratch(p, SIGSET_LEN)
def siteSigmaskOut : Nat := 216   -- left = copy_out_scratch(q, SIGSET_LEN)
def siteRlimitIn : Nat := 230     -- left = copy_in_scratch(p, RLIMIT_LEN)
def siteRlimitOut : Nat := 237    -- left = copy_out_scratch(q, RLIMIT_LEN)
def siteClock : Nat := 250        -- left = copy_out_scratch(q, TIMESPEC_LEN)
def siteSleep : Nat := 261        -- left = copy_in_scratch(p, TIMESPEC_LEN)
def siteUname : Nat := 274        -- left = copy_out_scratch(q, UTS_LEN)
def siteRandom : Nat := 293       -- left = copy_out_random(p + i, k)
def siteGetFs : Nat := 314        -- left = copy_out_scratch(q, 8)
def siteTidAddress : Nat := 329   -- ret = sys_set_tid_address(p): the pointer kept for exit's write
def siteAltstackIn : Nat := 388   -- left = copy_in_scratch(p, STACK_T_LEN)
def siteAltstackOut : Nat := 395  -- left = copy_out_scratch(q, STACK_T_LEN)
def siteSigreturnUc : Nat := 406  -- left = copy_in_scratch(p, SIGFRAME_UC_LEN)
def siteSigreturnFp : Nat := 414  -- left = copy_in_fpu(w)
def siteCloneCtid : Nat := 163    -- ret = sys_clone(a0, a1, a2, a3, a4): q kept by the child for its exit's clear
def siteCloneTid : Nat := 165     -- left = clone_settid(p, ret)
def siteClockSleep : Nat := 457   -- left = copy_in_scratch(p, TIMESPEC_LEN), clock_nanosleep's
def siteFutexIn : Nat := 435      -- left = copy_in_scratch(p, TIMESPEC_LEN), the timeout
def siteFutex : Nat := 440        -- ret = sys_futex(w, ...): the word read under the sleepq lock
def siteWrite : Nat := 12         -- ret = sys_write(a0, p, n): the range handed to the file layer
def siteIovBase : Nat := 25       -- left = copy_in_word(v + 16 * j, &w), writev's; its word is 26
def siteIovLen : Nat := 32        -- left = copy_in_word(v + 16 * j + 8, &w); its word is 33
def siteWritevBuf : Nat := 40     -- ret = sys_write(a0, p, n), one iovec's range
def siteRead : Nat := 469         -- ret = sys_read(a0, p, n)
def siteRIovBase : Nat := 482     -- left = copy_in_word(v + 16 * j, &w), readv's; its word is 465
def siteRIovLen : Nat := 489      -- left = copy_in_word(v + 16 * j + 8, &w); its word is 472
def siteReadvBuf : Nat := 497     -- ret = sys_read(a0, p, n), one iovec's range
def sitePathOpen : Nat := 522     -- left = vfs_path_in(p), open's
def sitePathOpenat : Nat := 533   -- left = vfs_path_in(p), openat's
def siteFstatOut : Nat := 552     -- left = copy_out_scratch(q, STAT_LEN), fstat's
def sitePathStat : Nat := 563     -- left = vfs_path_in(p), stat's
def siteStatOut : Nat := 571      -- left = copy_out_scratch(q, STAT_LEN), stat's
def sitePathLstat : Nat := 584    -- left = vfs_path_in(p), lstat's
def siteLstatOut : Nat := 592     -- left = copy_out_scratch(q, STAT_LEN), lstat's
def sitePathFstatat : Nat := 605  -- left = vfs_path_in(p), newfstatat's
def siteFstatatOut : Nat := 613   -- left = copy_out_scratch(q, STAT_LEN), newfstatat's
def siteGetdents : Nat := 627     -- ret = sys_getdents64(a0, p, n)
def sitePathAccess : Nat := 646   -- left = vfs_path_in(p), access's
def sitePathFaccessat : Nat := 657-- left = vfs_path_in(p), faccessat's
def siteGetcwdOut : Nat := 677    -- left = copy_out_scratch(q, len), getcwd's: len is at most n
def sitePathChdir : Nat := 688    -- left = vfs_path_in(p), chdir's
def sitePathReadlinkat : Nat := 699-- left = vfs_path_in(p), readlinkat's
def sitePathReadlink : Nat := 710 -- left = vfs_path_in(p), readlink's
def sitePipe2Out : Nat := 723     -- left = copy_out_scratch(q, 8), pipe2's
def sitePipeOut : Nat := 736      -- left = copy_out_scratch(q, 8), pipe's
def siteIoctlIn : Nat := 353      -- left = copy_in_scratch(p, n), ioctl's structure
def siteIoctlOut : Nat := 359     -- left = copy_out_scratch(p, n)
def sitePoll : Nat := 748         -- ret = sys_poll(p, a1, a2): the pollfds handed to the scan
def siteSigsuspendIn : Nat := 773 -- left = copy_in_scratch(p, SIGSET_LEN), rt_sigsuspend's set
def siteSelPairA : Nat := 793 -- left = copy_in_word(q, &w), pselect6's set address
def siteSelPairB : Nat := 801 -- left = copy_in_word(q, &w), pselect6's set size
def siteSelTimeA : Nat := 818 -- left = copy_in_word(q, &w), select's timeout, first word
def siteSelTimeB : Nat := 826 -- left = copy_in_word(q, &w), its second
def siteSelMask : Nat := 847 -- left = copy_in_word(q, &w), pselect6's set, at the address read
def siteSelIn0 : Nat := 865 -- left = copy_in_scratch(p, n), select's read set
def siteSelIn1 : Nat := 879 -- left = copy_in_scratch(p, n), its write set
def siteSelIn2 : Nat := 893 -- left = copy_in_scratch(p, n), its exception set
def siteSelOut0 : Nat := 908 -- left = copy_out_scratch(p, n), the read set back
def siteSelOut1 : Nat := 915 -- left = copy_out_scratch(p, n), the write set back
def siteSelOut2 : Nat := 922 -- left = copy_out_scratch(p, n), the exception set back
def siteSelTimeOut : Nat := 930 -- left = copy_out_scratch(q, TIMESPEC_LEN), the time left
def sitePpTimeA : Nat := 946 -- left = copy_in_word(q, &w), ppoll's timeout, first word
def sitePpTimeB : Nat := 954 -- left = copy_in_word(q, &w), its second
def sitePpMask : Nat := 975 -- left = copy_in_word(q, &w), ppoll's set
def sitePpoll : Nat := 991-- ret = sys_ppoll(p, a1, ...): ppoll's pollfds handed to the scan
def sitePpTimeOut : Nat := 994-- left = copy_out_scratch(q, TIMESPEC_LEN), the time left
def siteAffinity : Nat := 1009 -- left = copy_out_scratch(q, n), sched_getaffinity's mask

set_option maxRecDepth 100000 in
theorem sites_are_calls :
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
    prog[siteCloneTid]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

set_option maxRecDepth 100000 in
theorem sites_are_calls' :
    prog[siteClockSleep]? = some (.choose "left" (.lit 2)) ∧
    prog[siteFutexIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteFutex]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteWrite]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteIovBase]? = some (.choose "left" (.lit 2)) ∧
    prog[siteIovLen]? = some (.choose "left" (.lit 2)) ∧
    prog[siteWritevBuf]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteRead]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteRIovBase]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRIovLen]? = some (.choose "left" (.lit 2)) ∧
    prog[siteReadvBuf]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[sitePathOpen]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathOpenat]? = some (.choose "left" (.lit 2)) ∧
    prog[siteFstatOut]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathStat]? = some (.choose "left" (.lit 2)) ∧
    prog[siteStatOut]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathLstat]? = some (.choose "left" (.lit 2)) ∧
    prog[siteLstatOut]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathFstatat]? = some (.choose "left" (.lit 2)) ∧
    prog[siteFstatatOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteGetdents]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[sitePathAccess]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathFaccessat]? = some (.choose "left" (.lit 2)) ∧
    prog[siteGetcwdOut]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathChdir]? = some (.choose "left" (.lit 2))  ∧
    prog[sitePathReadlinkat]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathReadlink]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePipe2Out]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePipeOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteIoctlIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteIoctlOut]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePoll]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteSigsuspendIn]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

set_option maxRecDepth 100000 in
theorem sites_are_calls'' :
    prog[siteSelPairA]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelPairB]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelTimeA]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelTimeB]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelMask]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelIn0]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelIn1]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelIn2]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelOut0]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelOut1]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelOut2]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSelTimeOut]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePpTimeA]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePpTimeB]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePpMask]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePpoll]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[sitePpTimeOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteAffinity]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

local notation "T" => (140737488355328 : Nat)

/-- Inside execve after its three pointers passed the check (the
pointers are not written again there). -/
def execRange (pc : Nat) : Prop := 67 ≤ pc ∧ pc ≤ 126
/-- Inside wait4 after the status pointer passed the check. -/
def waitRange (pc : Nat) : Prop := 132 ≤ pc ∧ pc ≤ 133

/-- A CPU at a site holds that site's checked range; a CPU inside a
checked block still holds the block's pointers as checked, and inside
getrandom's chunk loop the loop's bookkeeping: `i ≤ n` throughout,
`i + k ≤ n` once the chunk is cut (and `SYS_WRITE_MAX < k` at the
instruction that caps it), `k ≤ SYS_WRITE_MAX` once it is capped. The
blocks are named by pc (prog_eq): write's, read's and getdents64's
range call straight after its check; writev's and readv's vectors
(20..52 and 459..491, with `j < c` from the loop's test to its
increment) and each iovec's range call after its check; getrandom's
chunk loop (286..297); execve's block; wait4's status; the in-and-out
blocks of rt_sigaction, rt_sigprocmask, prlimit64 and sigaltstack;
the out blocks of clock_gettime, uname, arch_prctl's ARCH_GET_FS,
fstat, stat, lstat, newfstatat, pipe2 and pipe; ioctl's structure,
both ways, `n ≤ SCRATCH_LEN` from the primitive's answer; poll's
pollfds, the range handed to the scan, `n = 8 * nfds` with
`nfds ≤ POLL_MAX_FDS`; rt_sigsuspend's set; set_tid_address's and clone's kept
pointers; rt_sigreturn's two copies, each straight after its check;
futex's word and timeout; nanosleep's and clock_nanosleep's timespecs,
each straight after its check; every path call's copy straight after
its check; getcwd's block, where `len ≤ n` holds from the
primitive's answer to the copy; and select's, pselect6's and ppoll's
(781..999): each pair of words inside its checked sixteen bytes
(792..801, 817..826, 945..954) with `q` the word's address at each
site, a signal set's word straight after its check (846, 974),
`n ≤ SEL_SET_BYTES` from select's length to its end (861..933) with
each set's range checked straight before its copy, ppoll's pollfds as
poll's (990..991), and the time left's address checked again
straight before its copy; and sched_getaffinity's count, `n ≤
CPUMASK_LEN` from its cap to the copy (1007..1009), its range checked
straight before the copy. -/
def InvCpu (c : Cpu) : Prop :=
  (c.pc = siteWrite → c.l "p" + c.l "n" ≤ T) ∧
  (20 ≤ c.pc ∧ c.pc ≤ 52 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (25 ≤ c.pc ∧ c.pc ≤ 46 → c.l "j" < c.l "c") ∧
  (c.pc = siteIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteWritevBuf → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteRead → c.l "p" + c.l "n" ≤ T) ∧
  (477 ≤ c.pc ∧ c.pc ≤ 509 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (482 ≤ c.pc ∧ c.pc ≤ 503 → c.l "j" < c.l "c") ∧
  (c.pc = siteRIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteRIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteReadvBuf → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteGetdents → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePathOpen → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathOpenat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathStat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathLstat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathFstatat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathAccess → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathFaccessat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathChdir → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathReadlinkat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathReadlink → c.l "p" + 256 ≤ T) ∧
  (721 ≤ c.pc ∧ c.pc ≤ 727 → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePipe2Out → c.l "q" + 8 ≤ T) ∧
  (734 ≤ c.pc ∧ c.pc ≤ 740 → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePipeOut → c.l "q" + 8 ≤ T) ∧
  (348 ≤ c.pc ∧ c.pc ≤ 363 → c.l "n" ≤ 512) ∧
  (353 ≤ c.pc ∧ c.pc ≤ 363 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteIoctlIn → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteIoctlOut → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = 747 → c.l "n" = c.l "a1" * 8) ∧
  (c.pc = sitePoll → c.l "a1" ≤ 1024 ∧ c.l "n" = c.l "a1" * 8 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (550 ≤ c.pc ∧ c.pc ≤ 556 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteFstatOut → c.l "q" + 144 ≤ T) ∧
  (569 ≤ c.pc ∧ c.pc ≤ 575 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteStatOut → c.l "q" + 144 ≤ T) ∧
  (590 ≤ c.pc ∧ c.pc ≤ 596 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteLstatOut → c.l "q" + 144 ≤ T) ∧
  (611 ≤ c.pc ∧ c.pc ≤ 617 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteFstatatOut → c.l "q" + 144 ≤ T) ∧
  (672 ≤ c.pc ∧ c.pc ≤ 677 → c.l "q" + c.l "n" ≤ T) ∧
  (674 ≤ c.pc ∧ c.pc ≤ 677 → c.l "len" ≤ c.l "n") ∧
  (c.pc = siteGetcwdOut → c.l "q" + c.l "len" ≤ T) ∧
  (286 ≤ c.pc ∧ c.pc ≤ 297 → c.l "p" + c.l "n" ≤ T) ∧
  (287 ≤ c.pc ∧ c.pc ≤ 297 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 289 → c.l "i" < c.l "n") ∧
  (c.pc = 290 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 291 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (292 ≤ c.pc ∧ c.pc ≤ 295 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteRandom → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (execRange c.pc → c.l "p" + 256 ≤ T ∧ c.l "v" + 256 ≤ T ∧ c.l "e" + 256 ≤ T) ∧
  (c.pc = sitePath → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteArgWord → c.l "v" + 8 * c.l "i" + 8 ≤ T) ∧
  (c.pc = siteArg → c.l "w" + 256 ≤ T) ∧
  (c.pc = siteEnvWord → c.l "e" + 8 * c.l "j" + 8 ≤ T) ∧
  (c.pc = siteEnv → c.l "w" + 256 ≤ T) ∧
  (waitRange c.pc → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteWaitStatus → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (186 ≤ c.pc ∧ c.pc ≤ 200 → (c.l "p" = 0 ∨ c.l "p" + 32 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 32 ≤ T)) ∧
  (c.pc = siteSigactionIn → c.l "p" ≠ 0 ∧ c.l "p" + 32 ≤ T) ∧
  (c.pc = siteSigactionOut → c.l "q" ≠ 0 ∧ c.l "q" + 32 ≤ T) ∧
  (207 ≤ c.pc ∧ c.pc ≤ 221 → (c.l "p" = 0 ∨ c.l "p" + 8 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 8 ≤ T)) ∧
  (c.pc = siteSigmaskIn → c.l "p" ≠ 0 ∧ c.l "p" + 8 ≤ T) ∧
  (c.pc = siteSigmaskOut → c.l "q" ≠ 0 ∧ c.l "q" + 8 ≤ T) ∧
  (228 ≤ c.pc ∧ c.pc ≤ 242 → (c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 16 ≤ T)) ∧
  (c.pc = siteRlimitIn → c.l "p" ≠ 0 ∧ c.l "p" + 16 ≤ T) ∧
  (c.pc = siteRlimitOut → c.l "q" ≠ 0 ∧ c.l "q" + 16 ≤ T) ∧
  (248 ≤ c.pc ∧ c.pc ≤ 255 → c.l "q" + 16 ≤ T) ∧
  (c.pc = siteClock → c.l "q" + 16 ≤ T) ∧
  (272 ≤ c.pc ∧ c.pc ≤ 279 → c.l "q" + 390 ≤ T) ∧
  (c.pc = siteUname → c.l "q" + 390 ≤ T) ∧
  (312 ≤ c.pc ∧ c.pc ≤ 319 → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteGetFs → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSleep → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteClockSleep → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSigsuspendIn → c.l "p" + 8 ≤ T) ∧
  (c.pc = 327 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteTidAddress → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (386 ≤ c.pc ∧ c.pc ≤ 400 → (c.l "p" = 0 ∨ c.l "p" + 24 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 24 ≤ T)) ∧
  (c.pc = siteAltstackIn → c.l "p" ≠ 0 ∧ c.l "p" + 24 ≤ T) ∧
  (c.pc = siteAltstackOut → c.l "q" ≠ 0 ∧ c.l "q" + 24 ≤ T) ∧
  (c.pc = siteSigreturnUc → c.l "p" + 304 ≤ T) ∧
  (c.pc = siteSigreturnFp → c.l "w" + 512 ≤ T) ∧
  (430 ≤ c.pc ∧ c.pc ≤ 444 → c.l "w" + 4 ≤ T) ∧
  (433 ≤ c.pc ∧ c.pc ≤ 437 → c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧
  (c.pc = siteFutexIn → c.l "p" ≠ 0 ∧ c.l "p" + 16 ≤ T) ∧
  (163 ≤ c.pc ∧ c.pc ≤ 166 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteCloneCtid → c.l "q" = 0 ∨ c.l "q" + 4 ≤ T) ∧
  (c.pc = siteCloneTid → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteFutex → c.l "w" + 4 ≤ T) ∧
  (792 ≤ c.pc ∧ c.pc ≤ 801 → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSelPairA → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSelPairB → c.l "q" + 8 ≤ T) ∧
  (817 ≤ c.pc ∧ c.pc ≤ 826 → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSelTimeA → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSelTimeB → c.l "q" + 8 ≤ T) ∧
  (c.pc = 846 → c.l "p" + 8 ≤ T) ∧
  (c.pc = siteSelMask → c.l "q" + 8 ≤ T) ∧
  (861 ≤ c.pc ∧ c.pc ≤ 933 → c.l "n" ≤ 128) ∧
  (c.pc = siteSelIn0 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelIn1 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelIn2 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut0 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut1 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut2 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelTimeOut → c.l "q" + 16 ≤ T) ∧
  (945 ≤ c.pc ∧ c.pc ≤ 954 → c.l "p" + 16 ≤ T) ∧
  (c.pc = sitePpTimeA → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePpTimeB → c.l "q" + 8 ≤ T) ∧
  (c.pc = 974 → c.l "p" + 8 ≤ T) ∧
  (c.pc = sitePpMask → c.l "q" + 8 ≤ T) ∧
  (c.pc = 990 → c.l "n" = c.l "a1" * 8) ∧
  (c.pc = sitePpoll → c.l "a1" ≤ 1024 ∧ c.l "n" = c.l "a1" * 8 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePpTimeOut → c.l "q" + 16 ≤ T) ∧
  (1007 ≤ c.pc ∧ c.pc ≤ 1008 → c.l "n" ≤ 32) ∧
  (c.pc = siteAffinity → c.l "n" ≤ 32 ∧ c.l "q" + c.l "n" ≤ T)

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity]

/-- A step of CPU `k` leaves every other CPU as it was. -/
theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

/-! ## Steps to a quiet pc

More than half of the instructions go only to pcs at which no clause
of the invariant is in force: the tests of the call's number, the
calls that take numbers, the jumps to the end. After such a step the
invariant holds whatever held before it, so the instruction is not
evaluated and the old invariant is not opened (HACKING.md, "A step
theorem by table"). `quiet` is the check of a pc: the clauses'
antecedents, each negated, as a Bool. syscall/regen_proof.py writes
it from `InvCpu`'s own text and `InvCpu_quiet` proves it is those
antecedents, clause by clause in order, so a clause added without the
script run again fails there. `qAt` is the check of an instruction
(plain, and every pc it can go to quiet), read from the window's own
text, and `step_quiet` is the step. -/

def quiet (p : Nat) : Bool :=
  !decide (p = siteWrite) && (
  !decide (20 ≤ p ∧ p ≤ 52) && (
  !decide (25 ≤ p ∧ p ≤ 46) && (
  !decide (p = siteIovBase) && (
  !decide (p = siteIovLen) && (
  !decide (p = siteWritevBuf) && (
  !decide (p = siteRead) && (
  !decide (477 ≤ p ∧ p ≤ 509) && (
  !decide (482 ≤ p ∧ p ≤ 503) && (
  !decide (p = siteRIovBase) && (
  !decide (p = siteRIovLen) && (
  !decide (p = siteReadvBuf) && (
  !decide (p = siteGetdents) && (
  !decide (p = sitePathOpen) && (
  !decide (p = sitePathOpenat) && (
  !decide (p = sitePathStat) && (
  !decide (p = sitePathLstat) && (
  !decide (p = sitePathFstatat) && (
  !decide (p = sitePathAccess) && (
  !decide (p = sitePathFaccessat) && (
  !decide (p = sitePathChdir) && (
  !decide (p = sitePathReadlinkat) && (
  !decide (p = sitePathReadlink) && (
  !decide (721 ≤ p ∧ p ≤ 727) && (
  !decide (p = sitePipe2Out) && (
  !decide (734 ≤ p ∧ p ≤ 740) && (
  !decide (p = sitePipeOut) && (
  !decide (348 ≤ p ∧ p ≤ 363) && (
  !decide (353 ≤ p ∧ p ≤ 363) && (
  !decide (p = siteIoctlIn) && (
  !decide (p = siteIoctlOut) && (
  !decide (p = 747) && (
  !decide (p = sitePoll) && (
  !decide (550 ≤ p ∧ p ≤ 556) && (
  !decide (p = siteFstatOut) && (
  !decide (569 ≤ p ∧ p ≤ 575) && (
  !decide (p = siteStatOut) && (
  !decide (590 ≤ p ∧ p ≤ 596) && (
  !decide (p = siteLstatOut) && (
  !decide (611 ≤ p ∧ p ≤ 617) && (
  !decide (p = siteFstatatOut) && (
  !decide (672 ≤ p ∧ p ≤ 677) && (
  !decide (674 ≤ p ∧ p ≤ 677) && (
  !decide (p = siteGetcwdOut) && (
  !decide (286 ≤ p ∧ p ≤ 297) && (
  !decide (287 ≤ p ∧ p ≤ 297) && (
  !decide (p = 289) && (
  !decide (p = 290) && (
  !decide (p = 291) && (
  !decide (292 ≤ p ∧ p ≤ 295) && (
  !decide (p = siteRandom) && (
  !decide (67 ≤ p ∧ p ≤ 126) && (
  !decide (p = sitePath) && (
  !decide (p = siteArgWord) && (
  !decide (p = siteArg) && (
  !decide (p = siteEnvWord) && (
  !decide (p = siteEnv) && (
  !decide (132 ≤ p ∧ p ≤ 133) && (
  !decide (p = siteWaitStatus) && (
  !decide (186 ≤ p ∧ p ≤ 200) && (
  !decide (p = siteSigactionIn) && (
  !decide (p = siteSigactionOut) && (
  !decide (207 ≤ p ∧ p ≤ 221) && (
  !decide (p = siteSigmaskIn) && (
  !decide (p = siteSigmaskOut) && (
  !decide (228 ≤ p ∧ p ≤ 242) && (
  !decide (p = siteRlimitIn) && (
  !decide (p = siteRlimitOut) && (
  !decide (248 ≤ p ∧ p ≤ 255) && (
  !decide (p = siteClock) && (
  !decide (272 ≤ p ∧ p ≤ 279) && (
  !decide (p = siteUname) && (
  !decide (312 ≤ p ∧ p ≤ 319) && (
  !decide (p = siteGetFs) && (
  !decide (p = siteSleep) && (
  !decide (p = siteClockSleep) && (
  !decide (p = siteSigsuspendIn) && (
  !decide (p = 327) && (
  !decide (p = siteTidAddress) && (
  !decide (386 ≤ p ∧ p ≤ 400) && (
  !decide (p = siteAltstackIn) && (
  !decide (p = siteAltstackOut) && (
  !decide (p = siteSigreturnUc) && (
  !decide (p = siteSigreturnFp) && (
  !decide (430 ≤ p ∧ p ≤ 444) && (
  !decide (433 ≤ p ∧ p ≤ 437) && (
  !decide (p = siteFutexIn) && (
  !decide (163 ≤ p ∧ p ≤ 166) && (
  !decide (p = siteCloneCtid) && (
  !decide (p = siteCloneTid) && (
  !decide (p = siteFutex) && (
  !decide (792 ≤ p ∧ p ≤ 801) && (
  !decide (p = siteSelPairA) && (
  !decide (p = siteSelPairB) && (
  !decide (817 ≤ p ∧ p ≤ 826) && (
  !decide (p = siteSelTimeA) && (
  !decide (p = siteSelTimeB) && (
  !decide (p = 846) && (
  !decide (p = siteSelMask) && (
  !decide (861 ≤ p ∧ p ≤ 933) && (
  !decide (p = siteSelIn0) && (
  !decide (p = siteSelIn1) && (
  !decide (p = siteSelIn2) && (
  !decide (p = siteSelOut0) && (
  !decide (p = siteSelOut1) && (
  !decide (p = siteSelOut2) && (
  !decide (p = siteSelTimeOut) && (
  !decide (945 ≤ p ∧ p ≤ 954) && (
  !decide (p = sitePpTimeA) && (
  !decide (p = sitePpTimeB) && (
  !decide (p = 974) && (
  !decide (p = sitePpMask) && (
  !decide (p = 990) && (
  !decide (p = sitePpoll) && (
  !decide (p = sitePpTimeOut) && (
  !decide (1007 ≤ p ∧ p ≤ 1008) && (
  !decide (p = siteAffinity)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- At a quiet pc the invariant holds: no clause is in force. -/
theorem InvCpu_quiet {c : Cpu} (h : quiet c.pc = true) : InvCpu c := by
  simp only [quiet, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  simp only [InvCpu, execRange, waitRange]
  repeat (refine ⟨fun hr => absurd hr h.1, ?_⟩; replace h := h.2)
  exact fun hr => absurd hr h

/-- An instruction of the program read from a window of its listing:
`C` is the `k` instructions from `lo`. A window's `simp` then walks
its own thirty-two instructions and not the listing to the pc. -/
theorem window_get {α : Type} {L C : List α} {lo k : Nat} (h : (L.drop lo).take k = C)
    (p : Nat) (h1 : lo ≤ p) (h2 : p < lo + k) : L[p]? = C[p - lo]? := by
  subst h
  rw [List.getElem?_take, List.getElem?_drop]
  split
  · congr 1; omega
  · omega

/-- The instruction at `p`, in the window `C` that starts at `lo`, is
plain and goes only to quiet pcs. -/
def qAt (C : List Instr) (lo p : Nat) : Bool :=
  decide (lo ≤ p) && match C[p - lo]? with
    | some ins => ins.plain && (ins.nextPcs p).all quiet
    | none => false

/-- A step that passes `qAt` ends at a quiet pc. -/
theorem step_quiet {C : List Instr} {lo k : Nat} (hC : (prog.drop lo).take k = C)
    {s : Sys n} {c : Fin n} (v : Nat) {p : Nat} (hp : (s.cpu c).pc = p)
    (hq : qAt C lo p = true) : InvCpu ((step prog s c v).cpu c) := by
  simp only [qAt, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨hlo, hq⟩ := hq
  cases hi : C[p - lo]? with
  | none => simp [hi] at hq
  | some ins =>
    simp only [hi, Bool.and_eq_true] at hq
    have hins : prog[(s.cpu c).pc]? = some ins := by
      subst hC
      rw [List.getElem?_take] at hi
      split at hi
      · rw [List.getElem?_drop] at hi
        rw [hp, ← hi]; congr 1; omega
      · exact absurd hi (by simp)
    rw [step_cpu hins hq.1]
    apply InvCpu_quiet
    have := Wait.exec_pc_mem s.g (s.cpu c) v ins
    rw [hp] at this
    exact List.all_eq_true.1 hq.2 _ this

/-- The closer for one pc that is not quiet. Read the instruction from
the window's text `ht` (`window_get`: the walk is the window's, not
the listing's); rewrite the step to the new CPU record; cut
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
macro "site_closer " hp:ident hi:ident ht:ident : tactic =>
  `(tactic| (
      simp only [step, $hp:ident]
      rw [window_get ($ht:ident).2 _ (by decide) (by decide)]
      simp only [$ht:ident, $hp:ident, Nat.reduceSub, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self] at $hi:ident
      (try split)
        <;> (try simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self])
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false] at *)
        <;> (try split)
        <;> omega))

/-! The step theorem in pc windows of 32 (HACKING.md, "pc windows"),
so one window is what Lean holds at a time. Each window has its text
first (`textN`: the thirty-two instructions from its first pc, the
listing cut by `simp` once a window, its value never written by
hand). A step to quiet pcs is `step_quiet`, a `decide` of `qAt` on
that text; of the rest, every instruction either
leaves the CPU outside every clause's range, or keeps the clause's
locals, or is the branch of a check whose condition is the clause, or
the assignment the clause's arithmetic follows. A window's edge cases
(a pc outside it) are closed first, before the invariant is in the
context; a pc the closer cannot prove is an error, not a skipped
goal. -/
set_option maxRecDepth 100000 in
def text0 : { C : List Instr // (prog.drop 0).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hw : (s.cpu c).pc < 32) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 32 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text0.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text0)

set_option maxRecDepth 100000 in
def text1 : { C : List Instr // (prog.drop 32).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 32 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 64) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 32 .. 64 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text1.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text1)

set_option maxRecDepth 100000 in
def text2 : { C : List Instr // (prog.drop 64).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 64 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 96) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 64 .. 96 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text2.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text2)

set_option maxRecDepth 100000 in
def text3 : { C : List Instr // (prog.drop 96).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w3 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 96 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 128) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 96 .. 128 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text3.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text3)

set_option maxRecDepth 100000 in
def text4 : { C : List Instr // (prog.drop 128).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w4 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 128 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 160) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 128 .. 160 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text4.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text4)

set_option maxRecDepth 100000 in
def text5 : { C : List Instr // (prog.drop 160).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w5 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 160 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 192) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 160 .. 192 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text5.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text5)

set_option maxRecDepth 100000 in
def text6 : { C : List Instr // (prog.drop 192).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w6 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 192 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 224) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 192 .. 224 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text6.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text6)

set_option maxRecDepth 100000 in
def text7 : { C : List Instr // (prog.drop 224).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w7 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 224 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 256) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 224 .. 256 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text7.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text7)

set_option maxRecDepth 100000 in
def text8 : { C : List Instr // (prog.drop 256).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w8 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 256 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 288) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 256 .. 288 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text8.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text8)

set_option maxRecDepth 100000 in
def text9 : { C : List Instr // (prog.drop 288).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w9 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 288 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 320) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 288 .. 320 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text9.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text9)

set_option maxRecDepth 100000 in
def text10 : { C : List Instr // (prog.drop 320).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w10 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 320 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 352) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 320 .. 352 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text10.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text10)

set_option maxRecDepth 100000 in
def text11 : { C : List Instr // (prog.drop 352).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w11 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 352 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 384) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 352 .. 384 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text11.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text11)

set_option maxRecDepth 100000 in
def text12 : { C : List Instr // (prog.drop 384).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w12 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 384 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 416) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 384 .. 416 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text12.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text12)

set_option maxRecDepth 100000 in
def text13 : { C : List Instr // (prog.drop 416).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w13 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 416 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 448) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 416 .. 448 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text13.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text13)

set_option maxRecDepth 100000 in
def text14 : { C : List Instr // (prog.drop 448).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w14 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 448 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 480) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 448 .. 480 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text14.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text14)

set_option maxRecDepth 100000 in
def text15 : { C : List Instr // (prog.drop 480).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w15 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 480 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 512) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 480 .. 512 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text15.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text15)

set_option maxRecDepth 100000 in
def text16 : { C : List Instr // (prog.drop 512).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w16 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 512 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 544) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 512 .. 544 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text16.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text16)

set_option maxRecDepth 100000 in
def text17 : { C : List Instr // (prog.drop 544).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w17 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 544 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 576) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 544 .. 576 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text17.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text17)

set_option maxRecDepth 100000 in
def text18 : { C : List Instr // (prog.drop 576).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w18 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 576 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 608) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 576 .. 608 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text18.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text18)

set_option maxRecDepth 100000 in
def text19 : { C : List Instr // (prog.drop 608).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w19 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 608 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 640) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 608 .. 640 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text19.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text19)

set_option maxRecDepth 100000 in
def text20 : { C : List Instr // (prog.drop 640).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w20 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 640 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 672) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 640 .. 672 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text20.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text20)

set_option maxRecDepth 100000 in
def text21 : { C : List Instr // (prog.drop 672).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w21 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 672 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 704) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 672 .. 704 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text21.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text21)

set_option maxRecDepth 100000 in
def text22 : { C : List Instr // (prog.drop 704).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w22 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 704 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 736) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 704 .. 736 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text22.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text22)

set_option maxRecDepth 100000 in
def text23 : { C : List Instr // (prog.drop 736).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w23 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 736 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 768) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 736 .. 768 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text23.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text23)

set_option maxRecDepth 100000 in
def text24 : { C : List Instr // (prog.drop 768).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w24 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 768 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 800) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 768 .. 800 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text24.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text24)

set_option maxRecDepth 100000 in
def text25 : { C : List Instr // (prog.drop 800).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w25 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 800 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 832) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 800 .. 832 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text25.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text25)

set_option maxRecDepth 100000 in
def text26 : { C : List Instr // (prog.drop 832).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w26 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 832 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 864) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 832 .. 864 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text26.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text26)

set_option maxRecDepth 100000 in
def text27 : { C : List Instr // (prog.drop 864).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w27 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 864 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 896) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 864 .. 896 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text27.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text27)

set_option maxRecDepth 100000 in
def text28 : { C : List Instr // (prog.drop 896).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w28 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 896 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 928) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 896 .. 928 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text28.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text28)

set_option maxRecDepth 100000 in
def text29 : { C : List Instr // (prog.drop 928).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w29 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 928 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 960) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 928 .. 960 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text29.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text29)

set_option maxRecDepth 100000 in
def text30 : { C : List Instr // (prog.drop 960).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w30 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 960 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 992) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 960 .. 992 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text30.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text30)

set_option maxRecDepth 100000 in
def text31 : { C : List Instr // (prog.drop 992).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w31 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 992 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 992 .. 1023 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text31.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at hi
       site_closer hp hi text31)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 32 ∨ (32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 64) ∨ (64 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 96) ∨ (96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 128) ∨ (128 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 160) ∨ (160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 192) ∨ (192 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 224) ∨ (224 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 256) ∨ (256 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 288) ∨ (288 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 320) ∨ (320 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 352) ∨ (352 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 384) ∨ (384 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 416) ∨ (416 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 448) ∨ (448 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 480) ∨ (480 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 512) ∨ (512 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 544) ∨ (544 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 576) ∨ (576 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 608) ∨ (608 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 640) ∨ (640 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 672) ∨ (672 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 704) ∨ (704 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 736) ∨ (736 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 768) ∨ (768 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 800) ∨ (800 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 832) ∨ (832 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 864) ∨ (864 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 896) ∨ (896 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 928) ∨ (928 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 960) ∨ (960 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 992) ∨ 992 ≤ (s.cpu c).pc) with hw | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw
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
    · exact inv_step_w15 s c v h h1 h2
    · exact inv_step_w16 s c v h h1 h2
    · exact inv_step_w17 s c v h h1 h2
    · exact inv_step_w18 s c v h h1 h2
    · exact inv_step_w19 s c v h h1 h2
    · exact inv_step_w20 s c v h h1 h2
    · exact inv_step_w21 s c v h h1 h2
    · exact inv_step_w22 s c v h h1 h2
    · exact inv_step_w23 s c v h h1 h2
    · exact inv_step_w24 s c v h h1 h2
    · exact inv_step_w25 s c v h h1 h2
    · exact inv_step_w26 s c v h h1 h2
    · exact inv_step_w27 s c v h h1 h2
    · exact inv_step_w28 s c v h h1 h2
    · exact inv_step_w29 s c v h h1 h2
    · exact inv_step_w30 s c v h h1 h2
    · exact inv_step_w31 s c v h hw
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU satisfies
the invariant: at each user-access site the range it is about to pass
to the primitive is bounded and inside the user half. -/
theorem sites_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide +kernel

/-- The invariant under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem sites_checked_tso (n : Nat) {S : SysT n} (h : ReachT prog (initT n) S) (c : Fin n) :
    InvCpu (S.cpu c) :=
  sites_checked n (ReachT_storeFree prog_storeFree h).1 c

/-- Read one pc's facts out of the invariant: the clauses whose range
holds the pc, the rest reduced away. -/
macro "at_site " hc:ident hs:ident : tactic =>
  `(tactic| (
      simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity] at $hc:ident $hs:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self] at $hc:ident
      omega))

/-- write's site: the range `[p, p + n)` handed to the file layer is
inside the user half; files/rw.lean's `copy_within` keeps every chunk
inside it. -/
theorem write_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteWrite) : (s.cpu c).l "p" + (s.cpu c).l "n" ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- read's site, likewise. -/
theorem read_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteRead) : (s.cpu c).l "p" + (s.cpu c).l "n" ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- getcwd's copy out: the length the primitive reported is inside the
checked range. -/
theorem getcwd_out_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteGetcwdOut) : (s.cpu c).l "q" + (s.cpu c).l "len" ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- execve's argv read: the word at `v + 8 * i` is inside the user
half. -/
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
/-- info: 'Syscall.Dispatch.sites_checked_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sites_checked_tso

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

set_option maxRecDepth 100000 in
theorem calls_eq : callTexts dispatch =
    ["ret = sys_write(a0, p, n)", "left = copy_in_word(v + 16 * j, &w)", "left = copy_in_word(v + 16 * j + 8, &w)",
    "ret = sys_write(a0, p, n)", "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)", "left = exec_path(p)",
    "left = copy_in_word(v + 8 * i, &w)", "left = exec_arg(i, w)", "left = copy_in_word(e + 8 * j, &w)",
    "left = exec_env(j, w)", "ret = sys_exec_image(argc, envc)", "ret = sys_wait4(a0, a2, a3, &st)",
    "left = copy_out_word(p, st)", "ret = sys_getpid()", "ret = sys_gettid()", "ret = sys_getppid()",
    "ret = sys_clone(a0, a1, a2, a3, a4)", "left = clone_settid(p, ret)", "ret = sys_fork()", "ret = sys_vfork()",
    "ret = sys_kill(a0, a1)", "left = copy_in_scratch(p, SIGACTION_LEN)", "ret = sys_rt_sigaction(a0, p != 0, q != 0, a3)",
    "left = copy_out_scratch(q, SIGACTION_LEN)", "left = copy_in_scratch(p, SIGSET_LEN)",
    "ret = sys_rt_sigprocmask(a0, p != 0, q != 0, a3)", "left = copy_out_scratch(q, SIGSET_LEN)",
    "left = copy_in_scratch(p, RLIMIT_LEN)", "ret = sys_prlimit64(a0, a1, p != 0, q != 0)",
    "left = copy_out_scratch(q, RLIMIT_LEN)", "ret = sys_clock_gettime(a0)", "left = copy_out_scratch(q, TIMESPEC_LEN)",
    "left = copy_in_scratch(p, TIMESPEC_LEN)", "ret = sys_nanosleep()", "ret = sys_uname()",
    "left = copy_out_scratch(q, UTS_LEN)", "left = copy_out_random(p + i, k)", "ret = sys_arch_prctl_get_fs()",
    "left = copy_out_scratch(q, 8)", "ret = sys_arch_prctl(a0, a1)", "ret = sys_set_tid_address(p)",
    "ret = sys_set_robust_list(a0, a1)", "ret = sys_brk(a0)", "ret = sys_mmap(a0, a1, a2, a3, a4, a5)",
    "ret = sys_munmap(a0, a1)", "ret = sys_madvise(a0, a1, a2)", "n = sys_ioctl_len(a1)", "ret = sys_ioctl(a0, a1, a2)",
    "left = copy_in_scratch(p, n)", "ret = sys_ioctl(a0, a1, a2)", "left = copy_out_scratch(p, n)",
    "ret = sys_sched_yield()", "ret = sys_getuid()", "ret = sys_getuid()", "ret = sys_getgid()", "ret = sys_getgid()",
    "left = copy_in_scratch(p, STACK_T_LEN)", "ret = sys_sigaltstack(p != 0, q != 0)",
    "left = copy_out_scratch(q, STACK_T_LEN)", "p = sys_sigreturn_sp()", "left = copy_in_scratch(p, SIGFRAME_UC_LEN)",
    "ret = sys_sigreturn_fail()", "w = sys_sigreturn_fpstate()", "left = copy_in_fpu(w)", "ret = sys_sigreturn_fail()",
    "ret = sys_rt_sigreturn()", "ret = sys_sigreturn_fail()", "ret = sys_mprotect(a0, a1, a2)",
    "left = copy_in_scratch(p, TIMESPEC_LEN)", "ret = sys_futex(w, a1, a2, p != 0, a3, a4, a5)",
    "ret = sys_futex(w, a1, a2, false, a3, a4, a5)", "ret = sys_tkill(a0, a1)", "ret = sys_tgkill(a0, a1, a2)",
    "left = copy_in_scratch(p, TIMESPEC_LEN)", "ret = sys_clock_nanosleep(a0, a1)", "ret = sys_read(a0, p, n)",
    "left = copy_in_word(v + 16 * j, &w)", "left = copy_in_word(v + 16 * j + 8, &w)", "ret = sys_read(a0, p, n)",
    "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)", "left = vfs_path_in(p)", "ret = sys_openat(AT_FDCWD, a1, a2)",
    "left = vfs_path_in(p)", "ret = sys_openat(a0, a2, a3)", "ret = sys_close(a0)", "ret = sys_lseek(a0, a1, a2)",
    "ret = sys_fstat(a0)", "left = copy_out_scratch(q, STAT_LEN)", "left = vfs_path_in(p)", "ret = sys_stat(AT_FDCWD, 0)",
    "left = copy_out_scratch(q, STAT_LEN)", "left = vfs_path_in(p)", "ret = sys_stat(AT_FDCWD, AT_SYMLINK_NOFOLLOW)",
    "left = copy_out_scratch(q, STAT_LEN)", "left = vfs_path_in(p)", "ret = sys_stat(a0, a3)",
    "left = copy_out_scratch(q, STAT_LEN)", "ret = sys_getdents64(a0, p, n)", "ret = sys_dup(a0)",
    "ret = sys_dup2(a0, a1)", "ret = sys_dup3(a0, a1, a2)", "ret = sys_fcntl(a0, a1, a2)", "left = vfs_path_in(p)",
    "ret = sys_faccessat(AT_FDCWD, a1, 0)", "left = vfs_path_in(p)", "ret = sys_faccessat(a0, a2, 0)",
    "left = sys_getcwd(n, &len)", "left = copy_out_scratch(q, len)", "left = vfs_path_in(p)", "ret = sys_chdir()",
    "left = vfs_path_in(p)", "ret = sys_readlinkat(a0)", "left = vfs_path_in(p)", "ret = sys_readlinkat(AT_FDCWD)",
    "ret = sys_pipe2(a1)", "left = copy_out_scratch(q, 8)", "ret = sys_pipe2_abort()", "sys_pipe2_commit()",
    "ret = sys_pipe2(0)", "left = copy_out_scratch(q, 8)", "ret = sys_pipe2_abort()", "sys_pipe2_commit()",
    "ret = sys_poll(p, a1, a2)",
    "ret = a1 > POLL_MAX_FDS ? ERR(EINVAL) : ERR(EFAULT)", "ret = sys_setpgid(a0, a1)", "ret = sys_getpgid(a0)",
    "ret = sys_getpgid(0)", "ret = sys_setsid()", "ret = sys_getsid(a0)", "ret = sys_pause()",
    "left = copy_in_scratch(p, SIGSET_LEN)", "ret = sys_rt_sigsuspend(a1)", "left = copy_in_word(q, &w)",
    "left = copy_in_word(q, &w)", "left = copy_in_word(q, &w)", "left = copy_in_word(q, &w)", "left = copy_in_word(q, &w)",
    "n = sys_select_len(a0)", "left = copy_in_scratch(p, n)", "sys_select_set(0)", "left = copy_in_scratch(p, n)",
    "sys_select_set(1)", "left = copy_in_scratch(p, n)", "sys_select_set(2)",
    "ret = sys_select(a0, a1 != 0, a2 != 0, a3 != 0, a4 != 0, t0, t1, nr == SYS_pselect6, v != 0, m)", "sys_select_get(0)",
    "left = copy_out_scratch(p, n)", "sys_select_get(1)", "left = copy_out_scratch(p, n)", "sys_select_get(2)",
    "left = copy_out_scratch(p, n)", "sys_time_left()", "left = copy_out_scratch(q, TIMESPEC_LEN)",
    "left = copy_in_word(q, &w)", "left = copy_in_word(q, &w)", "left = copy_in_word(q, &w)",
    "ret = sys_ppoll(p, a1, a2 != 0, t0, t1, v != 0, m)",
    "sys_time_left()", "left = copy_out_scratch(q, TIMESPEC_LEN)", "ret = a1 > POLL_MAX_FDS ? ERR(EINVAL) : ERR(EFAULT)",
    "ret = sys_sched_getaffinity(a0, a1)", "left = copy_out_scratch(q, n)"] := by
  decide
theorem prims_eq : primNames dispatch = ["exec_begin", "sys_exit", "sys_exit_group", "sys_enosys"] := by decide

end Syscall.Dispatch
