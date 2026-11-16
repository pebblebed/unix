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
poll, select, pselect6 and ppoll; sched_getaffinity; eventfd2
(files/eventfd_alloc.c: no user memory); and epoll_create1,
epoll_ctl, epoll_wait and epoll_pwait (files/epoll.lean). Any other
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
drawn at most the checked size; readlinkat's and readlink's has the
link's length cut to the size and to SCRATCH_LEN, its range checked
straight before it; sched_getaffinity's mask the count its
primitive answered, cut to CPUMASK_LEN; and an optional pointer is
NULL or checked. That is each primitive's precondition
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
/-- `access(path, mode)`, `faccessat(dirfd, path, mode)`, `chdir(path)`. -/
def access : Stmt := withPath (.var "a0") (plain "ret = sys_faccessat(AT_FDCWD, a1, 0)")
def faccessat : Stmt := withPath (.var "a1") (plain "ret = sys_faccessat(a0, a2, 0)")
def chdir : Stmt := withPath (.var "a0") (plain "ret = sys_chdir()")
/-- `INT_ARG_SPAN`, `INT_ARG_MAX`: an `int` argument is its register's
low 32 bits, as Linux's SYSCALL_DEFINE casts it, and is 0 or less
when those bits are 0 or above INT_ARG_MAX (the sign bit set). -/
def intSpan : Expr := .sym "INT_ARG_SPAN" (2 ^ 32)
def intMax : Expr := .sym "INT_ARG_MAX" (2 ^ 31 - 1)
/-- `readlinkat(dirfd, path, buf, size)` and `readlink(path, buf,
size)`, as Linux's do_readlinkat: a size of 0 or less (an `int`) is
EINVAL before the path is looked at; then the path in, as every
path call's; the primitive puts the link's text in the scratch area
and answers its length or an error (files/vncall.lean,
`readlink_tr`); the length is cut to the size, itself cut to
SCRATCH_LEN, the range `[q, q + len)` checked and the bytes copied
out by their site with no NUL; the result is the length copied, as
Linux's. getcwd's shape, with the buffer checked after the call
rather than before, as Linux reaches it only at the copy (a missing
path with a bad buffer is ENOENT on both). -/
def readlinkBody (dirfd : String) (path buf size : Expr) : Stmt :=
  .seq (.assign "q" buf)
  (.seq (.assign "n" (.mod size intSpan))
  (.ite (.or (.eq (.var "n") (.lit 0)) (.lt intMax (.var "n")))
     (.assign "ret" einval)
     (.seq (.ite (.lt scratchLen (.var "n")) (.assign "n" scratchLen) .skip)
     (withPath path
        (.seq (.call s!"len = sys_readlinkat({dirfd})" (result "len"))
        (.ite (.lt (.var "len") errFirst)
           (.seq (.ite (.lt (.var "n") (.var "len")) (.assign "len" (.var "n")) .skip)
           (.ite (inUser "q" "len")
              (.seq (.call (outCall "len") (flag "left"))
                 (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) (.assign "ret" (.var "len"))))
              (.assign "ret" efault)))
           (.assign "ret" (.var "len"))))))))
def readlinkat : Stmt := readlinkBody "a0" (.var "a1") (.var "a2") (.var "a3")
def readlink : Stmt := readlinkBody "AT_FDCWD" (.var "a0") (.var "a1") (.var "a2")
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
def sysEventfd2 : Expr := .sym "SYS_eventfd2" 290
def sysEpollWait : Expr := .sym "SYS_epoll_wait" 232
def sysEpollCtl : Expr := .sym "SYS_epoll_ctl" 233
def sysEpollPwait : Expr := .sym "SYS_epoll_pwait" 281
def sysEpollCreate1 : Expr := .sym "SYS_epoll_create1" 291
def epollEventLen : Expr := .sym "EPOLL_EVENT_LEN" 12
def epollWatchMax : Expr := .sym "EPOLL_WATCH_MAX" 64

/-- `epoll_ctl(epfd, op, fd, event)`: the event, NULL or
EPOLL_EVENT_LEN bytes, into the scratch area; the primitive is told
whether it was given (files/calls.c: EFAULT for ADD and MOD with
none). -/
def epollCtl : Stmt :=
  inOpt (.var "a3") epollEventLen "EPOLL_EVENT_LEN" "ret = sys_epoll_ctl(a0, a1, a2, p != 0)"

/-- `epoll_wait(epfd, events, maxevents, timeout)` and
`epoll_pwait(.., sigmask, size)`: the signal set as ppoll's, for
epoll_pwait alone; then the array's range for `c` events, maxevents
cut to EPOLL_WATCH_MAX (an epoll has no more registrations, so no
wait returns more). The scan (files/epoll.lean, epoll_wait_user)
copies event `cnt < c` to `p + EPOLL_EVENT_LEN * cnt`
(files/epoll_inv.lean, `copy_in_range`): inside the range checked
here. A range that is not the caller's is not an error until there
is an event to deliver, as on Linux: the primitive is told, and
waits with no buffer. -/
def epollWaitCall : String := "ret = sys_epoll_pwait(a0, p, a2, c, a3, v != 0, m, true)"
def epollNoBufCall : String := "ret = sys_epoll_pwait(a0, 0, a2, c, a3, v != 0, m, false)"
def epollPwait : Stmt :=
  argsClear
  (.seq (.ite (on sysEpollPwait) (.seq (.assign "v" (.var "a4")) (maskIn (.var "a5"))) .skip)
  (whenOk
    (.seq (.assign "p" (.var "a1"))
    (.seq (.assign "c" (.var "a2"))
    (.seq (.ite (.lt epollWatchMax (.var "c")) (.assign "c" epollWatchMax) .skip)
    (.seq (.assign "n" (.mul (.var "c") epollEventLen))
    (.ite (inUser "p" "n")
       (.call epollWaitCall (result "ret"))
       (.call epollNoBufCall (result "ret")))))))))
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
   (on sysGetrandom, .assign "ret" einval),
   (on sysEventfd2, plain "ret = sys_eventfd2(a0, a1)"),
   (on sysEpollCreate1, plain "ret = sys_epoll_create1(a0)"),
   (on sysEpollCtl, epollCtl),
   (.or (on sysEpollWait) (on sysEpollPwait), epollPwait)]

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
      .br .tt 1129,   -- 0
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
      .jmp 1128,   -- 15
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
      .jmp 1128,   -- 61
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
      .jmp 1128,   -- 128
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
      .jmp 1128,   -- 141
      .br (.eq (.var "nr") (.sym "SYS_exit" 60)) 146,   -- 142
      .prim "sys_exit",   -- 143
      .assign "ret" (.lit 0),   -- 144
      .jmp 1128,   -- 145
      .br (.eq (.var "nr") (.sym "SYS_exit_group" 231)) 150,   -- 146
      .prim "sys_exit_group",   -- 147
      .assign "ret" (.lit 0),   -- 148
      .jmp 1128,   -- 149
      .br (.eq (.var "nr") (.sym "SYS_getpid" 39)) 153,   -- 150
      .choose "ret" (.lit 18446744073709551616),   -- 151
      .jmp 1128,   -- 152
      .br (.eq (.var "nr") (.sym "SYS_gettid" 186)) 156,   -- 153
      .choose "ret" (.lit 18446744073709551616),   -- 154
      .jmp 1128,   -- 155
      .br (.eq (.var "nr") (.sym "SYS_getppid" 110)) 159,   -- 156
      .choose "ret" (.lit 18446744073709551616),   -- 157
      .jmp 1128,   -- 158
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
      .jmp 1128,   -- 172
      .br (.eq (.var "nr") (.sym "SYS_fork" 57)) 176,   -- 173
      .choose "ret" (.lit 18446744073709551616),   -- 174
      .jmp 1128,   -- 175
      .br (.eq (.var "nr") (.sym "SYS_vfork" 58)) 179,   -- 176
      .choose "ret" (.lit 18446744073709551616),   -- 177
      .jmp 1128,   -- 178
      .br (.eq (.var "nr") (.sym "SYS_kill" 62)) 182,   -- 179
      .choose "ret" (.lit 18446744073709551616),   -- 180
      .jmp 1128,   -- 181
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
      .jmp 1128,   -- 202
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
      .jmp 1128,   -- 223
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
      .jmp 1128,   -- 244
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
      .jmp 1128,   -- 257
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
      .jmp 1128,   -- 268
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
      .jmp 1128,   -- 281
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
      .jmp 1128,   -- 307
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
      .jmp 1128,   -- 323
      .br (.eq (.var "nr") (.sym "SYS_set_tid_address" 218)) 331,   -- 324
      .assign "p" (.var "a0"),   -- 325
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 328,   -- 326
      .jmp 329,   -- 327
      .assign "p" (.lit 0),   -- 328
      .choose "ret" (.lit 18446744073709551616),   -- 329
      .jmp 1128,   -- 330
      .br (.eq (.var "nr") (.sym "SYS_set_robust_list" 273)) 334,   -- 331
      .choose "ret" (.lit 18446744073709551616),   -- 332
      .jmp 1128,   -- 333
      .br (.eq (.var "nr") (.sym "SYS_brk" 12)) 337,   -- 334
      .choose "ret" (.lit 18446744073709551616),   -- 335
      .jmp 1128,   -- 336
      .br (.eq (.var "nr") (.sym "SYS_mmap" 9)) 340,   -- 337
      .choose "ret" (.lit 18446744073709551616),   -- 338
      .jmp 1128,   -- 339
      .br (.eq (.var "nr") (.sym "SYS_munmap" 11)) 343,   -- 340
      .choose "ret" (.lit 18446744073709551616),   -- 341
      .jmp 1128,   -- 342
      .br (.eq (.var "nr") (.sym "SYS_madvise" 28)) 346,   -- 343
      .choose "ret" (.lit 18446744073709551616),   -- 344
      .jmp 1128,   -- 345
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
      .jmp 1128,   -- 366
      .br (.eq (.var "nr") (.sym "SYS_sched_yield" 24)) 370,   -- 367
      .choose "ret" (.lit 18446744073709551616),   -- 368
      .jmp 1128,   -- 369
      .br (.eq (.var "nr") (.sym "SYS_getuid" 102)) 373,   -- 370
      .choose "ret" (.lit 18446744073709551616),   -- 371
      .jmp 1128,   -- 372
      .br (.eq (.var "nr") (.sym "SYS_geteuid" 107)) 376,   -- 373
      .choose "ret" (.lit 18446744073709551616),   -- 374
      .jmp 1128,   -- 375
      .br (.eq (.var "nr") (.sym "SYS_getgid" 104)) 379,   -- 376
      .choose "ret" (.lit 18446744073709551616),   -- 377
      .jmp 1128,   -- 378
      .br (.eq (.var "nr") (.sym "SYS_getegid" 108)) 382,   -- 379
      .choose "ret" (.lit 18446744073709551616),   -- 380
      .jmp 1128,   -- 381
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
      .jmp 1128,   -- 402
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
      .jmp 1128,   -- 423
      .br (.eq (.var "nr") (.sym "SYS_mprotect" 10)) 427,   -- 424
      .choose "ret" (.lit 18446744073709551616),   -- 425
      .jmp 1128,   -- 426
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
      .jmp 1128,   -- 447
      .br (.eq (.var "nr") (.sym "SYS_tkill" 200)) 451,   -- 448
      .choose "ret" (.lit 18446744073709551616),   -- 449
      .jmp 1128,   -- 450
      .br (.eq (.var "nr") (.sym "SYS_tgkill" 234)) 454,   -- 451
      .choose "ret" (.lit 18446744073709551616),   -- 452
      .jmp 1128,   -- 453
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
      .jmp 1128,   -- 464
      .br (.eq (.var "nr") (.sym "SYS_read" 0)) 473,   -- 465
      .assign "p" (.var "a1"),   -- 466
      .assign "n" (.var "a2"),   -- 467
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 471,   -- 468
      .choose "ret" (.lit 18446744073709551616),   -- 469
      .jmp 472,   -- 470
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 471
      .jmp 1128,   -- 472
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
      .jmp 1128,   -- 518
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
      .jmp 1128,   -- 529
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
      .jmp 1128,   -- 540
      .br (.eq (.var "nr") (.sym "SYS_close" 3)) 544,   -- 541
      .choose "ret" (.lit 18446744073709551616),   -- 542
      .jmp 1128,   -- 543
      .br (.eq (.var "nr") (.sym "SYS_lseek" 8)) 547,   -- 544
      .choose "ret" (.lit 18446744073709551616),   -- 545
      .jmp 1128,   -- 546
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
      .jmp 1128,   -- 559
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
      .jmp 1128,   -- 580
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
      .jmp 1128,   -- 601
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
      .jmp 1128,   -- 622
      .br (.eq (.var "nr") (.sym "SYS_getdents64" 217)) 631,   -- 623
      .assign "p" (.var "a1"),   -- 624
      .assign "n" (.var "a2"),   -- 625
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 629,   -- 626
      .choose "ret" (.lit 18446744073709551616),   -- 627
      .jmp 630,   -- 628
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 629
      .jmp 1128,   -- 630
      .br (.eq (.var "nr") (.sym "SYS_dup" 32)) 634,   -- 631
      .choose "ret" (.lit 18446744073709551616),   -- 632
      .jmp 1128,   -- 633
      .br (.eq (.var "nr") (.sym "SYS_dup2" 33)) 637,   -- 634
      .choose "ret" (.lit 18446744073709551616),   -- 635
      .jmp 1128,   -- 636
      .br (.eq (.var "nr") (.sym "SYS_dup3" 292)) 640,   -- 637
      .choose "ret" (.lit 18446744073709551616),   -- 638
      .jmp 1128,   -- 639
      .br (.eq (.var "nr") (.sym "SYS_fcntl" 72)) 643,   -- 640
      .choose "ret" (.lit 18446744073709551616),   -- 641
      .jmp 1128,   -- 642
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
      .jmp 1128,   -- 653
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
      .jmp 1128,   -- 664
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
      .jmp 1128,   -- 684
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
      .jmp 1128,   -- 695
      .br (.eq (.var "nr") (.sym "SYS_readlinkat" 267)) 729,   -- 696
      .assign "q" (.var "a2"),   -- 697
      .assign "n" (.mod (.var "a3") (.sym "INT_ARG_SPAN" 4294967296)),   -- 698
      .br (.or (.eq (.var "n") (.lit 0)) (.lt (.sym "INT_ARG_MAX" 2147483647) (.var "n"))) 702,   -- 699
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 700
      .jmp 728,   -- 701
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 705,   -- 702
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 703
      .jmp 705,   -- 704
      .assign "p" (.var "a1"),   -- 705
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 727,   -- 706
      .choose "left" (.lit 2),   -- 707
      .br (.ne (.var "left") (.lit 0)) 711,   -- 708
      .assign "ret" (.var "left"),   -- 709
      .jmp 726,   -- 710
      .choose "len" (.lit 18446744073709551616),   -- 711
      .br (.lt (.var "len") (.sym "ERR_FIRST" 18446744073709547521)) 725,   -- 712
      .br (.lt (.var "n") (.var "len")) 716,   -- 713
      .assign "len" (.var "n"),   -- 714
      .jmp 716,   -- 715
      .br (.and (.lt (.var "len") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "len")) (.lit 1)))) 723,   -- 716
      .choose "left" (.lit 2),   -- 717
      .br (.ne (.var "left") (.lit 0)) 721,   -- 718
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 719
      .jmp 722,   -- 720
      .assign "ret" (.var "len"),   -- 721
      .jmp 724,   -- 722
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 723
      .jmp 726,   -- 724
      .assign "ret" (.var "len"),   -- 725
      .jmp 728,   -- 726
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 727
      .jmp 1128,   -- 728
      .br (.eq (.var "nr") (.sym "SYS_readlink" 89)) 762,   -- 729
      .assign "q" (.var "a1"),   -- 730
      .assign "n" (.mod (.var "a2") (.sym "INT_ARG_SPAN" 4294967296)),   -- 731
      .br (.or (.eq (.var "n") (.lit 0)) (.lt (.sym "INT_ARG_MAX" 2147483647) (.var "n"))) 735,   -- 732
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 733
      .jmp 761,   -- 734
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 738,   -- 735
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 736
      .jmp 738,   -- 737
      .assign "p" (.var "a0"),   -- 738
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 760,   -- 739
      .choose "left" (.lit 2),   -- 740
      .br (.ne (.var "left") (.lit 0)) 744,   -- 741
      .assign "ret" (.var "left"),   -- 742
      .jmp 759,   -- 743
      .choose "len" (.lit 18446744073709551616),   -- 744
      .br (.lt (.var "len") (.sym "ERR_FIRST" 18446744073709547521)) 758,   -- 745
      .br (.lt (.var "n") (.var "len")) 749,   -- 746
      .assign "len" (.var "n"),   -- 747
      .jmp 749,   -- 748
      .br (.and (.lt (.var "len") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "len")) (.lit 1)))) 756,   -- 749
      .choose "left" (.lit 2),   -- 750
      .br (.ne (.var "left") (.lit 0)) 754,   -- 751
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 752
      .jmp 755,   -- 753
      .assign "ret" (.var "len"),   -- 754
      .jmp 757,   -- 755
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 756
      .jmp 759,   -- 757
      .assign "ret" (.var "len"),   -- 758
      .jmp 761,   -- 759
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 760
      .jmp 1128,   -- 761
      .br (.eq (.var "nr") (.sym "SYS_pipe2" 293)) 775,   -- 762
      .assign "q" (.var "a0"),   -- 763
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 773,   -- 764
      .choose "ret" (.lit 18446744073709551616),   -- 765
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 772,   -- 766
      .choose "left" (.lit 2),   -- 767
      .br (.ne (.var "left") (.lit 0)) 771,   -- 768
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 769
      .jmp 771,   -- 770
      .jmp 772,   -- 771
      .jmp 774,   -- 772
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 773
      .jmp 1128,   -- 774
      .br (.eq (.var "nr") (.sym "SYS_pipe" 22)) 788,   -- 775
      .assign "q" (.var "a0"),   -- 776
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 786,   -- 777
      .choose "ret" (.lit 18446744073709551616),   -- 778
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 785,   -- 779
      .choose "left" (.lit 2),   -- 780
      .br (.ne (.var "left") (.lit 0)) 784,   -- 781
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 782
      .jmp 784,   -- 783
      .jmp 785,   -- 784
      .jmp 787,   -- 785
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 786
      .jmp 1128,   -- 787
      .br (.eq (.var "nr") (.sym "SYS_poll" 7)) 796,   -- 788
      .assign "p" (.var "a0"),   -- 789
      .assign "n" (.mul (.var "a1") (.lit 8)),   -- 790
      .br (.and (.lt (.var "a1") (.add (.sym "POLL_MAX_FDS" 1024) (.lit 1))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 794,   -- 791
      .choose "ret" (.lit 18446744073709551616),   -- 792
      .jmp 795,   -- 793
      .choose "ret" (.lit 18446744073709551616),   -- 794
      .jmp 1128,   -- 795
      .br (.eq (.var "nr") (.sym "SYS_setpgid" 109)) 799,   -- 796
      .choose "ret" (.lit 18446744073709551616),   -- 797
      .jmp 1128,   -- 798
      .br (.eq (.var "nr") (.sym "SYS_getpgid" 121)) 802,   -- 799
      .choose "ret" (.lit 18446744073709551616),   -- 800
      .jmp 1128,   -- 801
      .br (.eq (.var "nr") (.sym "SYS_getpgrp" 111)) 805,   -- 802
      .choose "ret" (.lit 18446744073709551616),   -- 803
      .jmp 1128,   -- 804
      .br (.eq (.var "nr") (.sym "SYS_setsid" 112)) 808,   -- 805
      .choose "ret" (.lit 18446744073709551616),   -- 806
      .jmp 1128,   -- 807
      .br (.eq (.var "nr") (.sym "SYS_getsid" 124)) 811,   -- 808
      .choose "ret" (.lit 18446744073709551616),   -- 809
      .jmp 1128,   -- 810
      .br (.eq (.var "nr") (.sym "SYS_pause" 34)) 814,   -- 811
      .choose "ret" (.lit 18446744073709551616),   -- 812
      .jmp 1128,   -- 813
      .br (.eq (.var "nr") (.sym "SYS_rt_sigsuspend" 130)) 825,   -- 814
      .assign "p" (.var "a0"),   -- 815
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 823,   -- 816
      .choose "left" (.lit 2),   -- 817
      .br (.ne (.var "left") (.lit 0)) 821,   -- 818
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 819
      .jmp 822,   -- 820
      .choose "ret" (.lit 18446744073709551616),   -- 821
      .jmp 824,   -- 822
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 823
      .jmp 1128,   -- 824
      .br (.or (.eq (.var "nr") (.sym "SYS_select" 23)) (.eq (.var "nr") (.sym "SYS_pselect6" 270))) 979,   -- 825
      .assign "ok" (.lit 1),   -- 826
      .assign "t0" (.lit 0),   -- 827
      .assign "t1" (.lit 0),   -- 828
      .assign "m" (.lit 0),   -- 829
      .assign "v" (.lit 0),   -- 830
      .assign "c" (.lit 0),   -- 831
      .br (.eq (.var "nr") (.sym "SYS_pselect6" 270)) 857,   -- 832
      .assign "p" (.var "a5"),   -- 833
      .br (.ne (.var "p") (.lit 0)) 856,   -- 834
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 853,   -- 835
      .assign "q" (.var "p"),   -- 836
      .choose "left" (.lit 2),   -- 837
      .choose "w" (.lit 18446744073709551616),   -- 838
      .br (.ne (.var "left") (.lit 0)) 843,   -- 839
      .assign "ok" (.lit 0),   -- 840
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 841
      .jmp 852,   -- 842
      .assign "v" (.var "w"),   -- 843
      .assign "q" (.add (.var "p") (.lit 8)),   -- 844
      .choose "left" (.lit 2),   -- 845
      .choose "w" (.lit 18446744073709551616),   -- 846
      .br (.ne (.var "left") (.lit 0)) 851,   -- 847
      .assign "ok" (.lit 0),   -- 848
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 849
      .jmp 852,   -- 850
      .assign "c" (.var "w"),   -- 851
      .jmp 855,   -- 852
      .assign "ok" (.lit 0),   -- 853
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 854
      .jmp 856,   -- 855
      .jmp 857,   -- 856
      .br (.eq (.var "ok") (.lit 1)) 882,   -- 857
      .assign "p" (.var "a4"),   -- 858
      .br (.ne (.var "p") (.lit 0)) 881,   -- 859
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 878,   -- 860
      .assign "q" (.var "p"),   -- 861
      .choose "left" (.lit 2),   -- 862
      .choose "w" (.lit 18446744073709551616),   -- 863
      .br (.ne (.var "left") (.lit 0)) 868,   -- 864
      .assign "ok" (.lit 0),   -- 865
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 866
      .jmp 877,   -- 867
      .assign "t0" (.var "w"),   -- 868
      .assign "q" (.add (.var "p") (.lit 8)),   -- 869
      .choose "left" (.lit 2),   -- 870
      .choose "w" (.lit 18446744073709551616),   -- 871
      .br (.ne (.var "left") (.lit 0)) 876,   -- 872
      .assign "ok" (.lit 0),   -- 873
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 874
      .jmp 877,   -- 875
      .assign "t1" (.var "w"),   -- 876
      .jmp 880,   -- 877
      .assign "ok" (.lit 0),   -- 878
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 879
      .jmp 881,   -- 880
      .jmp 882,   -- 881
      .br (.eq (.var "ok") (.lit 1)) 903,   -- 882
      .br (.ne (.var "v") (.lit 0)) 902,   -- 883
      .br (.ne (.var "c") (.sym "SIGSET_LEN" 8)) 888,   -- 884
      .assign "ok" (.lit 0),   -- 885
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 886
      .jmp 901,   -- 887
      .assign "p" (.var "v"),   -- 888
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 899,   -- 889
      .assign "q" (.var "p"),   -- 890
      .choose "left" (.lit 2),   -- 891
      .choose "w" (.lit 18446744073709551616),   -- 892
      .br (.ne (.var "left") (.lit 0)) 897,   -- 893
      .assign "ok" (.lit 0),   -- 894
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 895
      .jmp 898,   -- 896
      .assign "m" (.var "w"),   -- 897
      .jmp 901,   -- 898
      .assign "ok" (.lit 0),   -- 899
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 900
      .jmp 902,   -- 901
      .jmp 903,   -- 902
      .br (.eq (.var "ok") (.lit 1)) 978,   -- 903
      .choose "n" (.add (.sym "SEL_SET_BYTES" 128) (.lit 1)),   -- 904
      .br (.eq (.var "ok") (.lit 1)) 919,   -- 905
      .assign "p" (.var "a1"),   -- 906
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 918,   -- 907
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 915,   -- 908
      .choose "left" (.lit 2),   -- 909
      .br (.ne (.var "left") (.lit 0)) 914,   -- 910
      .assign "ok" (.lit 0),   -- 911
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 912
      .jmp 914,   -- 913
      .jmp 917,   -- 914
      .assign "ok" (.lit 0),   -- 915
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 916
      .jmp 918,   -- 917
      .jmp 919,   -- 918
      .br (.eq (.var "ok") (.lit 1)) 933,   -- 919
      .assign "p" (.var "a2"),   -- 920
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 932,   -- 921
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 929,   -- 922
      .choose "left" (.lit 2),   -- 923
      .br (.ne (.var "left") (.lit 0)) 928,   -- 924
      .assign "ok" (.lit 0),   -- 925
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 926
      .jmp 928,   -- 927
      .jmp 931,   -- 928
      .assign "ok" (.lit 0),   -- 929
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 930
      .jmp 932,   -- 931
      .jmp 933,   -- 932
      .br (.eq (.var "ok") (.lit 1)) 947,   -- 933
      .assign "p" (.var "a3"),   -- 934
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 946,   -- 935
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 943,   -- 936
      .choose "left" (.lit 2),   -- 937
      .br (.ne (.var "left") (.lit 0)) 942,   -- 938
      .assign "ok" (.lit 0),   -- 939
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 940
      .jmp 942,   -- 941
      .jmp 945,   -- 942
      .assign "ok" (.lit 0),   -- 943
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 944
      .jmp 946,   -- 945
      .jmp 947,   -- 946
      .br (.eq (.var "ok") (.lit 1)) 977,   -- 947
      .choose "ret" (.lit 18446744073709551616),   -- 948
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 972,   -- 949
      .assign "p" (.var "a1"),   -- 950
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 957,   -- 951
      .choose "left" (.lit 2),   -- 952
      .br (.ne (.var "left") (.lit 0)) 956,   -- 953
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 954
      .jmp 956,   -- 955
      .jmp 957,   -- 956
      .assign "p" (.var "a2"),   -- 957
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 964,   -- 958
      .choose "left" (.lit 2),   -- 959
      .br (.ne (.var "left") (.lit 0)) 963,   -- 960
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 961
      .jmp 963,   -- 962
      .jmp 964,   -- 963
      .assign "p" (.var "a3"),   -- 964
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 971,   -- 965
      .choose "left" (.lit 2),   -- 966
      .br (.ne (.var "left") (.lit 0)) 970,   -- 967
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 968
      .jmp 970,   -- 969
      .jmp 971,   -- 970
      .jmp 972,   -- 971
      .assign "q" (.var "a4"),   -- 972
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 976,   -- 973
      .choose "left" (.lit 2),   -- 974
      .jmp 976,   -- 975
      .jmp 977,   -- 976
      .jmp 978,   -- 977
      .jmp 1128,   -- 978
      .br (.eq (.var "nr") (.sym "SYS_ppoll" 271)) 1044,   -- 979
      .assign "ok" (.lit 1),   -- 980
      .assign "t0" (.lit 0),   -- 981
      .assign "t1" (.lit 0),   -- 982
      .assign "m" (.lit 0),   -- 983
      .assign "v" (.lit 0),   -- 984
      .assign "c" (.lit 0),   -- 985
      .assign "p" (.var "a2"),   -- 986
      .br (.ne (.var "p") (.lit 0)) 1009,   -- 987
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 1006,   -- 988
      .assign "q" (.var "p"),   -- 989
      .choose "left" (.lit 2),   -- 990
      .choose "w" (.lit 18446744073709551616),   -- 991
      .br (.ne (.var "left") (.lit 0)) 996,   -- 992
      .assign "ok" (.lit 0),   -- 993
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 994
      .jmp 1005,   -- 995
      .assign "t0" (.var "w"),   -- 996
      .assign "q" (.add (.var "p") (.lit 8)),   -- 997
      .choose "left" (.lit 2),   -- 998
      .choose "w" (.lit 18446744073709551616),   -- 999
      .br (.ne (.var "left") (.lit 0)) 1004,   -- 1000
      .assign "ok" (.lit 0),   -- 1001
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1002
      .jmp 1005,   -- 1003
      .assign "t1" (.var "w"),   -- 1004
      .jmp 1008,   -- 1005
      .assign "ok" (.lit 0),   -- 1006
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1007
      .jmp 1009,   -- 1008
      .br (.eq (.var "ok") (.lit 1)) 1031,   -- 1009
      .assign "v" (.var "a3"),   -- 1010
      .br (.ne (.var "v") (.lit 0)) 1030,   -- 1011
      .br (.ne (.var "a4") (.sym "SIGSET_LEN" 8)) 1016,   -- 1012
      .assign "ok" (.lit 0),   -- 1013
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1014
      .jmp 1029,   -- 1015
      .assign "p" (.var "v"),   -- 1016
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 1027,   -- 1017
      .assign "q" (.var "p"),   -- 1018
      .choose "left" (.lit 2),   -- 1019
      .choose "w" (.lit 18446744073709551616),   -- 1020
      .br (.ne (.var "left") (.lit 0)) 1025,   -- 1021
      .assign "ok" (.lit 0),   -- 1022
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1023
      .jmp 1026,   -- 1024
      .assign "m" (.var "w"),   -- 1025
      .jmp 1029,   -- 1026
      .assign "ok" (.lit 0),   -- 1027
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1028
      .jmp 1030,   -- 1029
      .jmp 1031,   -- 1030
      .br (.eq (.var "ok") (.lit 1)) 1043,   -- 1031
      .assign "p" (.var "a0"),   -- 1032
      .assign "n" (.mul (.var "a1") (.lit 8)),   -- 1033
      .br (.and (.lt (.var "a1") (.add (.sym "POLL_MAX_FDS" 1024) (.lit 1))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 1041,   -- 1034
      .choose "ret" (.lit 18446744073709551616),   -- 1035
      .assign "q" (.var "a2"),   -- 1036
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 1040,   -- 1037
      .choose "left" (.lit 2),   -- 1038
      .jmp 1040,   -- 1039
      .jmp 1042,   -- 1040
      .choose "ret" (.lit 18446744073709551616),   -- 1041
      .jmp 1043,   -- 1042
      .jmp 1128,   -- 1043
      .br (.eq (.var "nr") (.sym "SYS_sched_getaffinity" 204)) 1061,   -- 1044
      .assign "q" (.var "a2"),   -- 1045
      .choose "ret" (.lit 18446744073709551616),   -- 1046
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1060,   -- 1047
      .assign "n" (.var "ret"),   -- 1048
      .br (.lt (.sym "CPUMASK_LEN" 32) (.var "n")) 1052,   -- 1049
      .assign "n" (.sym "CPUMASK_LEN" 32),   -- 1050
      .jmp 1052,   -- 1051
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1058,   -- 1052
      .choose "left" (.lit 2),   -- 1053
      .br (.ne (.var "left") (.lit 0)) 1057,   -- 1054
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1055
      .jmp 1057,   -- 1056
      .jmp 1059,   -- 1057
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1058
      .jmp 1060,   -- 1059
      .jmp 1128,   -- 1060
      .br (.eq (.var "nr") (.sym "SYS_getrandom" 318)) 1064,   -- 1061
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1062
      .jmp 1128,   -- 1063
      .br (.eq (.var "nr") (.sym "SYS_eventfd2" 290)) 1067,   -- 1064
      .choose "ret" (.lit 18446744073709551616),   -- 1065
      .jmp 1128,   -- 1066
      .br (.eq (.var "nr") (.sym "SYS_epoll_create1" 291)) 1070,   -- 1067
      .choose "ret" (.lit 18446744073709551616),   -- 1068
      .jmp 1128,   -- 1069
      .br (.eq (.var "nr") (.sym "SYS_epoll_ctl" 233)) 1084,   -- 1070
      .assign "p" (.var "a3"),   -- 1071
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EPOLL_EVENT_LEN" 12)) (.lit 1)))) 1082,   -- 1072
      .assign "left" (.lit 0),   -- 1073
      .br (.ne (.var "p") (.lit 0)) 1077,   -- 1074
      .choose "left" (.lit 2),   -- 1075
      .jmp 1077,   -- 1076
      .br (.ne (.var "left") (.lit 0)) 1080,   -- 1077
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1078
      .jmp 1081,   -- 1079
      .choose "ret" (.lit 18446744073709551616),   -- 1080
      .jmp 1083,   -- 1081
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1082
      .jmp 1128,   -- 1083
      .br (.or (.eq (.var "nr") (.sym "SYS_epoll_wait" 232)) (.eq (.var "nr") (.sym "SYS_epoll_pwait" 281))) 1126,   -- 1084
      .assign "ok" (.lit 1),   -- 1085
      .assign "t0" (.lit 0),   -- 1086
      .assign "t1" (.lit 0),   -- 1087
      .assign "m" (.lit 0),   -- 1088
      .assign "v" (.lit 0),   -- 1089
      .assign "c" (.lit 0),   -- 1090
      .br (.eq (.var "nr") (.sym "SYS_epoll_pwait" 281)) 1113,   -- 1091
      .assign "v" (.var "a4"),   -- 1092
      .br (.ne (.var "v") (.lit 0)) 1112,   -- 1093
      .br (.ne (.var "a5") (.sym "SIGSET_LEN" 8)) 1098,   -- 1094
      .assign "ok" (.lit 0),   -- 1095
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1096
      .jmp 1111,   -- 1097
      .assign "p" (.var "v"),   -- 1098
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 1109,   -- 1099
      .assign "q" (.var "p"),   -- 1100
      .choose "left" (.lit 2),   -- 1101
      .choose "w" (.lit 18446744073709551616),   -- 1102
      .br (.ne (.var "left") (.lit 0)) 1107,   -- 1103
      .assign "ok" (.lit 0),   -- 1104
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1105
      .jmp 1108,   -- 1106
      .assign "m" (.var "w"),   -- 1107
      .jmp 1111,   -- 1108
      .assign "ok" (.lit 0),   -- 1109
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1110
      .jmp 1112,   -- 1111
      .jmp 1113,   -- 1112
      .br (.eq (.var "ok") (.lit 1)) 1125,   -- 1113
      .assign "p" (.var "a1"),   -- 1114
      .assign "c" (.var "a2"),   -- 1115
      .br (.lt (.sym "EPOLL_WATCH_MAX" 64) (.var "c")) 1119,   -- 1116
      .assign "c" (.sym "EPOLL_WATCH_MAX" 64),   -- 1117
      .jmp 1119,   -- 1118
      .assign "n" (.mul (.var "c") (.sym "EPOLL_EVENT_LEN" 12)),   -- 1119
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1123,   -- 1120
      .choose "ret" (.lit 18446744073709551616),   -- 1121
      .jmp 1124,   -- 1122
      .choose "ret" (.lit 18446744073709551616),   -- 1123
      .jmp 1125,   -- 1124
      .jmp 1128,   -- 1125
      .prim "sys_enosys",   -- 1126
      .assign "ret" (.sym "ERR(ENOSYS)" 18446744073709551578),   -- 1127
      .jmp 0   -- 1128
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
def sitePathReadlinkat : Nat := 707 -- left = vfs_path_in(p), readlinkat's
def sitePathReadlink : Nat := 740 -- left = vfs_path_in(p), readlink's
def siteReadlinkatOut : Nat := 717 -- left = copy_out_scratch(q, len), readlinkat's: len ≤ n ≤ SCRATCH_LEN
def siteReadlinkOut : Nat := 750  -- left = copy_out_scratch(q, len), readlink's
def sitePipe2Out : Nat := 767     -- left = copy_out_scratch(q, 8), pipe2's
def sitePipeOut : Nat := 780      -- left = copy_out_scratch(q, 8), pipe's
def siteIoctlIn : Nat := 353      -- left = copy_in_scratch(p, n), ioctl's structure
def siteIoctlOut : Nat := 359     -- left = copy_out_scratch(p, n)
def sitePoll : Nat := 792         -- ret = sys_poll(p, a1, a2): the pollfds handed to the scan
def siteSigsuspendIn : Nat := 817 -- left = copy_in_scratch(p, SIGSET_LEN), rt_sigsuspend's set
def siteSelPairA : Nat := 837 -- left = copy_in_word(q, &w), pselect6's set address
def siteSelPairB : Nat := 845 -- left = copy_in_word(q, &w), pselect6's set size
def siteSelTimeA : Nat := 862 -- left = copy_in_word(q, &w), select's timeout, first word
def siteSelTimeB : Nat := 870 -- left = copy_in_word(q, &w), its second
def siteSelMask : Nat := 891 -- left = copy_in_word(q, &w), pselect6's set, at the address read
def siteSelIn0 : Nat := 909 -- left = copy_in_scratch(p, n), select's read set
def siteSelIn1 : Nat := 923 -- left = copy_in_scratch(p, n), its write set
def siteSelIn2 : Nat := 937 -- left = copy_in_scratch(p, n), its exception set
def siteSelOut0 : Nat := 952 -- left = copy_out_scratch(p, n), the read set back
def siteSelOut1 : Nat := 959 -- left = copy_out_scratch(p, n), the write set back
def siteSelOut2 : Nat := 966 -- left = copy_out_scratch(p, n), the exception set back
def siteSelTimeOut : Nat := 974 -- left = copy_out_scratch(q, TIMESPEC_LEN), the time left
def sitePpTimeA : Nat := 990 -- left = copy_in_word(q, &w), ppoll's timeout, first word
def sitePpTimeB : Nat := 998 -- left = copy_in_word(q, &w), its second
def sitePpMask : Nat := 1019 -- left = copy_in_word(q, &w), ppoll's set
def sitePpoll : Nat := 1035-- ret = sys_ppoll(p, a1, ...): ppoll's pollfds handed to the scan
def sitePpTimeOut : Nat := 1038-- left = copy_out_scratch(q, TIMESPEC_LEN), the time left
def siteAffinity : Nat := 1053 -- left = copy_out_scratch(q, n), sched_getaffinity's mask
def siteEpCtlIn : Nat := 1075 -- left = copy_in_scratch(p, EPOLL_EVENT_LEN), epoll_ctl's event
def siteEpMask : Nat := 1101 -- left = copy_in_word(q, &w), epoll_pwait's set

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
    prog[siteReadlinkatOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteReadlinkOut]? = some (.choose "left" (.lit 2)) ∧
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
    prog[siteAffinity]? = some (.choose "left" (.lit 2)) ∧
    prog[siteEpCtlIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteEpMask]? = some (.choose "left" (.lit 2)) := by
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
primitive's answer to the copy; readlinkat's and readlink's, where
`n ≤ SCRATCH_LEN` holds from the size's cut to the copy, `len ≤ n`
from the length's cut to it, and the range is checked straight
before it; and select's, pselect6's and ppoll's
(825..1043): each pair of words inside its checked sixteen bytes
(836..845, 861..870, 989..998) with `q` the word's address at each
site, a signal set's word straight after its check (890, 1018),
`n ≤ SEL_SET_BYTES` from select's length to its end (905..977) with
each set's range checked straight before its copy, ppoll's pollfds as
poll's (1034..1035), and the time left's address checked again
straight before its copy; and sched_getaffinity's count, `n ≤
CPUMASK_LEN` from its cap to the copy (1051..1053), its range checked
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
  (704 ≤ c.pc ∧ c.pc ≤ 717 → c.l "n" ≤ 512) ∧
  (715 ≤ c.pc ∧ c.pc ≤ 717 → c.l "len" ≤ c.l "n") ∧
  (c.pc = siteReadlinkatOut → c.l "q" + c.l "len" ≤ T) ∧
  (737 ≤ c.pc ∧ c.pc ≤ 750 → c.l "n" ≤ 512) ∧
  (748 ≤ c.pc ∧ c.pc ≤ 750 → c.l "len" ≤ c.l "n") ∧
  (c.pc = siteReadlinkOut → c.l "q" + c.l "len" ≤ T) ∧
  (765 ≤ c.pc ∧ c.pc ≤ 771 → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePipe2Out → c.l "q" + 8 ≤ T) ∧
  (778 ≤ c.pc ∧ c.pc ≤ 784 → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePipeOut → c.l "q" + 8 ≤ T) ∧
  (348 ≤ c.pc ∧ c.pc ≤ 363 → c.l "n" ≤ 512) ∧
  (353 ≤ c.pc ∧ c.pc ≤ 363 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteIoctlIn → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteIoctlOut → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = 791 → c.l "n" = c.l "a1" * 8) ∧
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
  (836 ≤ c.pc ∧ c.pc ≤ 845 → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSelPairA → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSelPairB → c.l "q" + 8 ≤ T) ∧
  (861 ≤ c.pc ∧ c.pc ≤ 870 → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSelTimeA → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSelTimeB → c.l "q" + 8 ≤ T) ∧
  (c.pc = 890 → c.l "p" + 8 ≤ T) ∧
  (c.pc = siteSelMask → c.l "q" + 8 ≤ T) ∧
  (905 ≤ c.pc ∧ c.pc ≤ 977 → c.l "n" ≤ 128) ∧
  (c.pc = siteSelIn0 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelIn1 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelIn2 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut0 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut1 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut2 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelTimeOut → c.l "q" + 16 ≤ T) ∧
  (989 ≤ c.pc ∧ c.pc ≤ 998 → c.l "p" + 16 ≤ T) ∧
  (c.pc = sitePpTimeA → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePpTimeB → c.l "q" + 8 ≤ T) ∧
  (c.pc = 1018 → c.l "p" + 8 ≤ T) ∧
  (c.pc = sitePpMask → c.l "q" + 8 ≤ T) ∧
  (c.pc = 1034 → c.l "n" = c.l "a1" * 8) ∧
  (c.pc = sitePpoll → c.l "a1" ≤ 1024 ∧ c.l "n" = c.l "a1" * 8 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePpTimeOut → c.l "q" + 16 ≤ T) ∧
  (1051 ≤ c.pc ∧ c.pc ≤ 1052 → c.l "n" ≤ 32) ∧
  (c.pc = siteAffinity → c.l "n" ≤ 32 ∧ c.l "q" + c.l "n" ≤ T) ∧
  (1073 ≤ c.pc ∧ c.pc ≤ 1077 → c.l "p" = 0 ∨ c.l "p" + 12 ≤ T) ∧
  (c.pc = siteEpCtlIn → c.l "p" ≠ 0 ∧ c.l "p" + 12 ≤ T) ∧
  (c.pc = 1100 → c.l "p" + 8 ≤ T) ∧
  (c.pc = siteEpMask → c.l "q" + 8 ≤ T) ∧
  (1118 ≤ c.pc ∧ c.pc ≤ 1119 → c.l "c" ≤ 64) ∧
  (c.pc = 1120 → c.l "c" * 12 ≤ c.l "n" ∧ c.l "c" ≤ 64) ∧
  (c.pc = 1121 → c.l "c" ≤ 64 ∧ c.l "c" * 12 ≤ c.l "n" ∧ c.l "p" + c.l "n" ≤ T)

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask]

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
  !decide (704 ≤ p ∧ p ≤ 717) && (
  !decide (715 ≤ p ∧ p ≤ 717) && (
  !decide (p = siteReadlinkatOut) && (
  !decide (737 ≤ p ∧ p ≤ 750) && (
  !decide (748 ≤ p ∧ p ≤ 750) && (
  !decide (p = siteReadlinkOut) && (
  !decide (765 ≤ p ∧ p ≤ 771) && (
  !decide (p = sitePipe2Out) && (
  !decide (778 ≤ p ∧ p ≤ 784) && (
  !decide (p = sitePipeOut) && (
  !decide (348 ≤ p ∧ p ≤ 363) && (
  !decide (353 ≤ p ∧ p ≤ 363) && (
  !decide (p = siteIoctlIn) && (
  !decide (p = siteIoctlOut) && (
  !decide (p = 791) && (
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
  !decide (836 ≤ p ∧ p ≤ 845) && (
  !decide (p = siteSelPairA) && (
  !decide (p = siteSelPairB) && (
  !decide (861 ≤ p ∧ p ≤ 870) && (
  !decide (p = siteSelTimeA) && (
  !decide (p = siteSelTimeB) && (
  !decide (p = 890) && (
  !decide (p = siteSelMask) && (
  !decide (905 ≤ p ∧ p ≤ 977) && (
  !decide (p = siteSelIn0) && (
  !decide (p = siteSelIn1) && (
  !decide (p = siteSelIn2) && (
  !decide (p = siteSelOut0) && (
  !decide (p = siteSelOut1) && (
  !decide (p = siteSelOut2) && (
  !decide (p = siteSelTimeOut) && (
  !decide (989 ≤ p ∧ p ≤ 998) && (
  !decide (p = sitePpTimeA) && (
  !decide (p = sitePpTimeB) && (
  !decide (p = 1018) && (
  !decide (p = sitePpMask) && (
  !decide (p = 1034) && (
  !decide (p = sitePpoll) && (
  !decide (p = sitePpTimeOut) && (
  !decide (1051 ≤ p ∧ p ≤ 1052) && (
  !decide (p = siteAffinity) && (
  !decide (1073 ≤ p ∧ p ≤ 1077) && (
  !decide (p = siteEpCtlIn) && (
  !decide (p = 1100) && (
  !decide (p = siteEpMask) && (
  !decide (1118 ≤ p ∧ p ≤ 1119) && (
  !decide (p = 1120) && (
  !decide (p = 1121))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
        <;> (try simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask,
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
       site_closer hp hi text30)

set_option maxRecDepth 100000 in
def text31 : { C : List Instr // (prog.drop 992).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w31 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 992 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1024) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 992 .. 1024 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text31.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
       site_closer hp hi text31)

set_option maxRecDepth 100000 in
def text32 : { C : List Instr // (prog.drop 1024).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w32 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1024 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1056) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1024 .. 1056 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text32.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
       site_closer hp hi text32)

set_option maxRecDepth 100000 in
def text33 : { C : List Instr // (prog.drop 1056).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w33 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1056 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1088) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1056 .. 1088 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text33.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
       site_closer hp hi text33)

set_option maxRecDepth 100000 in
def text34 : { C : List Instr // (prog.drop 1088).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w34 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1088 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1120) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1088 .. 1120 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text34.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
       site_closer hp hi text34)

set_option maxRecDepth 100000 in
def text35 : { C : List Instr // (prog.drop 1120).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w35 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1120 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1120 .. 1129 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text35.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at hi
       site_closer hp hi text35)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 32 ∨ (32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 64) ∨ (64 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 96) ∨ (96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 128) ∨ (128 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 160) ∨ (160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 192) ∨ (192 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 224) ∨ (224 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 256) ∨ (256 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 288) ∨ (288 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 320) ∨ (320 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 352) ∨ (352 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 384) ∨ (384 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 416) ∨ (416 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 448) ∨ (448 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 480) ∨ (480 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 512) ∨ (512 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 544) ∨ (544 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 576) ∨ (576 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 608) ∨ (608 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 640) ∨ (640 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 672) ∨ (672 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 704) ∨ (704 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 736) ∨ (736 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 768) ∨ (768 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 800) ∨ (800 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 832) ∨ (832 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 864) ∨ (864 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 896) ∨ (896 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 928) ∨ (928 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 960) ∨ (960 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 992) ∨ (992 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1024) ∨ (1024 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1056) ∨ (1056 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1088) ∨ (1088 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1120) ∨ 1120 ≤ (s.cpu c).pc) with hw | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw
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
    · exact inv_step_w31 s c v h h1 h2
    · exact inv_step_w32 s c v h h1 h2
    · exact inv_step_w33 s c v h h1 h2
    · exact inv_step_w34 s c v h h1 h2
    · exact inv_step_w35 s c v h hw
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
      simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask] at $hc:ident $hs:ident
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

/-- readlinkat's and readlink's copy out: `len` bytes of the link's
text, `len` at most the size `n` and `n` at most SCRATCH_LEN, and
`[q, q + len)` inside the user half. -/
theorem readlink_out_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteReadlinkatOut ∨ (s.cpu c).pc = siteReadlinkOut) :
    (s.cpu c).l "q" + (s.cpu c).l "len" ≤ T ∧ (s.cpu c).l "len" ≤ (s.cpu c).l "n" ∧
      (s.cpu c).l "n" ≤ 512 := by
  have hc := sites_checked n h c
  rcases hs with hs | hs
  · at_site hc hs
  · at_site hc hs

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
    "left = vfs_path_in(p)", "len = sys_readlinkat(a0)", "left = copy_out_scratch(q, len)",
    "left = vfs_path_in(p)", "len = sys_readlinkat(AT_FDCWD)", "left = copy_out_scratch(q, len)",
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
    "ret = sys_sched_getaffinity(a0, a1)", "left = copy_out_scratch(q, n)",
    "ret = sys_eventfd2(a0, a1)",
    "ret = sys_epoll_create1(a0)", "left = copy_in_scratch(p, EPOLL_EVENT_LEN)",
    "ret = sys_epoll_ctl(a0, a1, a2, p != 0)", "left = copy_in_word(q, &w)",
    "ret = sys_epoll_pwait(a0, p, a2, c, a3, v != 0, m, true)",
    "ret = sys_epoll_pwait(a0, 0, a2, c, a3, v != 0, m, false)"] := by
  decide
theorem prims_eq : primNames dispatch = ["exec_begin", "sys_exit", "sys_exit_group", "sys_enosys"] := by decide

end Syscall.Dispatch
