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
epoll_ctl, epoll_wait and epoll_pwait (files/epoll.lean); wait4
with a rusage (a case of its own, at the end) and getrusage. Any other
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
/-- A struct rusage (wait4's and getrusage's). -/
def rusageLen : Expr := .sym "RUSAGE_LEN" 144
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
def sysGetrusage : Expr := .sym "SYS_getrusage" 98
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

/-- The iovecs in turn: base and length each read by a site, then
`one` with them in `p` and `n`. -/
def vecIov (one : Stmt) : Stmt :=
  .«while» (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1)))
    (.seq (.call iovBaseCall (.seq (flag "left") (result "w")))
       (.ite (.ne (.var "left") (.lit 0)) vecFail
          (.seq (.assign "p" (.var "w"))
             (.seq (.call iovLenCall (.seq (flag "left") (result "w")))
                (.ite (.ne (.var "left") (.lit 0)) vecFail
                   (.seq (.assign "n" (.var "w")) one))))))

def vecLoop' (text : String) : Stmt := vecIov (vecOne text)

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

/-- writev on a record file (files/vfs.h, FILE_RECORD: the frame
descriptor, files/netdev_glue.c), whose write is one whole message:
`sys_fd_record` answers whether the descriptor names one open for
writing. Its iovecs are gathered, in order, into the thread's record
stage (RECORD_MAX bytes), each iovec's range checked and moved in
chunks of at most SYS_WRITE_MAX through the file layer's chunk copy
(`vfs_copy_in_chunk`, a site) and appended at `tot + i`
(`record_put`, kernel to kernel); then the stage goes to the file's
write once (`sys_write_record`), and its answer is writev's. A range
outside the user half or a fault part-way is EFAULT and a total over
RECORD_MAX is EMSGSIZE, and either way nothing is handed over: a
part of a message must not go out. A total of zero is 0, as write's
is, the file not called. -/
def recordCall : String := "rec = sys_fd_record(a0)"
def recordInCall : String := "left = vfs_copy_in_chunk(p + i, k)"
def recordPutCall : String := "record_put(tot + i, k)"
def recordWriteCall : String := "ret = sys_write_record(a0, tot)"
/-- `RECORD_MAX`: the record stage's size, the most bytes a gathered
writev carries (NET_FRAME_MAX, the largest frame). -/
def recordMax : Expr := .sym "RECORD_MAX" 1514
def emsgsize : Expr := .sym "ERR(EMSGSIZE)" (2 ^ 64 - 90)

/-- One iovec gathered, `[p, p + n)` after its check and with
`tot + n ≤ RECORD_MAX`: chunks of at most SYS_WRITE_MAX copied in
and appended, `i` advancing by `k`, until `n` bytes or a fault. -/
def gatherOne : Stmt :=
  .ite (inUser "p" "n")
    (.ite (.and (.lt (.var "n") (.add recordMax (.lit 1)))
                (.lt (.var "tot") (.add (.sub recordMax (.var "n")) (.lit 1))))
      (.seq (.assign "i" (.lit 0))
      (.seq (.assign "left" (.lit 0))
      (.seq (.«while» (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0)))
          (.seq (.assign "k" (.sub (.var "n") (.var "i")))
          (.seq (.ite (.lt writeMax (.var "k")) (.assign "k" writeMax) .skip)
          (.seq (.call recordInCall (flag "left"))
                (.ite (.eq (.var "left") (.lit 0))
                   (.seq (.call recordPutCall (.prim "record_put"))
                         (.assign "i" (.add (.var "i") (.var "k"))))
                   .skip)))))
        (.ite (.eq (.var "left") (.lit 0))
           (.seq (.assign "tot" (.add (.var "tot") (.var "n")))
                 (.assign "j" (.add (.var "j") (.lit 1))))
           vecFail))))
      (.seq (.assign "ok" (.lit 0)) (.assign "ret" emsgsize)))
    vecFail

/-- The gather: every iovec into the stage, then one write of it. -/
def gather : Stmt :=
  .seq (.assign "j" (.lit 0))
  (.seq (.assign "tot" (.lit 0))
  (.seq (.assign "ok" (.lit 1))
  (.seq (.assign "ret" (.lit 0))
  (.seq (vecIov gatherOne)
        (.ite (.and (.eq (.var "ok") (.lit 1)) (.ne (.var "tot") (.lit 0)))
           (.call recordWriteCall (result "ret")) .skip)))))

/-- The vector's work once it passed its check, as `vec` has it. -/
def vecBody (text : String) : Stmt :=
  .seq (.assign "j" (.lit 0))
  (.seq (.assign "tot" (.lit 0))
  (.seq (.assign "ok" (.lit 1))
  (.seq (.assign "ret" (.lit 0))
  (.seq (vecLoop' text)
     (.ite (.ne (.var "tot") (.lit 0))
        (.assign "ret" (.var "tot"))
        (.ite (.eq (.var "ok") (.lit 1)) (.assign "ret" (.lit 0)) .skip))))))

/-- `writev(fd, iov, cnt)`: the vector checked as `vec` checks it;
then a record file's iovecs gathered into one write (`gather`), and
any other file's written an iovec at a time, as before (`vecBody`). -/
def writev : Stmt :=
  .seq (.assign "v" (.var "a1"))
  (.seq (.assign "c" (.var "a2"))
  (.ite (.and (.lt (.var "c") (.add iovMax (.lit 1))) (below "v" iovBytes))
     (.seq (.call recordCall (flag "rec"))
        (.ite (.eq (.var "rec") (.lit 0)) (vecBody writeCall) gather))
     (.call vecErrCall (result "ret"))))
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

/-- `wait4(pid, status, options, rusage)` with no rusage (the case's
test: `a3` is 0): the status pointer may be NULL or must have four
bytes inside the user half; the trusted wait returns the pid, 0
(WNOHANG, none ready) or an error and leaves the status word in
`st`, which is copied out when asked and a pid was returned, as
Linux's kernel_wait4 does (`ret > 0`). -/
def wait4 : Stmt :=
  .seq (.assign "p" (.var "a1"))
  (.ite (optBelow "p" (.lit 4))
     (.seq (.call "ret = sys_wait4(a0, a2, a3, &st)" (result "ret"))
           (.ite (.and (.ne (.var "p") (.lit 0))
                   (.and (.ne (.var "ret") (.lit 0)) (.lt (.var "ret") errFirst)))
              (.seq (.call waitStatusCall (flag "left"))
                    (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
              .skip))
     (.assign "ret" efault))

/-- `wait4(pid, status, options, rusage)` with a rusage (`a3` not 0;
a case of its own at the end of `cases`, so the pcs before it do not
move). As Linux's wait4 orders it: the wait first (the trusted wait,
told by `a3` that a rusage is wanted, fills the scratch area with it
when it returns a pid), then the status word as above, then, only if
a pid is still the answer, the rusage: `[q, q + RUSAGE_LEN)` checked
straight before its copy, EFAULT when it is outside the user half or
the copy faults. The child is reaped by then, as on Linux. -/
def wait4Ru : Stmt :=
  .seq (.assign "p" (.var "a1"))
  (.seq (.assign "q" (.var "a3"))
  (.ite (optBelow "p" (.lit 4))
     (.seq (.call "ret = sys_wait4(a0, a2, a3, &st)" (result "ret"))
     (.seq (.ite (.and (.ne (.var "p") (.lit 0))
                   (.and (.ne (.var "ret") (.lit 0)) (.lt (.var "ret") errFirst)))
              (.seq (.call waitStatusCall (flag "left"))
                    (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
              .skip)
           (.ite (.and (.ne (.var "ret") (.lit 0)) (.lt (.var "ret") errFirst))
              (.ite (below "q" rusageLen)
                 (.seq (.call (outCall "RUSAGE_LEN") (flag "left"))
                       (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
                 (.assign "ret" efault))
              .skip)))
     (.assign "ret" efault)))

/-- `getrusage(who, usage)`: the trusted call answers for `who`
(EINVAL for one it does not know) and fills the scratch area; then
`[q, q + RUSAGE_LEN)` is checked straight before its copy, so the
errors come in Linux's order (EINVAL before EFAULT). -/
def getrusage : Stmt :=
  .seq (.assign "q" (.var "a1"))
  (.seq (.call "ret = sys_getrusage(a0)" (result "ret"))
  (.ite (.lt (.var "ret") errFirst)
     (.ite (below "q" rusageLen)
        (.seq (.call (outCall "RUSAGE_LEN") (flag "left"))
              (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
        (.assign "ret" efault))
     .skip))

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
   (.and (on sysWait4) (.eq (.var "a3") (.lit 0)), wait4),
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
   (.or (on sysEpollWait) (on sysEpollPwait), epollPwait),
   (on sysWait4, wait4Ru),
   (on sysGetrusage, getrusage)]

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
      .br .tt 1218,   -- 0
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
      .jmp 1217,   -- 15
      .br (.eq (.var "nr") (.sym "SYS_writev" 20)) 115,   -- 16
      .assign "v" (.var "a1"),   -- 17
      .assign "c" (.var "a2"),   -- 18
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 113,   -- 19
      .choose "rec" (.lit 2),   -- 20
      .br (.eq (.var "rec") (.lit 0)) 62,   -- 21
      .assign "j" (.lit 0),   -- 22
      .assign "tot" (.lit 0),   -- 23
      .assign "ok" (.lit 1),   -- 24
      .assign "ret" (.lit 0),   -- 25
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 55,   -- 26
      .choose "left" (.lit 2),   -- 27
      .choose "w" (.lit 18446744073709551616),   -- 28
      .br (.ne (.var "left") (.lit 0)) 33,   -- 29
      .assign "ok" (.lit 0),   -- 30
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 31
      .jmp 54,   -- 32
      .assign "p" (.var "w"),   -- 33
      .choose "left" (.lit 2),   -- 34
      .choose "w" (.lit 18446744073709551616),   -- 35
      .br (.ne (.var "left") (.lit 0)) 40,   -- 36
      .assign "ok" (.lit 0),   -- 37
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 38
      .jmp 54,   -- 39
      .assign "n" (.var "w"),   -- 40
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 52,   -- 41
      .choose "ret" (.lit 18446744073709551616),   -- 42
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 50,   -- 43
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 44
      .br (.ne (.var "ret") (.var "n")) 48,   -- 45
      .assign "ok" (.lit 0),   -- 46
      .jmp 48,   -- 47
      .assign "j" (.add (.var "j") (.lit 1)),   -- 48
      .jmp 51,   -- 49
      .assign "ok" (.lit 0),   -- 50
      .jmp 54,   -- 51
      .assign "ok" (.lit 0),   -- 52
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 53
      .jmp 26,   -- 54
      .br (.ne (.var "tot") (.lit 0)) 58,   -- 55
      .assign "ret" (.var "tot"),   -- 56
      .jmp 61,   -- 57
      .br (.eq (.var "ok") (.lit 1)) 61,   -- 58
      .assign "ret" (.lit 0),   -- 59
      .jmp 61,   -- 60
      .jmp 112,   -- 61
      .assign "j" (.lit 0),   -- 62
      .assign "tot" (.lit 0),   -- 63
      .assign "ok" (.lit 1),   -- 64
      .assign "ret" (.lit 0),   -- 65
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 109,   -- 66
      .choose "left" (.lit 2),   -- 67
      .choose "w" (.lit 18446744073709551616),   -- 68
      .br (.ne (.var "left") (.lit 0)) 73,   -- 69
      .assign "ok" (.lit 0),   -- 70
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 71
      .jmp 108,   -- 72
      .assign "p" (.var "w"),   -- 73
      .choose "left" (.lit 2),   -- 74
      .choose "w" (.lit 18446744073709551616),   -- 75
      .br (.ne (.var "left") (.lit 0)) 80,   -- 76
      .assign "ok" (.lit 0),   -- 77
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 78
      .jmp 108,   -- 79
      .assign "n" (.var "w"),   -- 80
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 106,   -- 81
      .br (.and (.lt (.var "n") (.add (.sym "RECORD_MAX" 1514) (.lit 1))) (.lt (.var "tot") (.add (.sub (.sym "RECORD_MAX" 1514) (.var "n")) (.lit 1)))) 103,   -- 82
      .assign "i" (.lit 0),   -- 83
      .assign "left" (.lit 0),   -- 84
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 96,   -- 85
      .assign "k" (.sub (.var "n") (.var "i")),   -- 86
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 90,   -- 87
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 88
      .jmp 90,   -- 89
      .choose "left" (.lit 2),   -- 90
      .br (.eq (.var "left") (.lit 0)) 95,   -- 91
      .prim "record_put",   -- 92
      .assign "i" (.add (.var "i") (.var "k")),   -- 93
      .jmp 95,   -- 94
      .jmp 85,   -- 95
      .br (.eq (.var "left") (.lit 0)) 100,   -- 96
      .assign "tot" (.add (.var "tot") (.var "n")),   -- 97
      .assign "j" (.add (.var "j") (.lit 1)),   -- 98
      .jmp 102,   -- 99
      .assign "ok" (.lit 0),   -- 100
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 101
      .jmp 105,   -- 102
      .assign "ok" (.lit 0),   -- 103
      .assign "ret" (.sym "ERR(EMSGSIZE)" 18446744073709551526),   -- 104
      .jmp 108,   -- 105
      .assign "ok" (.lit 0),   -- 106
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 107
      .jmp 66,   -- 108
      .br (.and (.eq (.var "ok") (.lit 1)) (.ne (.var "tot") (.lit 0))) 112,   -- 109
      .choose "ret" (.lit 18446744073709551616),   -- 110
      .jmp 112,   -- 111
      .jmp 114,   -- 112
      .choose "ret" (.lit 18446744073709551616),   -- 113
      .jmp 1217,   -- 114
      .br (.eq (.var "nr") (.sym "SYS_execve" 59)) 182,   -- 115
      .assign "p" (.var "a0"),   -- 116
      .assign "v" (.var "a1"),   -- 117
      .assign "e" (.var "a2"),   -- 118
      .br (.and (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) (.and (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))) (.lt (.var "e") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))))) 180,   -- 119
      .prim "exec_begin",   -- 120
      .choose "left" (.lit 2),   -- 121
      .br (.ne (.var "left") (.lit 0)) 125,   -- 122
      .assign "ret" (.var "left"),   -- 123
      .jmp 179,   -- 124
      .assign "ret" (.lit 0),   -- 125
      .assign "i" (.lit 0),   -- 126
      .assign "argc" (.sym "EXEC_ARGV_MAX" 32),   -- 127
      .br (.and (.lt (.var "i") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 147,   -- 128
      .choose "left" (.lit 2),   -- 129
      .choose "w" (.lit 18446744073709551616),   -- 130
      .br (.ne (.var "left") (.lit 0)) 134,   -- 131
      .assign "ret" (.var "left"),   -- 132
      .jmp 146,   -- 133
      .br (.eq (.var "w") (.lit 0)) 138,   -- 134
      .assign "argc" (.var "i"),   -- 135
      .assign "i" (.sym "EXEC_ARGV_MAX" 32),   -- 136
      .jmp 146,   -- 137
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 145,   -- 138
      .choose "left" (.lit 2),   -- 139
      .br (.ne (.var "left") (.lit 0)) 143,   -- 140
      .assign "ret" (.var "left"),   -- 141
      .jmp 143,   -- 142
      .assign "i" (.add (.var "i") (.lit 1)),   -- 143
      .jmp 146,   -- 144
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 145
      .jmp 128,   -- 146
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "argc") (.sym "EXEC_ARGV_MAX" 32))) 150,   -- 147
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 148
      .jmp 150,   -- 149
      .br (.eq (.var "ret") (.lit 0)) 176,   -- 150
      .assign "j" (.lit 0),   -- 151
      .assign "envc" (.sym "EXEC_ARGV_MAX" 32),   -- 152
      .br (.and (.lt (.var "j") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 172,   -- 153
      .choose "left" (.lit 2),   -- 154
      .choose "w" (.lit 18446744073709551616),   -- 155
      .br (.ne (.var "left") (.lit 0)) 159,   -- 156
      .assign "ret" (.var "left"),   -- 157
      .jmp 171,   -- 158
      .br (.eq (.var "w") (.lit 0)) 163,   -- 159
      .assign "envc" (.var "j"),   -- 160
      .assign "j" (.sym "EXEC_ARGV_MAX" 32),   -- 161
      .jmp 171,   -- 162
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 170,   -- 163
      .choose "left" (.lit 2),   -- 164
      .br (.ne (.var "left") (.lit 0)) 168,   -- 165
      .assign "ret" (.var "left"),   -- 166
      .jmp 168,   -- 167
      .assign "j" (.add (.var "j") (.lit 1)),   -- 168
      .jmp 171,   -- 169
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 170
      .jmp 153,   -- 171
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "envc") (.sym "EXEC_ARGV_MAX" 32))) 175,   -- 172
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 173
      .jmp 175,   -- 174
      .jmp 176,   -- 175
      .br (.eq (.var "ret") (.lit 0)) 179,   -- 176
      .choose "ret" (.lit 18446744073709551616),   -- 177
      .jmp 179,   -- 178
      .jmp 181,   -- 179
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 180
      .jmp 1217,   -- 181
      .br (.and (.eq (.var "nr") (.sym "SYS_wait4" 61)) (.eq (.var "a3") (.lit 0))) 195,   -- 182
      .assign "p" (.var "a1"),   -- 183
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 193,   -- 184
      .choose "ret" (.lit 18446744073709551616),   -- 185
      .br (.and (.ne (.var "p") (.lit 0)) (.and (.ne (.var "ret") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)))) 192,   -- 186
      .choose "left" (.lit 2),   -- 187
      .br (.ne (.var "left") (.lit 0)) 191,   -- 188
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 189
      .jmp 191,   -- 190
      .jmp 192,   -- 191
      .jmp 194,   -- 192
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 193
      .jmp 1217,   -- 194
      .br (.eq (.var "nr") (.sym "SYS_exit" 60)) 199,   -- 195
      .prim "sys_exit",   -- 196
      .assign "ret" (.lit 0),   -- 197
      .jmp 1217,   -- 198
      .br (.eq (.var "nr") (.sym "SYS_exit_group" 231)) 203,   -- 199
      .prim "sys_exit_group",   -- 200
      .assign "ret" (.lit 0),   -- 201
      .jmp 1217,   -- 202
      .br (.eq (.var "nr") (.sym "SYS_getpid" 39)) 206,   -- 203
      .choose "ret" (.lit 18446744073709551616),   -- 204
      .jmp 1217,   -- 205
      .br (.eq (.var "nr") (.sym "SYS_gettid" 186)) 209,   -- 206
      .choose "ret" (.lit 18446744073709551616),   -- 207
      .jmp 1217,   -- 208
      .br (.eq (.var "nr") (.sym "SYS_getppid" 110)) 212,   -- 209
      .choose "ret" (.lit 18446744073709551616),   -- 210
      .jmp 1217,   -- 211
      .br (.eq (.var "nr") (.sym "SYS_clone" 56)) 226,   -- 212
      .assign "p" (.var "a2"),   -- 213
      .assign "q" (.var "a3"),   -- 214
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))))) 224,   -- 215
      .choose "ret" (.lit 18446744073709551616),   -- 216
      .br (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 223,   -- 217
      .choose "left" (.lit 2),   -- 218
      .br (.ne (.var "left") (.lit 0)) 222,   -- 219
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 220
      .jmp 222,   -- 221
      .jmp 223,   -- 222
      .jmp 225,   -- 223
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 224
      .jmp 1217,   -- 225
      .br (.eq (.var "nr") (.sym "SYS_fork" 57)) 229,   -- 226
      .choose "ret" (.lit 18446744073709551616),   -- 227
      .jmp 1217,   -- 228
      .br (.eq (.var "nr") (.sym "SYS_vfork" 58)) 232,   -- 229
      .choose "ret" (.lit 18446744073709551616),   -- 230
      .jmp 1217,   -- 231
      .br (.eq (.var "nr") (.sym "SYS_kill" 62)) 235,   -- 232
      .choose "ret" (.lit 18446744073709551616),   -- 233
      .jmp 1217,   -- 234
      .br (.eq (.var "nr") (.sym "SYS_rt_sigaction" 13)) 256,   -- 235
      .assign "p" (.var "a1"),   -- 236
      .assign "q" (.var "a2"),   -- 237
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGACTION_LEN" 32)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGACTION_LEN" 32)) (.lit 1))))) 254,   -- 238
      .assign "left" (.lit 0),   -- 239
      .br (.ne (.var "p") (.lit 0)) 243,   -- 240
      .choose "left" (.lit 2),   -- 241
      .jmp 243,   -- 242
      .br (.ne (.var "left") (.lit 0)) 246,   -- 243
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 244
      .jmp 253,   -- 245
      .choose "ret" (.lit 18446744073709551616),   -- 246
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 253,   -- 247
      .choose "left" (.lit 2),   -- 248
      .br (.ne (.var "left") (.lit 0)) 252,   -- 249
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 250
      .jmp 252,   -- 251
      .jmp 253,   -- 252
      .jmp 255,   -- 253
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 254
      .jmp 1217,   -- 255
      .br (.eq (.var "nr") (.sym "SYS_rt_sigprocmask" 14)) 277,   -- 256
      .assign "p" (.var "a1"),   -- 257
      .assign "q" (.var "a2"),   -- 258
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))))) 275,   -- 259
      .assign "left" (.lit 0),   -- 260
      .br (.ne (.var "p") (.lit 0)) 264,   -- 261
      .choose "left" (.lit 2),   -- 262
      .jmp 264,   -- 263
      .br (.ne (.var "left") (.lit 0)) 267,   -- 264
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 265
      .jmp 274,   -- 266
      .choose "ret" (.lit 18446744073709551616),   -- 267
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 274,   -- 268
      .choose "left" (.lit 2),   -- 269
      .br (.ne (.var "left") (.lit 0)) 273,   -- 270
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 271
      .jmp 273,   -- 272
      .jmp 274,   -- 273
      .jmp 276,   -- 274
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 275
      .jmp 1217,   -- 276
      .br (.eq (.var "nr") (.sym "SYS_prlimit64" 302)) 298,   -- 277
      .assign "p" (.var "a2"),   -- 278
      .assign "q" (.var "a3"),   -- 279
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RLIMIT_LEN" 16)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RLIMIT_LEN" 16)) (.lit 1))))) 296,   -- 280
      .assign "left" (.lit 0),   -- 281
      .br (.ne (.var "p") (.lit 0)) 285,   -- 282
      .choose "left" (.lit 2),   -- 283
      .jmp 285,   -- 284
      .br (.ne (.var "left") (.lit 0)) 288,   -- 285
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 286
      .jmp 295,   -- 287
      .choose "ret" (.lit 18446744073709551616),   -- 288
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 295,   -- 289
      .choose "left" (.lit 2),   -- 290
      .br (.ne (.var "left") (.lit 0)) 294,   -- 291
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 292
      .jmp 294,   -- 293
      .jmp 295,   -- 294
      .jmp 297,   -- 295
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 296
      .jmp 1217,   -- 297
      .br (.eq (.var "nr") (.sym "SYS_clock_gettime" 228)) 311,   -- 298
      .assign "q" (.var "a1"),   -- 299
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 309,   -- 300
      .choose "ret" (.lit 18446744073709551616),   -- 301
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 308,   -- 302
      .choose "left" (.lit 2),   -- 303
      .br (.ne (.var "left") (.lit 0)) 307,   -- 304
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 305
      .jmp 307,   -- 306
      .jmp 308,   -- 307
      .jmp 310,   -- 308
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 309
      .jmp 1217,   -- 310
      .br (.eq (.var "nr") (.sym "SYS_nanosleep" 35)) 322,   -- 311
      .assign "p" (.var "a0"),   -- 312
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 320,   -- 313
      .choose "left" (.lit 2),   -- 314
      .br (.ne (.var "left") (.lit 0)) 318,   -- 315
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 316
      .jmp 319,   -- 317
      .choose "ret" (.lit 18446744073709551616),   -- 318
      .jmp 321,   -- 319
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 320
      .jmp 1217,   -- 321
      .br (.eq (.var "nr") (.sym "SYS_uname" 63)) 335,   -- 322
      .assign "q" (.var "a0"),   -- 323
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "UTS_LEN" 390)) (.lit 1))) 333,   -- 324
      .choose "ret" (.lit 18446744073709551616),   -- 325
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 332,   -- 326
      .choose "left" (.lit 2),   -- 327
      .br (.ne (.var "left") (.lit 0)) 331,   -- 328
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 329
      .jmp 331,   -- 330
      .jmp 332,   -- 331
      .jmp 334,   -- 332
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 333
      .jmp 1217,   -- 334
      .br (.and (.eq (.var "nr") (.sym "SYS_getrandom" 318)) (.lt (.mod (.var "a2") (.sym "GRND_FLAGS_WORD" 4294967296)) (.sym "GRND_FLAGS_END" 6))) 361,   -- 335
      .assign "p" (.var "a0"),   -- 336
      .assign "n" (.var "a1"),   -- 337
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 359,   -- 338
      .assign "i" (.lit 0),   -- 339
      .assign "left" (.lit 0),   -- 340
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 351,   -- 341
      .assign "k" (.sub (.var "n") (.var "i")),   -- 342
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 346,   -- 343
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 344
      .jmp 346,   -- 345
      .choose "left" (.lit 2),   -- 346
      .br (.eq (.var "left") (.lit 0)) 350,   -- 347
      .assign "i" (.add (.var "i") (.var "k")),   -- 348
      .jmp 350,   -- 349
      .jmp 341,   -- 350
      .br (.eq (.var "left") (.lit 0)) 354,   -- 351
      .assign "ret" (.var "n"),   -- 352
      .jmp 358,   -- 353
      .br (.eq (.var "i") (.lit 0)) 357,   -- 354
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 355
      .jmp 358,   -- 356
      .assign "ret" (.var "i"),   -- 357
      .jmp 360,   -- 358
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 359
      .jmp 1217,   -- 360
      .br (.eq (.var "nr") (.sym "SYS_arch_prctl" 158)) 377,   -- 361
      .br (.eq (.var "a0") (.sym "ARCH_GET_FS" 4099)) 375,   -- 362
      .assign "q" (.var "a1"),   -- 363
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 373,   -- 364
      .choose "ret" (.lit 18446744073709551616),   -- 365
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 372,   -- 366
      .choose "left" (.lit 2),   -- 367
      .br (.ne (.var "left") (.lit 0)) 371,   -- 368
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 369
      .jmp 371,   -- 370
      .jmp 372,   -- 371
      .jmp 374,   -- 372
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 373
      .jmp 376,   -- 374
      .choose "ret" (.lit 18446744073709551616),   -- 375
      .jmp 1217,   -- 376
      .br (.eq (.var "nr") (.sym "SYS_set_tid_address" 218)) 384,   -- 377
      .assign "p" (.var "a0"),   -- 378
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 381,   -- 379
      .jmp 382,   -- 380
      .assign "p" (.lit 0),   -- 381
      .choose "ret" (.lit 18446744073709551616),   -- 382
      .jmp 1217,   -- 383
      .br (.eq (.var "nr") (.sym "SYS_set_robust_list" 273)) 387,   -- 384
      .choose "ret" (.lit 18446744073709551616),   -- 385
      .jmp 1217,   -- 386
      .br (.eq (.var "nr") (.sym "SYS_brk" 12)) 390,   -- 387
      .choose "ret" (.lit 18446744073709551616),   -- 388
      .jmp 1217,   -- 389
      .br (.eq (.var "nr") (.sym "SYS_mmap" 9)) 393,   -- 390
      .choose "ret" (.lit 18446744073709551616),   -- 391
      .jmp 1217,   -- 392
      .br (.eq (.var "nr") (.sym "SYS_munmap" 11)) 396,   -- 393
      .choose "ret" (.lit 18446744073709551616),   -- 394
      .jmp 1217,   -- 395
      .br (.eq (.var "nr") (.sym "SYS_madvise" 28)) 399,   -- 396
      .choose "ret" (.lit 18446744073709551616),   -- 397
      .jmp 1217,   -- 398
      .br (.eq (.var "nr") (.sym "SYS_ioctl" 16)) 420,   -- 399
      .choose "n" (.add (.sym "SCRATCH_LEN" 512) (.lit 1)),   -- 400
      .br (.eq (.var "n") (.lit 0)) 404,   -- 401
      .choose "ret" (.lit 18446744073709551616),   -- 402
      .jmp 419,   -- 403
      .assign "p" (.var "a2"),   -- 404
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 418,   -- 405
      .choose "left" (.lit 2),   -- 406
      .br (.ne (.var "left") (.lit 0)) 410,   -- 407
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 408
      .jmp 417,   -- 409
      .choose "ret" (.lit 18446744073709551616),   -- 410
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 417,   -- 411
      .choose "left" (.lit 2),   -- 412
      .br (.ne (.var "left") (.lit 0)) 416,   -- 413
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 414
      .jmp 416,   -- 415
      .jmp 417,   -- 416
      .jmp 419,   -- 417
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 418
      .jmp 1217,   -- 419
      .br (.eq (.var "nr") (.sym "SYS_sched_yield" 24)) 423,   -- 420
      .choose "ret" (.lit 18446744073709551616),   -- 421
      .jmp 1217,   -- 422
      .br (.eq (.var "nr") (.sym "SYS_getuid" 102)) 426,   -- 423
      .choose "ret" (.lit 18446744073709551616),   -- 424
      .jmp 1217,   -- 425
      .br (.eq (.var "nr") (.sym "SYS_geteuid" 107)) 429,   -- 426
      .choose "ret" (.lit 18446744073709551616),   -- 427
      .jmp 1217,   -- 428
      .br (.eq (.var "nr") (.sym "SYS_getgid" 104)) 432,   -- 429
      .choose "ret" (.lit 18446744073709551616),   -- 430
      .jmp 1217,   -- 431
      .br (.eq (.var "nr") (.sym "SYS_getegid" 108)) 435,   -- 432
      .choose "ret" (.lit 18446744073709551616),   -- 433
      .jmp 1217,   -- 434
      .br (.eq (.var "nr") (.sym "SYS_sigaltstack" 131)) 456,   -- 435
      .assign "p" (.var "a0"),   -- 436
      .assign "q" (.var "a1"),   -- 437
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STACK_T_LEN" 24)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STACK_T_LEN" 24)) (.lit 1))))) 454,   -- 438
      .assign "left" (.lit 0),   -- 439
      .br (.ne (.var "p") (.lit 0)) 443,   -- 440
      .choose "left" (.lit 2),   -- 441
      .jmp 443,   -- 442
      .br (.ne (.var "left") (.lit 0)) 446,   -- 443
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 444
      .jmp 453,   -- 445
      .choose "ret" (.lit 18446744073709551616),   -- 446
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 453,   -- 447
      .choose "left" (.lit 2),   -- 448
      .br (.ne (.var "left") (.lit 0)) 452,   -- 449
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 450
      .jmp 452,   -- 451
      .jmp 453,   -- 452
      .jmp 455,   -- 453
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 454
      .jmp 1217,   -- 455
      .br (.eq (.var "nr") (.sym "SYS_rt_sigreturn" 15)) 477,   -- 456
      .choose "p" (.lit 18446744073709551616),   -- 457
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGFRAME_UC_LEN" 304)) (.lit 1))) 475,   -- 458
      .choose "left" (.lit 2),   -- 459
      .br (.ne (.var "left") (.lit 0)) 463,   -- 460
      .choose "ret" (.lit 18446744073709551616),   -- 461
      .jmp 474,   -- 462
      .choose "w" (.lit 18446744073709551616),   -- 463
      .br (.eq (.var "w") (.lit 0)) 466,   -- 464
      .jmp 470,   -- 465
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "FPSTATE_LEN" 512)) (.lit 1))) 469,   -- 466
      .choose "left" (.lit 2),   -- 467
      .jmp 470,   -- 468
      .assign "left" (.lit 1),   -- 469
      .br (.ne (.var "left") (.lit 0)) 473,   -- 470
      .choose "ret" (.lit 18446744073709551616),   -- 471
      .jmp 474,   -- 472
      .choose "ret" (.lit 18446744073709551616),   -- 473
      .jmp 476,   -- 474
      .choose "ret" (.lit 18446744073709551616),   -- 475
      .jmp 1217,   -- 476
      .br (.eq (.var "nr") (.sym "SYS_mprotect" 10)) 480,   -- 477
      .choose "ret" (.lit 18446744073709551616),   -- 478
      .jmp 1217,   -- 479
      .br (.eq (.var "nr") (.sym "SYS_futex" 202)) 501,   -- 480
      .assign "w" (.var "a0"),   -- 481
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 499,   -- 482
      .br (.or (.eq (.var "a1") (.sym "FUTEX_WAIT" 0)) (.eq (.var "a1") (.sym "(FUTEX_WAIT | FUTEX_PRIVATE_FLAG)" 128))) 497,   -- 483
      .assign "p" (.var "a3"),   -- 484
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 495,   -- 485
      .assign "left" (.lit 0),   -- 486
      .br (.ne (.var "p") (.lit 0)) 490,   -- 487
      .choose "left" (.lit 2),   -- 488
      .jmp 490,   -- 489
      .br (.ne (.var "left") (.lit 0)) 493,   -- 490
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 491
      .jmp 494,   -- 492
      .choose "ret" (.lit 18446744073709551616),   -- 493
      .jmp 496,   -- 494
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 495
      .jmp 498,   -- 496
      .choose "ret" (.lit 18446744073709551616),   -- 497
      .jmp 500,   -- 498
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 499
      .jmp 1217,   -- 500
      .br (.eq (.var "nr") (.sym "SYS_tkill" 200)) 504,   -- 501
      .choose "ret" (.lit 18446744073709551616),   -- 502
      .jmp 1217,   -- 503
      .br (.eq (.var "nr") (.sym "SYS_tgkill" 234)) 507,   -- 504
      .choose "ret" (.lit 18446744073709551616),   -- 505
      .jmp 1217,   -- 506
      .br (.eq (.var "nr") (.sym "SYS_clock_nanosleep" 230)) 518,   -- 507
      .assign "p" (.var "a2"),   -- 508
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 516,   -- 509
      .choose "left" (.lit 2),   -- 510
      .br (.ne (.var "left") (.lit 0)) 514,   -- 511
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 512
      .jmp 515,   -- 513
      .choose "ret" (.lit 18446744073709551616),   -- 514
      .jmp 517,   -- 515
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 516
      .jmp 1217,   -- 517
      .br (.eq (.var "nr") (.sym "SYS_read" 0)) 526,   -- 518
      .assign "p" (.var "a1"),   -- 519
      .assign "n" (.var "a2"),   -- 520
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 524,   -- 521
      .choose "ret" (.lit 18446744073709551616),   -- 522
      .jmp 525,   -- 523
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 524
      .jmp 1217,   -- 525
      .br (.eq (.var "nr") (.sym "SYS_readv" 19)) 572,   -- 526
      .assign "v" (.var "a1"),   -- 527
      .assign "c" (.var "a2"),   -- 528
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 570,   -- 529
      .assign "j" (.lit 0),   -- 530
      .assign "tot" (.lit 0),   -- 531
      .assign "ok" (.lit 1),   -- 532
      .assign "ret" (.lit 0),   -- 533
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 563,   -- 534
      .choose "left" (.lit 2),   -- 535
      .choose "w" (.lit 18446744073709551616),   -- 536
      .br (.ne (.var "left") (.lit 0)) 541,   -- 537
      .assign "ok" (.lit 0),   -- 538
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 539
      .jmp 562,   -- 540
      .assign "p" (.var "w"),   -- 541
      .choose "left" (.lit 2),   -- 542
      .choose "w" (.lit 18446744073709551616),   -- 543
      .br (.ne (.var "left") (.lit 0)) 548,   -- 544
      .assign "ok" (.lit 0),   -- 545
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 546
      .jmp 562,   -- 547
      .assign "n" (.var "w"),   -- 548
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 560,   -- 549
      .choose "ret" (.lit 18446744073709551616),   -- 550
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 558,   -- 551
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 552
      .br (.ne (.var "ret") (.var "n")) 556,   -- 553
      .assign "ok" (.lit 0),   -- 554
      .jmp 556,   -- 555
      .assign "j" (.add (.var "j") (.lit 1)),   -- 556
      .jmp 559,   -- 557
      .assign "ok" (.lit 0),   -- 558
      .jmp 562,   -- 559
      .assign "ok" (.lit 0),   -- 560
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 561
      .jmp 534,   -- 562
      .br (.ne (.var "tot") (.lit 0)) 566,   -- 563
      .assign "ret" (.var "tot"),   -- 564
      .jmp 569,   -- 565
      .br (.eq (.var "ok") (.lit 1)) 569,   -- 566
      .assign "ret" (.lit 0),   -- 567
      .jmp 569,   -- 568
      .jmp 571,   -- 569
      .choose "ret" (.lit 18446744073709551616),   -- 570
      .jmp 1217,   -- 571
      .br (.eq (.var "nr") (.sym "SYS_open" 2)) 583,   -- 572
      .assign "p" (.var "a0"),   -- 573
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 581,   -- 574
      .choose "left" (.lit 2),   -- 575
      .br (.ne (.var "left") (.lit 0)) 579,   -- 576
      .assign "ret" (.var "left"),   -- 577
      .jmp 580,   -- 578
      .choose "ret" (.lit 18446744073709551616),   -- 579
      .jmp 582,   -- 580
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 581
      .jmp 1217,   -- 582
      .br (.eq (.var "nr") (.sym "SYS_openat" 257)) 594,   -- 583
      .assign "p" (.var "a1"),   -- 584
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 592,   -- 585
      .choose "left" (.lit 2),   -- 586
      .br (.ne (.var "left") (.lit 0)) 590,   -- 587
      .assign "ret" (.var "left"),   -- 588
      .jmp 591,   -- 589
      .choose "ret" (.lit 18446744073709551616),   -- 590
      .jmp 593,   -- 591
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 592
      .jmp 1217,   -- 593
      .br (.eq (.var "nr") (.sym "SYS_close" 3)) 597,   -- 594
      .choose "ret" (.lit 18446744073709551616),   -- 595
      .jmp 1217,   -- 596
      .br (.eq (.var "nr") (.sym "SYS_lseek" 8)) 600,   -- 597
      .choose "ret" (.lit 18446744073709551616),   -- 598
      .jmp 1217,   -- 599
      .br (.eq (.var "nr") (.sym "SYS_fstat" 5)) 613,   -- 600
      .assign "q" (.var "a1"),   -- 601
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 611,   -- 602
      .choose "ret" (.lit 18446744073709551616),   -- 603
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 610,   -- 604
      .choose "left" (.lit 2),   -- 605
      .br (.ne (.var "left") (.lit 0)) 609,   -- 606
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 607
      .jmp 609,   -- 608
      .jmp 610,   -- 609
      .jmp 612,   -- 610
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 611
      .jmp 1217,   -- 612
      .br (.eq (.var "nr") (.sym "SYS_stat" 4)) 634,   -- 613
      .assign "p" (.var "a0"),   -- 614
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 632,   -- 615
      .choose "left" (.lit 2),   -- 616
      .br (.ne (.var "left") (.lit 0)) 620,   -- 617
      .assign "ret" (.var "left"),   -- 618
      .jmp 631,   -- 619
      .assign "q" (.var "a1"),   -- 620
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 630,   -- 621
      .choose "ret" (.lit 18446744073709551616),   -- 622
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 629,   -- 623
      .choose "left" (.lit 2),   -- 624
      .br (.ne (.var "left") (.lit 0)) 628,   -- 625
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 626
      .jmp 628,   -- 627
      .jmp 629,   -- 628
      .jmp 631,   -- 629
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 630
      .jmp 633,   -- 631
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 632
      .jmp 1217,   -- 633
      .br (.eq (.var "nr") (.sym "SYS_lstat" 6)) 655,   -- 634
      .assign "p" (.var "a0"),   -- 635
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 653,   -- 636
      .choose "left" (.lit 2),   -- 637
      .br (.ne (.var "left") (.lit 0)) 641,   -- 638
      .assign "ret" (.var "left"),   -- 639
      .jmp 652,   -- 640
      .assign "q" (.var "a1"),   -- 641
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 651,   -- 642
      .choose "ret" (.lit 18446744073709551616),   -- 643
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 650,   -- 644
      .choose "left" (.lit 2),   -- 645
      .br (.ne (.var "left") (.lit 0)) 649,   -- 646
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 647
      .jmp 649,   -- 648
      .jmp 650,   -- 649
      .jmp 652,   -- 650
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 651
      .jmp 654,   -- 652
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 653
      .jmp 1217,   -- 654
      .br (.eq (.var "nr") (.sym "SYS_newfstatat" 262)) 676,   -- 655
      .assign "p" (.var "a1"),   -- 656
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 674,   -- 657
      .choose "left" (.lit 2),   -- 658
      .br (.ne (.var "left") (.lit 0)) 662,   -- 659
      .assign "ret" (.var "left"),   -- 660
      .jmp 673,   -- 661
      .assign "q" (.var "a2"),   -- 662
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 672,   -- 663
      .choose "ret" (.lit 18446744073709551616),   -- 664
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 671,   -- 665
      .choose "left" (.lit 2),   -- 666
      .br (.ne (.var "left") (.lit 0)) 670,   -- 667
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 668
      .jmp 670,   -- 669
      .jmp 671,   -- 670
      .jmp 673,   -- 671
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 672
      .jmp 675,   -- 673
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 674
      .jmp 1217,   -- 675
      .br (.eq (.var "nr") (.sym "SYS_getdents64" 217)) 684,   -- 676
      .assign "p" (.var "a1"),   -- 677
      .assign "n" (.var "a2"),   -- 678
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 682,   -- 679
      .choose "ret" (.lit 18446744073709551616),   -- 680
      .jmp 683,   -- 681
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 682
      .jmp 1217,   -- 683
      .br (.eq (.var "nr") (.sym "SYS_dup" 32)) 687,   -- 684
      .choose "ret" (.lit 18446744073709551616),   -- 685
      .jmp 1217,   -- 686
      .br (.eq (.var "nr") (.sym "SYS_dup2" 33)) 690,   -- 687
      .choose "ret" (.lit 18446744073709551616),   -- 688
      .jmp 1217,   -- 689
      .br (.eq (.var "nr") (.sym "SYS_dup3" 292)) 693,   -- 690
      .choose "ret" (.lit 18446744073709551616),   -- 691
      .jmp 1217,   -- 692
      .br (.eq (.var "nr") (.sym "SYS_fcntl" 72)) 696,   -- 693
      .choose "ret" (.lit 18446744073709551616),   -- 694
      .jmp 1217,   -- 695
      .br (.eq (.var "nr") (.sym "SYS_access" 21)) 707,   -- 696
      .assign "p" (.var "a0"),   -- 697
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 705,   -- 698
      .choose "left" (.lit 2),   -- 699
      .br (.ne (.var "left") (.lit 0)) 703,   -- 700
      .assign "ret" (.var "left"),   -- 701
      .jmp 704,   -- 702
      .choose "ret" (.lit 18446744073709551616),   -- 703
      .jmp 706,   -- 704
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 705
      .jmp 1217,   -- 706
      .br (.eq (.var "nr") (.sym "SYS_faccessat" 269)) 718,   -- 707
      .assign "p" (.var "a1"),   -- 708
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 716,   -- 709
      .choose "left" (.lit 2),   -- 710
      .br (.ne (.var "left") (.lit 0)) 714,   -- 711
      .assign "ret" (.var "left"),   -- 712
      .jmp 715,   -- 713
      .choose "ret" (.lit 18446744073709551616),   -- 714
      .jmp 717,   -- 715
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 716
      .jmp 1217,   -- 717
      .br (.eq (.var "nr") (.sym "SYS_getcwd" 79)) 738,   -- 718
      .assign "q" (.var "a0"),   -- 719
      .assign "n" (.var "a1"),   -- 720
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 724,   -- 721
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 722
      .jmp 724,   -- 723
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 736,   -- 724
      .choose "left" (.lit 2),   -- 725
      .choose "len" (.add (.var "n") (.lit 1)),   -- 726
      .br (.ne (.var "left") (.lit 0)) 730,   -- 727
      .assign "ret" (.var "left"),   -- 728
      .jmp 735,   -- 729
      .choose "left" (.lit 2),   -- 730
      .br (.ne (.var "left") (.lit 0)) 734,   -- 731
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 732
      .jmp 735,   -- 733
      .assign "ret" (.var "len"),   -- 734
      .jmp 737,   -- 735
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 736
      .jmp 1217,   -- 737
      .br (.eq (.var "nr") (.sym "SYS_chdir" 80)) 749,   -- 738
      .assign "p" (.var "a0"),   -- 739
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 747,   -- 740
      .choose "left" (.lit 2),   -- 741
      .br (.ne (.var "left") (.lit 0)) 745,   -- 742
      .assign "ret" (.var "left"),   -- 743
      .jmp 746,   -- 744
      .choose "ret" (.lit 18446744073709551616),   -- 745
      .jmp 748,   -- 746
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 747
      .jmp 1217,   -- 748
      .br (.eq (.var "nr") (.sym "SYS_readlinkat" 267)) 782,   -- 749
      .assign "q" (.var "a2"),   -- 750
      .assign "n" (.mod (.var "a3") (.sym "INT_ARG_SPAN" 4294967296)),   -- 751
      .br (.or (.eq (.var "n") (.lit 0)) (.lt (.sym "INT_ARG_MAX" 2147483647) (.var "n"))) 755,   -- 752
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 753
      .jmp 781,   -- 754
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 758,   -- 755
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 756
      .jmp 758,   -- 757
      .assign "p" (.var "a1"),   -- 758
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 780,   -- 759
      .choose "left" (.lit 2),   -- 760
      .br (.ne (.var "left") (.lit 0)) 764,   -- 761
      .assign "ret" (.var "left"),   -- 762
      .jmp 779,   -- 763
      .choose "len" (.lit 18446744073709551616),   -- 764
      .br (.lt (.var "len") (.sym "ERR_FIRST" 18446744073709547521)) 778,   -- 765
      .br (.lt (.var "n") (.var "len")) 769,   -- 766
      .assign "len" (.var "n"),   -- 767
      .jmp 769,   -- 768
      .br (.and (.lt (.var "len") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "len")) (.lit 1)))) 776,   -- 769
      .choose "left" (.lit 2),   -- 770
      .br (.ne (.var "left") (.lit 0)) 774,   -- 771
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 772
      .jmp 775,   -- 773
      .assign "ret" (.var "len"),   -- 774
      .jmp 777,   -- 775
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 776
      .jmp 779,   -- 777
      .assign "ret" (.var "len"),   -- 778
      .jmp 781,   -- 779
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 780
      .jmp 1217,   -- 781
      .br (.eq (.var "nr") (.sym "SYS_readlink" 89)) 815,   -- 782
      .assign "q" (.var "a1"),   -- 783
      .assign "n" (.mod (.var "a2") (.sym "INT_ARG_SPAN" 4294967296)),   -- 784
      .br (.or (.eq (.var "n") (.lit 0)) (.lt (.sym "INT_ARG_MAX" 2147483647) (.var "n"))) 788,   -- 785
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 786
      .jmp 814,   -- 787
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 791,   -- 788
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 789
      .jmp 791,   -- 790
      .assign "p" (.var "a0"),   -- 791
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 813,   -- 792
      .choose "left" (.lit 2),   -- 793
      .br (.ne (.var "left") (.lit 0)) 797,   -- 794
      .assign "ret" (.var "left"),   -- 795
      .jmp 812,   -- 796
      .choose "len" (.lit 18446744073709551616),   -- 797
      .br (.lt (.var "len") (.sym "ERR_FIRST" 18446744073709547521)) 811,   -- 798
      .br (.lt (.var "n") (.var "len")) 802,   -- 799
      .assign "len" (.var "n"),   -- 800
      .jmp 802,   -- 801
      .br (.and (.lt (.var "len") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "len")) (.lit 1)))) 809,   -- 802
      .choose "left" (.lit 2),   -- 803
      .br (.ne (.var "left") (.lit 0)) 807,   -- 804
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 805
      .jmp 808,   -- 806
      .assign "ret" (.var "len"),   -- 807
      .jmp 810,   -- 808
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 809
      .jmp 812,   -- 810
      .assign "ret" (.var "len"),   -- 811
      .jmp 814,   -- 812
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 813
      .jmp 1217,   -- 814
      .br (.eq (.var "nr") (.sym "SYS_pipe2" 293)) 828,   -- 815
      .assign "q" (.var "a0"),   -- 816
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 826,   -- 817
      .choose "ret" (.lit 18446744073709551616),   -- 818
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 825,   -- 819
      .choose "left" (.lit 2),   -- 820
      .br (.ne (.var "left") (.lit 0)) 824,   -- 821
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 822
      .jmp 824,   -- 823
      .jmp 825,   -- 824
      .jmp 827,   -- 825
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 826
      .jmp 1217,   -- 827
      .br (.eq (.var "nr") (.sym "SYS_pipe" 22)) 841,   -- 828
      .assign "q" (.var "a0"),   -- 829
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 839,   -- 830
      .choose "ret" (.lit 18446744073709551616),   -- 831
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 838,   -- 832
      .choose "left" (.lit 2),   -- 833
      .br (.ne (.var "left") (.lit 0)) 837,   -- 834
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 835
      .jmp 837,   -- 836
      .jmp 838,   -- 837
      .jmp 840,   -- 838
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 839
      .jmp 1217,   -- 840
      .br (.eq (.var "nr") (.sym "SYS_poll" 7)) 849,   -- 841
      .assign "p" (.var "a0"),   -- 842
      .assign "n" (.mul (.var "a1") (.lit 8)),   -- 843
      .br (.and (.lt (.var "a1") (.add (.sym "POLL_MAX_FDS" 1024) (.lit 1))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 847,   -- 844
      .choose "ret" (.lit 18446744073709551616),   -- 845
      .jmp 848,   -- 846
      .choose "ret" (.lit 18446744073709551616),   -- 847
      .jmp 1217,   -- 848
      .br (.eq (.var "nr") (.sym "SYS_setpgid" 109)) 852,   -- 849
      .choose "ret" (.lit 18446744073709551616),   -- 850
      .jmp 1217,   -- 851
      .br (.eq (.var "nr") (.sym "SYS_getpgid" 121)) 855,   -- 852
      .choose "ret" (.lit 18446744073709551616),   -- 853
      .jmp 1217,   -- 854
      .br (.eq (.var "nr") (.sym "SYS_getpgrp" 111)) 858,   -- 855
      .choose "ret" (.lit 18446744073709551616),   -- 856
      .jmp 1217,   -- 857
      .br (.eq (.var "nr") (.sym "SYS_setsid" 112)) 861,   -- 858
      .choose "ret" (.lit 18446744073709551616),   -- 859
      .jmp 1217,   -- 860
      .br (.eq (.var "nr") (.sym "SYS_getsid" 124)) 864,   -- 861
      .choose "ret" (.lit 18446744073709551616),   -- 862
      .jmp 1217,   -- 863
      .br (.eq (.var "nr") (.sym "SYS_pause" 34)) 867,   -- 864
      .choose "ret" (.lit 18446744073709551616),   -- 865
      .jmp 1217,   -- 866
      .br (.eq (.var "nr") (.sym "SYS_rt_sigsuspend" 130)) 878,   -- 867
      .assign "p" (.var "a0"),   -- 868
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 876,   -- 869
      .choose "left" (.lit 2),   -- 870
      .br (.ne (.var "left") (.lit 0)) 874,   -- 871
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 872
      .jmp 875,   -- 873
      .choose "ret" (.lit 18446744073709551616),   -- 874
      .jmp 877,   -- 875
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 876
      .jmp 1217,   -- 877
      .br (.or (.eq (.var "nr") (.sym "SYS_select" 23)) (.eq (.var "nr") (.sym "SYS_pselect6" 270))) 1032,   -- 878
      .assign "ok" (.lit 1),   -- 879
      .assign "t0" (.lit 0),   -- 880
      .assign "t1" (.lit 0),   -- 881
      .assign "m" (.lit 0),   -- 882
      .assign "v" (.lit 0),   -- 883
      .assign "c" (.lit 0),   -- 884
      .br (.eq (.var "nr") (.sym "SYS_pselect6" 270)) 910,   -- 885
      .assign "p" (.var "a5"),   -- 886
      .br (.ne (.var "p") (.lit 0)) 909,   -- 887
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 906,   -- 888
      .assign "q" (.var "p"),   -- 889
      .choose "left" (.lit 2),   -- 890
      .choose "w" (.lit 18446744073709551616),   -- 891
      .br (.ne (.var "left") (.lit 0)) 896,   -- 892
      .assign "ok" (.lit 0),   -- 893
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 894
      .jmp 905,   -- 895
      .assign "v" (.var "w"),   -- 896
      .assign "q" (.add (.var "p") (.lit 8)),   -- 897
      .choose "left" (.lit 2),   -- 898
      .choose "w" (.lit 18446744073709551616),   -- 899
      .br (.ne (.var "left") (.lit 0)) 904,   -- 900
      .assign "ok" (.lit 0),   -- 901
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 902
      .jmp 905,   -- 903
      .assign "c" (.var "w"),   -- 904
      .jmp 908,   -- 905
      .assign "ok" (.lit 0),   -- 906
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 907
      .jmp 909,   -- 908
      .jmp 910,   -- 909
      .br (.eq (.var "ok") (.lit 1)) 935,   -- 910
      .assign "p" (.var "a4"),   -- 911
      .br (.ne (.var "p") (.lit 0)) 934,   -- 912
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 931,   -- 913
      .assign "q" (.var "p"),   -- 914
      .choose "left" (.lit 2),   -- 915
      .choose "w" (.lit 18446744073709551616),   -- 916
      .br (.ne (.var "left") (.lit 0)) 921,   -- 917
      .assign "ok" (.lit 0),   -- 918
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 919
      .jmp 930,   -- 920
      .assign "t0" (.var "w"),   -- 921
      .assign "q" (.add (.var "p") (.lit 8)),   -- 922
      .choose "left" (.lit 2),   -- 923
      .choose "w" (.lit 18446744073709551616),   -- 924
      .br (.ne (.var "left") (.lit 0)) 929,   -- 925
      .assign "ok" (.lit 0),   -- 926
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 927
      .jmp 930,   -- 928
      .assign "t1" (.var "w"),   -- 929
      .jmp 933,   -- 930
      .assign "ok" (.lit 0),   -- 931
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 932
      .jmp 934,   -- 933
      .jmp 935,   -- 934
      .br (.eq (.var "ok") (.lit 1)) 956,   -- 935
      .br (.ne (.var "v") (.lit 0)) 955,   -- 936
      .br (.ne (.var "c") (.sym "SIGSET_LEN" 8)) 941,   -- 937
      .assign "ok" (.lit 0),   -- 938
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 939
      .jmp 954,   -- 940
      .assign "p" (.var "v"),   -- 941
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 952,   -- 942
      .assign "q" (.var "p"),   -- 943
      .choose "left" (.lit 2),   -- 944
      .choose "w" (.lit 18446744073709551616),   -- 945
      .br (.ne (.var "left") (.lit 0)) 950,   -- 946
      .assign "ok" (.lit 0),   -- 947
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 948
      .jmp 951,   -- 949
      .assign "m" (.var "w"),   -- 950
      .jmp 954,   -- 951
      .assign "ok" (.lit 0),   -- 952
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 953
      .jmp 955,   -- 954
      .jmp 956,   -- 955
      .br (.eq (.var "ok") (.lit 1)) 1031,   -- 956
      .choose "n" (.add (.sym "SEL_SET_BYTES" 128) (.lit 1)),   -- 957
      .br (.eq (.var "ok") (.lit 1)) 972,   -- 958
      .assign "p" (.var "a1"),   -- 959
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 971,   -- 960
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 968,   -- 961
      .choose "left" (.lit 2),   -- 962
      .br (.ne (.var "left") (.lit 0)) 967,   -- 963
      .assign "ok" (.lit 0),   -- 964
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 965
      .jmp 967,   -- 966
      .jmp 970,   -- 967
      .assign "ok" (.lit 0),   -- 968
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 969
      .jmp 971,   -- 970
      .jmp 972,   -- 971
      .br (.eq (.var "ok") (.lit 1)) 986,   -- 972
      .assign "p" (.var "a2"),   -- 973
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 985,   -- 974
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 982,   -- 975
      .choose "left" (.lit 2),   -- 976
      .br (.ne (.var "left") (.lit 0)) 981,   -- 977
      .assign "ok" (.lit 0),   -- 978
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 979
      .jmp 981,   -- 980
      .jmp 984,   -- 981
      .assign "ok" (.lit 0),   -- 982
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 983
      .jmp 985,   -- 984
      .jmp 986,   -- 985
      .br (.eq (.var "ok") (.lit 1)) 1000,   -- 986
      .assign "p" (.var "a3"),   -- 987
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 999,   -- 988
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 996,   -- 989
      .choose "left" (.lit 2),   -- 990
      .br (.ne (.var "left") (.lit 0)) 995,   -- 991
      .assign "ok" (.lit 0),   -- 992
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 993
      .jmp 995,   -- 994
      .jmp 998,   -- 995
      .assign "ok" (.lit 0),   -- 996
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 997
      .jmp 999,   -- 998
      .jmp 1000,   -- 999
      .br (.eq (.var "ok") (.lit 1)) 1030,   -- 1000
      .choose "ret" (.lit 18446744073709551616),   -- 1001
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1025,   -- 1002
      .assign "p" (.var "a1"),   -- 1003
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 1010,   -- 1004
      .choose "left" (.lit 2),   -- 1005
      .br (.ne (.var "left") (.lit 0)) 1009,   -- 1006
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1007
      .jmp 1009,   -- 1008
      .jmp 1010,   -- 1009
      .assign "p" (.var "a2"),   -- 1010
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 1017,   -- 1011
      .choose "left" (.lit 2),   -- 1012
      .br (.ne (.var "left") (.lit 0)) 1016,   -- 1013
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1014
      .jmp 1016,   -- 1015
      .jmp 1017,   -- 1016
      .assign "p" (.var "a3"),   -- 1017
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 1024,   -- 1018
      .choose "left" (.lit 2),   -- 1019
      .br (.ne (.var "left") (.lit 0)) 1023,   -- 1020
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1021
      .jmp 1023,   -- 1022
      .jmp 1024,   -- 1023
      .jmp 1025,   -- 1024
      .assign "q" (.var "a4"),   -- 1025
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 1029,   -- 1026
      .choose "left" (.lit 2),   -- 1027
      .jmp 1029,   -- 1028
      .jmp 1030,   -- 1029
      .jmp 1031,   -- 1030
      .jmp 1217,   -- 1031
      .br (.eq (.var "nr") (.sym "SYS_ppoll" 271)) 1097,   -- 1032
      .assign "ok" (.lit 1),   -- 1033
      .assign "t0" (.lit 0),   -- 1034
      .assign "t1" (.lit 0),   -- 1035
      .assign "m" (.lit 0),   -- 1036
      .assign "v" (.lit 0),   -- 1037
      .assign "c" (.lit 0),   -- 1038
      .assign "p" (.var "a2"),   -- 1039
      .br (.ne (.var "p") (.lit 0)) 1062,   -- 1040
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 1059,   -- 1041
      .assign "q" (.var "p"),   -- 1042
      .choose "left" (.lit 2),   -- 1043
      .choose "w" (.lit 18446744073709551616),   -- 1044
      .br (.ne (.var "left") (.lit 0)) 1049,   -- 1045
      .assign "ok" (.lit 0),   -- 1046
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1047
      .jmp 1058,   -- 1048
      .assign "t0" (.var "w"),   -- 1049
      .assign "q" (.add (.var "p") (.lit 8)),   -- 1050
      .choose "left" (.lit 2),   -- 1051
      .choose "w" (.lit 18446744073709551616),   -- 1052
      .br (.ne (.var "left") (.lit 0)) 1057,   -- 1053
      .assign "ok" (.lit 0),   -- 1054
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1055
      .jmp 1058,   -- 1056
      .assign "t1" (.var "w"),   -- 1057
      .jmp 1061,   -- 1058
      .assign "ok" (.lit 0),   -- 1059
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1060
      .jmp 1062,   -- 1061
      .br (.eq (.var "ok") (.lit 1)) 1084,   -- 1062
      .assign "v" (.var "a3"),   -- 1063
      .br (.ne (.var "v") (.lit 0)) 1083,   -- 1064
      .br (.ne (.var "a4") (.sym "SIGSET_LEN" 8)) 1069,   -- 1065
      .assign "ok" (.lit 0),   -- 1066
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1067
      .jmp 1082,   -- 1068
      .assign "p" (.var "v"),   -- 1069
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 1080,   -- 1070
      .assign "q" (.var "p"),   -- 1071
      .choose "left" (.lit 2),   -- 1072
      .choose "w" (.lit 18446744073709551616),   -- 1073
      .br (.ne (.var "left") (.lit 0)) 1078,   -- 1074
      .assign "ok" (.lit 0),   -- 1075
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1076
      .jmp 1079,   -- 1077
      .assign "m" (.var "w"),   -- 1078
      .jmp 1082,   -- 1079
      .assign "ok" (.lit 0),   -- 1080
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1081
      .jmp 1083,   -- 1082
      .jmp 1084,   -- 1083
      .br (.eq (.var "ok") (.lit 1)) 1096,   -- 1084
      .assign "p" (.var "a0"),   -- 1085
      .assign "n" (.mul (.var "a1") (.lit 8)),   -- 1086
      .br (.and (.lt (.var "a1") (.add (.sym "POLL_MAX_FDS" 1024) (.lit 1))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 1094,   -- 1087
      .choose "ret" (.lit 18446744073709551616),   -- 1088
      .assign "q" (.var "a2"),   -- 1089
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 1093,   -- 1090
      .choose "left" (.lit 2),   -- 1091
      .jmp 1093,   -- 1092
      .jmp 1095,   -- 1093
      .choose "ret" (.lit 18446744073709551616),   -- 1094
      .jmp 1096,   -- 1095
      .jmp 1217,   -- 1096
      .br (.eq (.var "nr") (.sym "SYS_sched_getaffinity" 204)) 1114,   -- 1097
      .assign "q" (.var "a2"),   -- 1098
      .choose "ret" (.lit 18446744073709551616),   -- 1099
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1113,   -- 1100
      .assign "n" (.var "ret"),   -- 1101
      .br (.lt (.sym "CPUMASK_LEN" 32) (.var "n")) 1105,   -- 1102
      .assign "n" (.sym "CPUMASK_LEN" 32),   -- 1103
      .jmp 1105,   -- 1104
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1111,   -- 1105
      .choose "left" (.lit 2),   -- 1106
      .br (.ne (.var "left") (.lit 0)) 1110,   -- 1107
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1108
      .jmp 1110,   -- 1109
      .jmp 1112,   -- 1110
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1111
      .jmp 1113,   -- 1112
      .jmp 1217,   -- 1113
      .br (.eq (.var "nr") (.sym "SYS_getrandom" 318)) 1117,   -- 1114
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1115
      .jmp 1217,   -- 1116
      .br (.eq (.var "nr") (.sym "SYS_eventfd2" 290)) 1120,   -- 1117
      .choose "ret" (.lit 18446744073709551616),   -- 1118
      .jmp 1217,   -- 1119
      .br (.eq (.var "nr") (.sym "SYS_epoll_create1" 291)) 1123,   -- 1120
      .choose "ret" (.lit 18446744073709551616),   -- 1121
      .jmp 1217,   -- 1122
      .br (.eq (.var "nr") (.sym "SYS_epoll_ctl" 233)) 1137,   -- 1123
      .assign "p" (.var "a3"),   -- 1124
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EPOLL_EVENT_LEN" 12)) (.lit 1)))) 1135,   -- 1125
      .assign "left" (.lit 0),   -- 1126
      .br (.ne (.var "p") (.lit 0)) 1130,   -- 1127
      .choose "left" (.lit 2),   -- 1128
      .jmp 1130,   -- 1129
      .br (.ne (.var "left") (.lit 0)) 1133,   -- 1130
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1131
      .jmp 1134,   -- 1132
      .choose "ret" (.lit 18446744073709551616),   -- 1133
      .jmp 1136,   -- 1134
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1135
      .jmp 1217,   -- 1136
      .br (.or (.eq (.var "nr") (.sym "SYS_epoll_wait" 232)) (.eq (.var "nr") (.sym "SYS_epoll_pwait" 281))) 1179,   -- 1137
      .assign "ok" (.lit 1),   -- 1138
      .assign "t0" (.lit 0),   -- 1139
      .assign "t1" (.lit 0),   -- 1140
      .assign "m" (.lit 0),   -- 1141
      .assign "v" (.lit 0),   -- 1142
      .assign "c" (.lit 0),   -- 1143
      .br (.eq (.var "nr") (.sym "SYS_epoll_pwait" 281)) 1166,   -- 1144
      .assign "v" (.var "a4"),   -- 1145
      .br (.ne (.var "v") (.lit 0)) 1165,   -- 1146
      .br (.ne (.var "a5") (.sym "SIGSET_LEN" 8)) 1151,   -- 1147
      .assign "ok" (.lit 0),   -- 1148
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1149
      .jmp 1164,   -- 1150
      .assign "p" (.var "v"),   -- 1151
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 1162,   -- 1152
      .assign "q" (.var "p"),   -- 1153
      .choose "left" (.lit 2),   -- 1154
      .choose "w" (.lit 18446744073709551616),   -- 1155
      .br (.ne (.var "left") (.lit 0)) 1160,   -- 1156
      .assign "ok" (.lit 0),   -- 1157
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1158
      .jmp 1161,   -- 1159
      .assign "m" (.var "w"),   -- 1160
      .jmp 1164,   -- 1161
      .assign "ok" (.lit 0),   -- 1162
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1163
      .jmp 1165,   -- 1164
      .jmp 1166,   -- 1165
      .br (.eq (.var "ok") (.lit 1)) 1178,   -- 1166
      .assign "p" (.var "a1"),   -- 1167
      .assign "c" (.var "a2"),   -- 1168
      .br (.lt (.sym "EPOLL_WATCH_MAX" 64) (.var "c")) 1172,   -- 1169
      .assign "c" (.sym "EPOLL_WATCH_MAX" 64),   -- 1170
      .jmp 1172,   -- 1171
      .assign "n" (.mul (.var "c") (.sym "EPOLL_EVENT_LEN" 12)),   -- 1172
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1176,   -- 1173
      .choose "ret" (.lit 18446744073709551616),   -- 1174
      .jmp 1177,   -- 1175
      .choose "ret" (.lit 18446744073709551616),   -- 1176
      .jmp 1178,   -- 1177
      .jmp 1217,   -- 1178
      .br (.eq (.var "nr") (.sym "SYS_wait4" 61)) 1202,   -- 1179
      .assign "p" (.var "a1"),   -- 1180
      .assign "q" (.var "a3"),   -- 1181
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 1200,   -- 1182
      .choose "ret" (.lit 18446744073709551616),   -- 1183
      .br (.and (.ne (.var "p") (.lit 0)) (.and (.ne (.var "ret") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)))) 1190,   -- 1184
      .choose "left" (.lit 2),   -- 1185
      .br (.ne (.var "left") (.lit 0)) 1189,   -- 1186
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1187
      .jmp 1189,   -- 1188
      .jmp 1190,   -- 1189
      .br (.and (.ne (.var "ret") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 1199,   -- 1190
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RUSAGE_LEN" 144)) (.lit 1))) 1197,   -- 1191
      .choose "left" (.lit 2),   -- 1192
      .br (.ne (.var "left") (.lit 0)) 1196,   -- 1193
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1194
      .jmp 1196,   -- 1195
      .jmp 1198,   -- 1196
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1197
      .jmp 1199,   -- 1198
      .jmp 1201,   -- 1199
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1200
      .jmp 1217,   -- 1201
      .br (.eq (.var "nr") (.sym "SYS_getrusage" 98)) 1215,   -- 1202
      .assign "q" (.var "a1"),   -- 1203
      .choose "ret" (.lit 18446744073709551616),   -- 1204
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1214,   -- 1205
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RUSAGE_LEN" 144)) (.lit 1))) 1212,   -- 1206
      .choose "left" (.lit 2),   -- 1207
      .br (.ne (.var "left") (.lit 0)) 1211,   -- 1208
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1209
      .jmp 1211,   -- 1210
      .jmp 1213,   -- 1211
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1212
      .jmp 1214,   -- 1213
      .jmp 1217,   -- 1214
      .prim "sys_enosys",   -- 1215
      .assign "ret" (.sym "ERR(ENOSYS)" 18446744073709551578),   -- 1216
      .jmp 0   -- 1217
    ] := by
  decide

/-! ## The sites

The pcs of the calls that touch user memory, or hand a checked range
to the file layer: each the `choose` its call body compiles to, and
the calls that keep a pointer for a later use (set_tid_address,
clone's ctid, futex's word). -/

def sitePath : Nat := 121          -- left = exec_path(p)
def siteArgWord : Nat := 129       -- left = copy_in_word(v + 8 * i, &w); its word is 113
def siteArg : Nat := 139           -- left = exec_arg(i, w)
def siteEnvWord : Nat := 154      -- left = copy_in_word(e + 8 * j, &w); its word is 138
def siteEnv : Nat := 164          -- left = exec_env(j, w)
def siteWaitStatus : Nat := 187   -- left = copy_out_word(p, st)
def siteSigactionIn : Nat := 241  -- left = copy_in_scratch(p, SIGACTION_LEN)
def siteSigactionOut : Nat := 248 -- left = copy_out_scratch(q, SIGACTION_LEN)
def siteSigmaskIn : Nat := 262    -- left = copy_in_scratch(p, SIGSET_LEN)
def siteSigmaskOut : Nat := 269   -- left = copy_out_scratch(q, SIGSET_LEN)
def siteRlimitIn : Nat := 283     -- left = copy_in_scratch(p, RLIMIT_LEN)
def siteRlimitOut : Nat := 290    -- left = copy_out_scratch(q, RLIMIT_LEN)
def siteClock : Nat := 303        -- left = copy_out_scratch(q, TIMESPEC_LEN)
def siteSleep : Nat := 314        -- left = copy_in_scratch(p, TIMESPEC_LEN)
def siteUname : Nat := 327        -- left = copy_out_scratch(q, UTS_LEN)
def siteRandom : Nat := 346       -- left = copy_out_random(p + i, k)
def siteGetFs : Nat := 367        -- left = copy_out_scratch(q, 8)
def siteTidAddress : Nat := 382   -- ret = sys_set_tid_address(p): the pointer kept for exit's write
def siteAltstackIn : Nat := 441   -- left = copy_in_scratch(p, STACK_T_LEN)
def siteAltstackOut : Nat := 448  -- left = copy_out_scratch(q, STACK_T_LEN)
def siteSigreturnUc : Nat := 459  -- left = copy_in_scratch(p, SIGFRAME_UC_LEN)
def siteSigreturnFp : Nat := 467  -- left = copy_in_fpu(w)
def siteCloneCtid : Nat := 216    -- ret = sys_clone(a0, a1, a2, a3, a4): q kept by the child for its exit's clear
def siteCloneTid : Nat := 218     -- left = clone_settid(p, ret)
def siteClockSleep : Nat := 510   -- left = copy_in_scratch(p, TIMESPEC_LEN), clock_nanosleep's
def siteFutexIn : Nat := 488      -- left = copy_in_scratch(p, TIMESPEC_LEN), the timeout
def siteFutex : Nat := 493        -- ret = sys_futex(w, ...): the word read under the sleepq lock
def siteWrite : Nat := 12         -- ret = sys_write(a0, p, n): the range handed to the file layer
def siteIovBase : Nat := 27       -- left = copy_in_word(v + 16 * j, &w), writev's; its word is 28
def siteIovLen : Nat := 34        -- left = copy_in_word(v + 16 * j + 8, &w); its word is 35
def siteWritevBuf : Nat := 42     -- ret = sys_write(a0, p, n), one iovec's range
def siteGIovBase : Nat := 67      -- left = copy_in_word(v + 16 * j, &w), a record file's writev; its word is 68
def siteGIovLen : Nat := 74       -- left = copy_in_word(v + 16 * j + 8, &w); its word is 75
def siteGatherIn : Nat := 90      -- left = vfs_copy_in_chunk(p + i, k), one chunk of an iovec gathered
def siteRead : Nat := 522         -- ret = sys_read(a0, p, n)
def siteRIovBase : Nat := 535     -- left = copy_in_word(v + 16 * j, &w), readv's; its word is 465
def siteRIovLen : Nat := 542      -- left = copy_in_word(v + 16 * j + 8, &w); its word is 472
def siteReadvBuf : Nat := 550     -- ret = sys_read(a0, p, n), one iovec's range
def sitePathOpen : Nat := 575     -- left = vfs_path_in(p), open's
def sitePathOpenat : Nat := 586   -- left = vfs_path_in(p), openat's
def siteFstatOut : Nat := 605     -- left = copy_out_scratch(q, STAT_LEN), fstat's
def sitePathStat : Nat := 616     -- left = vfs_path_in(p), stat's
def siteStatOut : Nat := 624      -- left = copy_out_scratch(q, STAT_LEN), stat's
def sitePathLstat : Nat := 637    -- left = vfs_path_in(p), lstat's
def siteLstatOut : Nat := 645     -- left = copy_out_scratch(q, STAT_LEN), lstat's
def sitePathFstatat : Nat := 658  -- left = vfs_path_in(p), newfstatat's
def siteFstatatOut : Nat := 666   -- left = copy_out_scratch(q, STAT_LEN), newfstatat's
def siteGetdents : Nat := 680     -- ret = sys_getdents64(a0, p, n)
def sitePathAccess : Nat := 699   -- left = vfs_path_in(p), access's
def sitePathFaccessat : Nat := 710-- left = vfs_path_in(p), faccessat's
def siteGetcwdOut : Nat := 730    -- left = copy_out_scratch(q, len), getcwd's: len is at most n
def sitePathChdir : Nat := 741    -- left = vfs_path_in(p), chdir's
def sitePathReadlinkat : Nat := 760 -- left = vfs_path_in(p), readlinkat's
def sitePathReadlink : Nat := 793 -- left = vfs_path_in(p), readlink's
def siteReadlinkatOut : Nat := 770 -- left = copy_out_scratch(q, len), readlinkat's: len ≤ n ≤ SCRATCH_LEN
def siteReadlinkOut : Nat := 803  -- left = copy_out_scratch(q, len), readlink's
def sitePipe2Out : Nat := 820     -- left = copy_out_scratch(q, 8), pipe2's
def sitePipeOut : Nat := 833      -- left = copy_out_scratch(q, 8), pipe's
def siteIoctlIn : Nat := 406      -- left = copy_in_scratch(p, n), ioctl's structure
def siteIoctlOut : Nat := 412     -- left = copy_out_scratch(p, n)
def sitePoll : Nat := 845         -- ret = sys_poll(p, a1, a2): the pollfds handed to the scan
def siteSigsuspendIn : Nat := 870 -- left = copy_in_scratch(p, SIGSET_LEN), rt_sigsuspend's set
def siteSelPairA : Nat := 890 -- left = copy_in_word(q, &w), pselect6's set address
def siteSelPairB : Nat := 898 -- left = copy_in_word(q, &w), pselect6's set size
def siteSelTimeA : Nat := 915 -- left = copy_in_word(q, &w), select's timeout, first word
def siteSelTimeB : Nat := 923 -- left = copy_in_word(q, &w), its second
def siteSelMask : Nat := 944 -- left = copy_in_word(q, &w), pselect6's set, at the address read
def siteSelIn0 : Nat := 962 -- left = copy_in_scratch(p, n), select's read set
def siteSelIn1 : Nat := 976 -- left = copy_in_scratch(p, n), its write set
def siteSelIn2 : Nat := 990 -- left = copy_in_scratch(p, n), its exception set
def siteSelOut0 : Nat := 1005 -- left = copy_out_scratch(p, n), the read set back
def siteSelOut1 : Nat := 1012 -- left = copy_out_scratch(p, n), the write set back
def siteSelOut2 : Nat := 1019 -- left = copy_out_scratch(p, n), the exception set back
def siteSelTimeOut : Nat := 1027 -- left = copy_out_scratch(q, TIMESPEC_LEN), the time left
def sitePpTimeA : Nat := 1043 -- left = copy_in_word(q, &w), ppoll's timeout, first word
def sitePpTimeB : Nat := 1051 -- left = copy_in_word(q, &w), its second
def sitePpMask : Nat := 1072 -- left = copy_in_word(q, &w), ppoll's set
def sitePpoll : Nat := 1088-- ret = sys_ppoll(p, a1, ...): ppoll's pollfds handed to the scan
def sitePpTimeOut : Nat := 1091-- left = copy_out_scratch(q, TIMESPEC_LEN), the time left
def siteAffinity : Nat := 1106 -- left = copy_out_scratch(q, n), sched_getaffinity's mask
def siteEpCtlIn : Nat := 1128 -- left = copy_in_scratch(p, EPOLL_EVENT_LEN), epoll_ctl's event
def siteEpMask : Nat := 1154 -- left = copy_in_word(q, &w), epoll_pwait's set
def siteWaitRuStatus : Nat := 1185 -- left = copy_out_word(p, st), wait4's with a rusage
def siteWaitRu : Nat := 1192 -- left = copy_out_scratch(q, RUSAGE_LEN), wait4's rusage
def siteGetrusage : Nat := 1207 -- left = copy_out_scratch(q, RUSAGE_LEN), getrusage's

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
    prog[siteEpMask]? = some (.choose "left" (.lit 2)) ∧
    prog[siteGIovBase]? = some (.choose "left" (.lit 2)) ∧
    prog[siteGIovLen]? = some (.choose "left" (.lit 2)) ∧
    prog[siteGatherIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteWaitRuStatus]? = some (.choose "left" (.lit 2)) ∧
    prog[siteWaitRu]? = some (.choose "left" (.lit 2)) ∧
    prog[siteGetrusage]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

local notation "T" => (140737488355328 : Nat)

/-- Inside execve after its three pointers passed the check (the
pointers are not written again there). -/
def execRange (pc : Nat) : Prop := 120 ≤ pc ∧ pc ≤ 179
/-- Inside wait4 after the status pointer passed the check. -/
def waitRange (pc : Nat) : Prop := 185 ≤ pc ∧ pc ≤ 186

/-- A CPU at a site holds that site's checked range; a CPU inside a
checked block still holds the block's pointers as checked, and inside
getrandom's chunk loop the loop's bookkeeping: `i ≤ n` throughout,
`i + k ≤ n` once the chunk is cut (and `SYS_WRITE_MAX < k` at the
instruction that caps it), `k ≤ SYS_WRITE_MAX` once it is capped. The
blocks are named by pc (prog_eq): write's, read's and getdents64's
range call straight after its check; writev's and readv's vectors
(20..108 and 530..562, with `j < c` from the loop's test to its
increment, 27..48 and 67..98 in writev's two loops) and each iovec's
range call after its check; a record file's gather (82..95): each
iovec's range checked, `tot + n ≤ RECORD_MAX` from its check, and
the chunk loop's bookkeeping as getrandom's, so the chunk copied in
is inside the iovec and the append at `tot + i` of `k` bytes inside
the stage (92: `tot + i + k ≤ RECORD_MAX`); getrandom's
chunk loop (339..350); execve's block; wait4's status; the in-and-out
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
(878..1096): each pair of words inside its checked sixteen bytes
(889..898, 914..923, 1042..1051) with `q` the word's address at each
site, a signal set's word straight after its check (943, 1071),
`n ≤ SEL_SET_BYTES` from select's length to its end (958..1030) with
each set's range checked straight before its copy, ppoll's pollfds as
poll's (1087..1088), and the time left's address checked again
straight before its copy; and sched_getaffinity's count, `n ≤
CPUMASK_LEN` from its cap to the copy (1104..1106), its range checked
straight before the copy; wait4's with a rusage (1179..1201): its
status as wait4's (1183..1185), and its rusage's range, as
getrusage's, checked straight before its copy. -/
def InvCpu (c : Cpu) : Prop :=
  (c.pc = siteWrite → c.l "p" + c.l "n" ≤ T) ∧
  (20 ≤ c.pc ∧ c.pc ≤ 108 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (27 ≤ c.pc ∧ c.pc ≤ 48 → c.l "j" < c.l "c") ∧
  (67 ≤ c.pc ∧ c.pc ≤ 98 → c.l "j" < c.l "c") ∧
  (c.pc = siteGIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteGIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (82 ≤ c.pc ∧ c.pc ≤ 95 → c.l "p" + c.l "n" ≤ T) ∧
  (83 ≤ c.pc ∧ c.pc ≤ 97 → c.l "tot" + c.l "n" ≤ 1514) ∧
  (64 ≤ c.pc ∧ c.pc ≤ 110 → c.l "tot" ≤ 1514) ∧
  (c.pc = 110 → c.l "ok" = 1 ∧ c.l "tot" ≠ 0 ∧ c.l "tot" ≤ 1514) ∧
  (84 ≤ c.pc ∧ c.pc ≤ 95 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 86 → c.l "i" < c.l "n") ∧
  (c.pc = 87 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 88 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (89 ≤ c.pc ∧ c.pc ≤ 93 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteGatherIn → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (c.pc = 92 → c.l "k" ≤ 256 ∧ c.l "tot" + c.l "i" + c.l "k" ≤ 1514) ∧
  (c.pc = siteIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteWritevBuf → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteRead → c.l "p" + c.l "n" ≤ T) ∧
  (530 ≤ c.pc ∧ c.pc ≤ 562 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (535 ≤ c.pc ∧ c.pc ≤ 556 → c.l "j" < c.l "c") ∧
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
  (757 ≤ c.pc ∧ c.pc ≤ 770 → c.l "n" ≤ 512) ∧
  (768 ≤ c.pc ∧ c.pc ≤ 770 → c.l "len" ≤ c.l "n") ∧
  (c.pc = siteReadlinkatOut → c.l "q" + c.l "len" ≤ T) ∧
  (790 ≤ c.pc ∧ c.pc ≤ 803 → c.l "n" ≤ 512) ∧
  (801 ≤ c.pc ∧ c.pc ≤ 803 → c.l "len" ≤ c.l "n") ∧
  (c.pc = siteReadlinkOut → c.l "q" + c.l "len" ≤ T) ∧
  (818 ≤ c.pc ∧ c.pc ≤ 824 → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePipe2Out → c.l "q" + 8 ≤ T) ∧
  (831 ≤ c.pc ∧ c.pc ≤ 837 → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePipeOut → c.l "q" + 8 ≤ T) ∧
  (401 ≤ c.pc ∧ c.pc ≤ 416 → c.l "n" ≤ 512) ∧
  (406 ≤ c.pc ∧ c.pc ≤ 416 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteIoctlIn → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteIoctlOut → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = 844 → c.l "n" = c.l "a1" * 8) ∧
  (c.pc = sitePoll → c.l "a1" ≤ 1024 ∧ c.l "n" = c.l "a1" * 8 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (603 ≤ c.pc ∧ c.pc ≤ 609 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteFstatOut → c.l "q" + 144 ≤ T) ∧
  (622 ≤ c.pc ∧ c.pc ≤ 628 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteStatOut → c.l "q" + 144 ≤ T) ∧
  (643 ≤ c.pc ∧ c.pc ≤ 649 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteLstatOut → c.l "q" + 144 ≤ T) ∧
  (664 ≤ c.pc ∧ c.pc ≤ 670 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteFstatatOut → c.l "q" + 144 ≤ T) ∧
  (725 ≤ c.pc ∧ c.pc ≤ 730 → c.l "q" + c.l "n" ≤ T) ∧
  (727 ≤ c.pc ∧ c.pc ≤ 730 → c.l "len" ≤ c.l "n") ∧
  (c.pc = siteGetcwdOut → c.l "q" + c.l "len" ≤ T) ∧
  (339 ≤ c.pc ∧ c.pc ≤ 350 → c.l "p" + c.l "n" ≤ T) ∧
  (340 ≤ c.pc ∧ c.pc ≤ 350 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 342 → c.l "i" < c.l "n") ∧
  (c.pc = 343 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 344 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (345 ≤ c.pc ∧ c.pc ≤ 348 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteRandom → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (execRange c.pc → c.l "p" + 256 ≤ T ∧ c.l "v" + 256 ≤ T ∧ c.l "e" + 256 ≤ T) ∧
  (c.pc = sitePath → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteArgWord → c.l "v" + 8 * c.l "i" + 8 ≤ T) ∧
  (c.pc = siteArg → c.l "w" + 256 ≤ T) ∧
  (c.pc = siteEnvWord → c.l "e" + 8 * c.l "j" + 8 ≤ T) ∧
  (c.pc = siteEnv → c.l "w" + 256 ≤ T) ∧
  (waitRange c.pc → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteWaitStatus → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (239 ≤ c.pc ∧ c.pc ≤ 253 → (c.l "p" = 0 ∨ c.l "p" + 32 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 32 ≤ T)) ∧
  (c.pc = siteSigactionIn → c.l "p" ≠ 0 ∧ c.l "p" + 32 ≤ T) ∧
  (c.pc = siteSigactionOut → c.l "q" ≠ 0 ∧ c.l "q" + 32 ≤ T) ∧
  (260 ≤ c.pc ∧ c.pc ≤ 274 → (c.l "p" = 0 ∨ c.l "p" + 8 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 8 ≤ T)) ∧
  (c.pc = siteSigmaskIn → c.l "p" ≠ 0 ∧ c.l "p" + 8 ≤ T) ∧
  (c.pc = siteSigmaskOut → c.l "q" ≠ 0 ∧ c.l "q" + 8 ≤ T) ∧
  (281 ≤ c.pc ∧ c.pc ≤ 295 → (c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 16 ≤ T)) ∧
  (c.pc = siteRlimitIn → c.l "p" ≠ 0 ∧ c.l "p" + 16 ≤ T) ∧
  (c.pc = siteRlimitOut → c.l "q" ≠ 0 ∧ c.l "q" + 16 ≤ T) ∧
  (301 ≤ c.pc ∧ c.pc ≤ 308 → c.l "q" + 16 ≤ T) ∧
  (c.pc = siteClock → c.l "q" + 16 ≤ T) ∧
  (325 ≤ c.pc ∧ c.pc ≤ 332 → c.l "q" + 390 ≤ T) ∧
  (c.pc = siteUname → c.l "q" + 390 ≤ T) ∧
  (365 ≤ c.pc ∧ c.pc ≤ 372 → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteGetFs → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSleep → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteClockSleep → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSigsuspendIn → c.l "p" + 8 ≤ T) ∧
  (c.pc = 380 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteTidAddress → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (439 ≤ c.pc ∧ c.pc ≤ 453 → (c.l "p" = 0 ∨ c.l "p" + 24 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 24 ≤ T)) ∧
  (c.pc = siteAltstackIn → c.l "p" ≠ 0 ∧ c.l "p" + 24 ≤ T) ∧
  (c.pc = siteAltstackOut → c.l "q" ≠ 0 ∧ c.l "q" + 24 ≤ T) ∧
  (c.pc = siteSigreturnUc → c.l "p" + 304 ≤ T) ∧
  (c.pc = siteSigreturnFp → c.l "w" + 512 ≤ T) ∧
  (483 ≤ c.pc ∧ c.pc ≤ 497 → c.l "w" + 4 ≤ T) ∧
  (486 ≤ c.pc ∧ c.pc ≤ 490 → c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧
  (c.pc = siteFutexIn → c.l "p" ≠ 0 ∧ c.l "p" + 16 ≤ T) ∧
  (216 ≤ c.pc ∧ c.pc ≤ 219 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteCloneCtid → c.l "q" = 0 ∨ c.l "q" + 4 ≤ T) ∧
  (c.pc = siteCloneTid → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteFutex → c.l "w" + 4 ≤ T) ∧
  (889 ≤ c.pc ∧ c.pc ≤ 898 → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSelPairA → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSelPairB → c.l "q" + 8 ≤ T) ∧
  (914 ≤ c.pc ∧ c.pc ≤ 923 → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSelTimeA → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSelTimeB → c.l "q" + 8 ≤ T) ∧
  (c.pc = 943 → c.l "p" + 8 ≤ T) ∧
  (c.pc = siteSelMask → c.l "q" + 8 ≤ T) ∧
  (958 ≤ c.pc ∧ c.pc ≤ 1030 → c.l "n" ≤ 128) ∧
  (c.pc = siteSelIn0 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelIn1 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelIn2 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut0 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut1 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut2 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelTimeOut → c.l "q" + 16 ≤ T) ∧
  (1042 ≤ c.pc ∧ c.pc ≤ 1051 → c.l "p" + 16 ≤ T) ∧
  (c.pc = sitePpTimeA → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePpTimeB → c.l "q" + 8 ≤ T) ∧
  (c.pc = 1071 → c.l "p" + 8 ≤ T) ∧
  (c.pc = sitePpMask → c.l "q" + 8 ≤ T) ∧
  (c.pc = 1087 → c.l "n" = c.l "a1" * 8) ∧
  (c.pc = sitePpoll → c.l "a1" ≤ 1024 ∧ c.l "n" = c.l "a1" * 8 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePpTimeOut → c.l "q" + 16 ≤ T) ∧
  (1104 ≤ c.pc ∧ c.pc ≤ 1105 → c.l "n" ≤ 32) ∧
  (c.pc = siteAffinity → c.l "n" ≤ 32 ∧ c.l "q" + c.l "n" ≤ T) ∧
  (1126 ≤ c.pc ∧ c.pc ≤ 1130 → c.l "p" = 0 ∨ c.l "p" + 12 ≤ T) ∧
  (c.pc = siteEpCtlIn → c.l "p" ≠ 0 ∧ c.l "p" + 12 ≤ T) ∧
  (c.pc = 1153 → c.l "p" + 8 ≤ T) ∧
  (c.pc = siteEpMask → c.l "q" + 8 ≤ T) ∧
  (1171 ≤ c.pc ∧ c.pc ≤ 1172 → c.l "c" ≤ 64) ∧
  (c.pc = 1173 → c.l "c" * 12 ≤ c.l "n" ∧ c.l "c" ≤ 64) ∧
  (c.pc = 1174 → c.l "c" ≤ 64 ∧ c.l "c" * 12 ≤ c.l "n" ∧ c.l "p" + c.l "n" ≤ T) ∧
  (1183 ≤ c.pc ∧ c.pc ≤ 1184 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteWaitRuStatus → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteWaitRu → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteGetrusage → c.l "q" + 144 ≤ T)

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage]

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
  !decide (20 ≤ p ∧ p ≤ 108) && (
  !decide (27 ≤ p ∧ p ≤ 48) && (
  !decide (67 ≤ p ∧ p ≤ 98) && (
  !decide (p = siteGIovBase) && (
  !decide (p = siteGIovLen) && (
  !decide (82 ≤ p ∧ p ≤ 95) && (
  !decide (83 ≤ p ∧ p ≤ 97) && (
  !decide (64 ≤ p ∧ p ≤ 110) && (
  !decide (p = 110) && (
  !decide (84 ≤ p ∧ p ≤ 95) && (
  !decide (p = 86) && (
  !decide (p = 87) && (
  !decide (p = 88) && (
  !decide (89 ≤ p ∧ p ≤ 93) && (
  !decide (p = siteGatherIn) && (
  !decide (p = 92) && (
  !decide (p = siteIovBase) && (
  !decide (p = siteIovLen) && (
  !decide (p = siteWritevBuf) && (
  !decide (p = siteRead) && (
  !decide (530 ≤ p ∧ p ≤ 562) && (
  !decide (535 ≤ p ∧ p ≤ 556) && (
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
  !decide (757 ≤ p ∧ p ≤ 770) && (
  !decide (768 ≤ p ∧ p ≤ 770) && (
  !decide (p = siteReadlinkatOut) && (
  !decide (790 ≤ p ∧ p ≤ 803) && (
  !decide (801 ≤ p ∧ p ≤ 803) && (
  !decide (p = siteReadlinkOut) && (
  !decide (818 ≤ p ∧ p ≤ 824) && (
  !decide (p = sitePipe2Out) && (
  !decide (831 ≤ p ∧ p ≤ 837) && (
  !decide (p = sitePipeOut) && (
  !decide (401 ≤ p ∧ p ≤ 416) && (
  !decide (406 ≤ p ∧ p ≤ 416) && (
  !decide (p = siteIoctlIn) && (
  !decide (p = siteIoctlOut) && (
  !decide (p = 844) && (
  !decide (p = sitePoll) && (
  !decide (603 ≤ p ∧ p ≤ 609) && (
  !decide (p = siteFstatOut) && (
  !decide (622 ≤ p ∧ p ≤ 628) && (
  !decide (p = siteStatOut) && (
  !decide (643 ≤ p ∧ p ≤ 649) && (
  !decide (p = siteLstatOut) && (
  !decide (664 ≤ p ∧ p ≤ 670) && (
  !decide (p = siteFstatatOut) && (
  !decide (725 ≤ p ∧ p ≤ 730) && (
  !decide (727 ≤ p ∧ p ≤ 730) && (
  !decide (p = siteGetcwdOut) && (
  !decide (339 ≤ p ∧ p ≤ 350) && (
  !decide (340 ≤ p ∧ p ≤ 350) && (
  !decide (p = 342) && (
  !decide (p = 343) && (
  !decide (p = 344) && (
  !decide (345 ≤ p ∧ p ≤ 348) && (
  !decide (p = siteRandom) && (
  !decide (120 ≤ p ∧ p ≤ 179) && (
  !decide (p = sitePath) && (
  !decide (p = siteArgWord) && (
  !decide (p = siteArg) && (
  !decide (p = siteEnvWord) && (
  !decide (p = siteEnv) && (
  !decide (185 ≤ p ∧ p ≤ 186) && (
  !decide (p = siteWaitStatus) && (
  !decide (239 ≤ p ∧ p ≤ 253) && (
  !decide (p = siteSigactionIn) && (
  !decide (p = siteSigactionOut) && (
  !decide (260 ≤ p ∧ p ≤ 274) && (
  !decide (p = siteSigmaskIn) && (
  !decide (p = siteSigmaskOut) && (
  !decide (281 ≤ p ∧ p ≤ 295) && (
  !decide (p = siteRlimitIn) && (
  !decide (p = siteRlimitOut) && (
  !decide (301 ≤ p ∧ p ≤ 308) && (
  !decide (p = siteClock) && (
  !decide (325 ≤ p ∧ p ≤ 332) && (
  !decide (p = siteUname) && (
  !decide (365 ≤ p ∧ p ≤ 372) && (
  !decide (p = siteGetFs) && (
  !decide (p = siteSleep) && (
  !decide (p = siteClockSleep) && (
  !decide (p = siteSigsuspendIn) && (
  !decide (p = 380) && (
  !decide (p = siteTidAddress) && (
  !decide (439 ≤ p ∧ p ≤ 453) && (
  !decide (p = siteAltstackIn) && (
  !decide (p = siteAltstackOut) && (
  !decide (p = siteSigreturnUc) && (
  !decide (p = siteSigreturnFp) && (
  !decide (483 ≤ p ∧ p ≤ 497) && (
  !decide (486 ≤ p ∧ p ≤ 490) && (
  !decide (p = siteFutexIn) && (
  !decide (216 ≤ p ∧ p ≤ 219) && (
  !decide (p = siteCloneCtid) && (
  !decide (p = siteCloneTid) && (
  !decide (p = siteFutex) && (
  !decide (889 ≤ p ∧ p ≤ 898) && (
  !decide (p = siteSelPairA) && (
  !decide (p = siteSelPairB) && (
  !decide (914 ≤ p ∧ p ≤ 923) && (
  !decide (p = siteSelTimeA) && (
  !decide (p = siteSelTimeB) && (
  !decide (p = 943) && (
  !decide (p = siteSelMask) && (
  !decide (958 ≤ p ∧ p ≤ 1030) && (
  !decide (p = siteSelIn0) && (
  !decide (p = siteSelIn1) && (
  !decide (p = siteSelIn2) && (
  !decide (p = siteSelOut0) && (
  !decide (p = siteSelOut1) && (
  !decide (p = siteSelOut2) && (
  !decide (p = siteSelTimeOut) && (
  !decide (1042 ≤ p ∧ p ≤ 1051) && (
  !decide (p = sitePpTimeA) && (
  !decide (p = sitePpTimeB) && (
  !decide (p = 1071) && (
  !decide (p = sitePpMask) && (
  !decide (p = 1087) && (
  !decide (p = sitePpoll) && (
  !decide (p = sitePpTimeOut) && (
  !decide (1104 ≤ p ∧ p ≤ 1105) && (
  !decide (p = siteAffinity) && (
  !decide (1126 ≤ p ∧ p ≤ 1130) && (
  !decide (p = siteEpCtlIn) && (
  !decide (p = 1153) && (
  !decide (p = siteEpMask) && (
  !decide (1171 ≤ p ∧ p ≤ 1172) && (
  !decide (p = 1173) && (
  !decide (p = 1174) && (
  !decide (1183 ≤ p ∧ p ≤ 1184) && (
  !decide (p = siteWaitRuStatus) && (
  !decide (p = siteWaitRu) && (
  !decide (p = siteGetrusage))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
        <;> (try simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage,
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
       site_closer hp hi text34)

set_option maxRecDepth 100000 in
def text35 : { C : List Instr // (prog.drop 1120).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w35 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1120 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1152) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1120 .. 1152 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text35.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
       site_closer hp hi text35)

set_option maxRecDepth 100000 in
def text36 : { C : List Instr // (prog.drop 1152).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w36 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1152 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1184) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1152 .. 1184 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text36.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
       site_closer hp hi text36)

set_option maxRecDepth 100000 in
def text37 : { C : List Instr // (prog.drop 1184).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w37 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1184 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1216) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1184 .. 1216 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text37.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
       site_closer hp hi text37)

set_option maxRecDepth 100000 in
def text38 : { C : List Instr // (prog.drop 1216).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w38 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1216 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1216 .. 1218 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text38.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage] at hi
       site_closer hp hi text38)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 32 ∨ (32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 64) ∨ (64 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 96) ∨ (96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 128) ∨ (128 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 160) ∨ (160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 192) ∨ (192 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 224) ∨ (224 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 256) ∨ (256 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 288) ∨ (288 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 320) ∨ (320 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 352) ∨ (352 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 384) ∨ (384 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 416) ∨ (416 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 448) ∨ (448 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 480) ∨ (480 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 512) ∨ (512 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 544) ∨ (544 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 576) ∨ (576 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 608) ∨ (608 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 640) ∨ (640 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 672) ∨ (672 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 704) ∨ (704 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 736) ∨ (736 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 768) ∨ (768 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 800) ∨ (800 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 832) ∨ (832 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 864) ∨ (864 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 896) ∨ (896 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 928) ∨ (928 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 960) ∨ (960 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 992) ∨ (992 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1024) ∨ (1024 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1056) ∨ (1056 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1088) ∨ (1088 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1120) ∨ (1120 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1152) ∨ (1152 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1184) ∨ (1184 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1216) ∨ 1216 ≤ (s.cpu c).pc) with hw | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw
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
    · exact inv_step_w35 s c v h h1 h2
    · exact inv_step_w36 s c v h h1 h2
    · exact inv_step_w37 s c v h h1 h2
    · exact inv_step_w38 s c v h hw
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
      simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage] at $hc:ident $hs:ident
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

/-- A record file's gather (`gather`): the append of each chunk
copied in lands inside the record stage, `[tot + i, tot + i + k)`
within RECORD_MAX with `k ≤ SYS_WRITE_MAX` (record_put's check, which
the trusted glue makes again, never fails). -/
theorem record_put_inside (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 92) :
    (s.cpu c).l "k" ≤ 256 ∧ (s.cpu c).l "tot" + (s.cpu c).l "i" + (s.cpu c).l "k" ≤ 1514 := by
  have hc := sites_checked n h c
  at_site hc hs

/-- The gather's one hand-over (`sys_write_record`, pc 110) is reached
only with `ok = 1`, which every failure of the gather (a vector word
or a chunk not copied, a range outside the user half, a total over
RECORD_MAX) clears: so a fault part-way hands nothing over, and what
is handed over is `tot` bytes, 1 to RECORD_MAX. -/
theorem record_write_whole (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 110) :
    (s.cpu c).l "ok" = 1 ∧ (s.cpu c).l "tot" ≠ 0 ∧ (s.cpu c).l "tot" ≤ 1514 := by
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
    ["ret = sys_write(a0, p, n)", "rec = sys_fd_record(a0)", "left = copy_in_word(v + 16 * j, &w)",
    "left = copy_in_word(v + 16 * j + 8, &w)", "ret = sys_write(a0, p, n)", "left = copy_in_word(v + 16 * j, &w)",
    "left = copy_in_word(v + 16 * j + 8, &w)", "left = vfs_copy_in_chunk(p + i, k)", "record_put(tot + i, k)",
    "ret = sys_write_record(a0, tot)", "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)", "left = exec_path(p)",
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
    "ret = sys_epoll_pwait(a0, 0, a2, c, a3, v != 0, m, false)",
    "ret = sys_wait4(a0, a2, a3, &st)", "left = copy_out_word(p, st)",
    "left = copy_out_scratch(q, RUSAGE_LEN)",
    "ret = sys_getrusage(a0)", "left = copy_out_scratch(q, RUSAGE_LEN)"] := by
  decide
theorem prims_eq : primNames dispatch = ["record_put", "exec_begin", "sys_exit", "sys_exit_group", "sys_enosys"] := by decide

end Syscall.Dispatch
