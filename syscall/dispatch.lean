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
execve, wait4, exit, exit_group, the ids, clone, clone3, fork, vfork, kill,
rt_sigaction, rt_sigprocmask, prlimit64, clock_gettime, nanosleep,
time, gettimeofday,
getitimer, setitimer, uname, sysinfo,
getrandom, prctl, arch_prctl, set_tid_address, set_robust_list, brk,
mmap, munmap, msync, madvise, ioctl, sched_yield, sigaltstack,
rt_sigreturn, mprotect, futex, tkill, tgkill, clock_nanosleep, and
file calls (item 13): read, readv, open, openat, creat, close, lseek,
fstat, stat, lstat, statx, newfstatat, getdents64, dup, dup2, dup3, fcntl, flock,
access, faccessat, faccessat2, getcwd, chdir, readlinkat, readlink, pipe2, pipe,
poll, select, pselect6 and ppoll; sched_getaffinity; eventfd2
(files/eventfd_alloc.c: no user memory); and epoll_create1,
epoll_ctl, epoll_wait and epoll_pwait (files/epoll.lean); wait4
with a rusage (a case of its own, at the end) and getrusage; mount
and umount2 (files/mountcall.c); socket and connect
(files/sock_glue.c); unlink and unlinkat (files/calls.c); statfs
and fstatfs (u1e2); chmod, fchmod, fchmodat, chown, fchown, lchown,
fchownat, utimensat, umask, truncate, ftruncate, pread64, pwrite64,
fsync, fdatasync, fadvise64, sync_file_range and copy_file_range
(files/calls.c), bind,
getsockname and getpeername, and the addresses of sendto, recvfrom,
sendmsg and recvmsg (files/sockcall.c, PLAN.md n2c); listen,
accept and accept4, and connect with an address of any length
(files/sockcall.c, files/sock_glue.c, PLAN.md n2f.2). Any other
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
bytes; paths have EXEC_STR_MAX bytes, arguments EXEC_ARG_STR_MAX;
a structure its fixed size; getcwd's copy out has the length its primitive reported,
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
/-- `EXEC_STR_MAX`: the most bytes of an exec path, NUL
included; `EXEC_ARGV_MAX` pointers are read from argv or envp, the
NUL terminator among them, so each vector is `EXEC_ARGV_BYTES` long. -/
def strMax : Expr := .sym "EXEC_STR_MAX" 256
def argStrMax : Expr := .sym "EXEC_ARG_STR_MAX" 4096
def argvMax : Expr := .sym "EXEC_ARGV_MAX" 512
def argvBytes : Expr := .sym "EXEC_ARGV_BYTES" 4096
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
/-- A struct statfs (statfs's and fstatfs's). -/
def statfsLen : Expr := .sym "STATFS_LEN" 120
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
def sysMount : Expr := .sym "SYS_mount" 165
def sysUmount2 : Expr := .sym "SYS_umount2" 166
def sysStatfs : Expr := .sym "SYS_statfs" 137
def sysFstatfs : Expr := .sym "SYS_fstatfs" 138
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
def readCall : String := "ret = sys_read(a0, p, n, false)"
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

/-- writev on a record file (files/vfs.h, FILE_RECORD: a message
device, whose write is one whole message: /dev/net0's frame, /dev/
fuse's reply): `sys_fd_record` answers 0 when the descriptor names no
record file open for writing, else the room of the stage it took for
the call's message (1 to RECORD_MSG_MAX: the device's message size,
or less when the call's iovecs sum to less; files/netdev_glue.c), or
an error above RECORD_MSG_MAX when the stage could not be taken
(ENOMEM), which is writev's answer. Its iovecs are gathered, in
order, into the stage, each iovec's range checked and moved in
chunks of at most SYS_WRITE_MAX through the file layer's chunk copy
(`vfs_copy_in_chunk`, a site) and appended at `tot + i`
(`record_put`, kernel to kernel); then the stage goes to the file's
write once (`sys_write_record`), and its answer is writev's; then
the stage is given back (`record_done`), on every path out of the
gather. A range outside the user half or a fault part-way is EFAULT,
a total over the room is the device's own refusal
(`record_too_long`: EMSGSIZE for a frame, EINVAL for a FUSE reply),
and either way nothing is handed over: a part of a message must not
go out. A total of zero is 0, as write's is, the file not called. -/
def recordCall : String := "rec = sys_fd_record(a0)"
def recordInCall : String := "left = vfs_copy_in_chunk(p + i, k)"
def recordPutCall : String := "record_put(tot + i, k)"
def recordWriteCall : String := "ret = sys_write_record(a0, tot)"
def recordLongCall : String := "ret = record_too_long()"
def recordDoneCall : String := "record_done()"
/-- `RECORD_MSG_MAX`: the most bytes any message device's message has,
so the most a gathered writev carries: an IPv4 UDP payload,
65535 less the 20-byte IP and 8-byte UDP headers. -/
def recordMsgMax : Expr := .sym "RECORD_MSG_MAX" 65507

/-- One iovec gathered, `[p, p + n)` after its check and with
`tot + n ≤ rec`, the stage's room: chunks of at most SYS_WRITE_MAX
copied in and appended, `i` advancing by `k`, until `n` bytes or a
fault. -/
def gatherOne : Stmt :=
  .ite (inUser "p" "n")
    (.ite (.and (.lt (.var "n") (.add (.var "rec") (.lit 1)))
                (.lt (.var "tot") (.add (.sub (.var "rec") (.var "n")) (.lit 1))))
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
      (.seq (.assign "ok" (.lit 0)) (.call recordLongCall (result "ret"))))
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
then a record file's iovecs gathered into one write (`gather`) and
its stage given back, or the stage's error returned, and any other
file's written an iovec at a time, as before (`vecBody`). -/
def writev : Stmt :=
  .seq (.assign "v" (.var "a1"))
  (.seq (.assign "c" (.var "a2"))
  (.ite (.and (.lt (.var "c") (.add iovMax (.lit 1))) (below "v" iovBytes))
     (.seq (.call recordCall (result "rec"))
        (.ite (.eq (.var "rec") (.lit 0)) (vecBody writeCall)
           (.ite (.lt recordMsgMax (.var "rec")) (.assign "ret" (.var "rec"))
              (.seq gather (.call recordDoneCall (.prim "record_done"))))))
     (.call vecErrCall (result "ret"))))
def readv : Stmt := vec "ret = sys_read(a0, p, n, true)"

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
           (.ite (below "w" argStrMax)
              (.seq (.call strCall (flag "left"))
              (.seq (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" (.var "left")) .skip)
                    (.assign idx (.add (.var idx) (.lit 1)))))
              (.assign "ret" efault))))))
  (.ite (.and (.eq (.var "ret") (.lit 0)) (.eq (.var cnt) argvMax))
     (.assign "ret" e2big) .skip)))

/-- `execve(path, argv, envp)`: the three pointers checked, the path
and the two vectors copied into the thread's exec buffer through the
sites, then the image built and the frame rewritten by the trusted
`sys_exec_image`, which returns 0 or an error. Release staging even
when a copy fails before reaching the loader. -/
def execve : Stmt :=
  .seq (.assign "p" (.var "a0"))
  (.seq (.assign "v" (.var "a1"))
  (.seq (.assign "e" (.var "a2"))
  (.ite (.and (below "p" strMax) (.and (below "v" argvBytes) (below "e" argvBytes)))
     (.seq (.prim "exec_begin")
     (.seq (.call execPathCall (flag "left"))
     (.seq (.assign "ret" (.var "left"))
     (.seq (.ite (.eq (.var "ret") (.lit 0))
        (.seq (vecLoop "i" "argc" argWordCall argStrCall)
        (.seq (.ite (.eq (.var "ret") (.lit 0))
                 (vecLoop "j" "envc" envWordCall envStrCall) .skip)
              (.ite (.eq (.var "ret") (.lit 0))
                 (.call "ret = sys_exec_image(argc, envc)" (result "ret")) .skip))) .skip)
        (.prim "exec_end")))))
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
def inOptP (inLen : Expr) (inName : String) (prim : String) : Stmt :=
  (.ite (optBelow "p" inLen)
     (.seq (.assign "left" (.lit 0))
     (.seq (.ite (.ne (.var "p") (.lit 0)) (.call (inCall inName) (flag "left")) .skip)
     (.ite (.ne (.var "left") (.lit 0))
        (.assign "ret" efault)
        (.call prim (result "ret")))))
     (.assign "ret" efault))

def inOpt (inArg : Expr) (inLen : Expr) (inName : String) (prim : String) : Stmt :=
  .seq (.assign "p" inArg) (inOptP inLen inName prim)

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
-- Linux copies a WAIT timeout even before rejecting CLOCK_REALTIME.
def futexIsWait : Cond :=
  let op := Expr.mod (.var "a1") (.sym "INT_ARG_SPAN" 4294967296)
  let cmd := Expr.mod op (.sym "FUTEX_PRIVATE_FLAG" 128)
  .and (.lt op (.lit 512))
    (.or (.eq cmd (.sym "FUTEX_WAIT" 0)) (.eq cmd (.sym "FUTEX_WAIT_BITSET" 9)))
/-- Keep only the alignment of an invalid address. The primitive
gets the range failure separately so timeout and mask errors can
take precedence. All operations share one checked word site. -/
def futex : Stmt :=
  .seq (.ite (below "a0" (.lit 4))
          (.assign "w" (.var "a0"))
          (.assign "w" (.mod (.var "a0") (.lit 4))))
  (.seq (.ite futexIsWait (.assign "p" (.var "a3")) (.assign "p" (.lit 0)))
     (inOptP timespecLen "TIMESPEC_LEN" "ret = sys_futex(w, a1, a2, p != 0, a3, a4, a5, w != a0)"))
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
def openat : Stmt := withPath (.var "a1") (plain "ret = sys_openat((int32_t)a0, a2, a3)")
/-- `stat`, `lstat` (a last link not followed), `newfstatat(dirfd,
path, buf, flags)` and `fstat(fd, buf)`: the struct stat out of the
scratch area. -/
def stat : Stmt := withPath (.var "a0") (outOnly (.var "a1") statLen "STAT_LEN" "ret = sys_stat(AT_FDCWD, 0)")
def lstat : Stmt :=
  withPath (.var "a0") (outOnly (.var "a1") statLen "STAT_LEN" "ret = sys_stat(AT_FDCWD, AT_SYMLINK_NOFOLLOW)")
def newfstatat : Stmt := withPath (.var "a1") (outOnly (.var "a2") statLen "STAT_LEN" "ret = sys_stat((int32_t)a0, (uint32_t)a3)")
def fstat : Stmt := outOnly (.var "a1") statLen "STAT_LEN" "ret = sys_fstat(a0)"
/-- `access(path, mode)`, `faccessat(dirfd, path, mode)`, `chdir(path)`. -/
def access : Stmt := withPath (.var "a0") (plain "ret = sys_faccessat(AT_FDCWD, a1, 0)")
def faccessat : Stmt := withPath (.var "a1") (plain "ret = sys_faccessat((int32_t)a0, a2, 0)")
def chdir : Stmt := withPath (.var "a0") (plain "ret = sys_chdir()")
/-- `INT_ARG_SPAN`, `INT_ARG_MAX`: an `int` argument is its register's
low 32 bits, as Linux's SYSCALL_DEFINE casts it, and is 0 or less
when those bits are 0 or above INT_ARG_MAX (the sign bit set). -/
def intSpan : Expr := .sym "INT_ARG_SPAN" (2 ^ 32)
def intMax : Expr := .sym "INT_ARG_MAX" (2 ^ 31 - 1)

/-- Linux checks mode and flags as ints before touching the pathname.
AT_EACCESS leaves the single user's credentials unchanged. -/
def faccessat2 : Stmt :=
  .seq (.assign "a2" (.mod (.var "a2") intSpan))
  (.seq (.assign "a3" (.mod (.var "a3") intSpan))
  (.seq (.call "ok = faccessat2_args_ok(a2, a3)" (flag "ok"))
        (.ite (.eq (.var "ok") (.lit 1))
          (withPath (.var "a1") (plain "ret = sys_faccessat((int32_t)a0, a2, a3)"))
          (.assign "ret" einval))))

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
def readlinkat : Stmt := readlinkBody "(int32_t)a0" (.var "a1") (.var "a2") (.var "a3")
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

/-- One of mount's three strings, when no earlier one failed (`ret`
still 0): NULL is no string; otherwise the pointer is checked for
`bound` bytes and the string copied by its site, whose error, if any,
is the call's. -/
def mountStr (arg : Expr) (bound : Expr) (text : String) : Stmt :=
  .ite (.eq (.var "ret") (.lit 0))
    (.seq (.assign "p" arg)
       (.ite (.eq (.var "p") (.lit 0)) .skip
          (.ite (below "p" bound)
             (.seq (.call text (flag "left"))
                   (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" (.var "left")) .skip))
             (.assign "ret" efault))))
    .skip

def mountTypeCall : String := "left = mount_type_in(p)"
def mountDataCall : String := "left = mount_data_in(p)"

/-- `mount(source, target, type, flags, data)`, as Linux copies its
arguments: the type (EXEC_STR_MAX bytes, into the thread's chunk
buffer), the source (EXEC_STR_MAX, into the path buffer: a FUSE
mount reads only whether there is one), the data string
(SCRATCH_LEN, into the scratch area), each NULL or checked straight
before its copy; then the target, as every path call's, over the
source in the path buffer; then the trusted call (files/mountcall.c),
told which strings were given, which reads the buffers. -/
def mount : Stmt :=
  .seq (.assign "ret" (.lit 0))
  (.seq (mountStr (.var "a2") strMax mountTypeCall)
  (.seq (mountStr (.var "a0") strMax pathInCall)
  (.seq (mountStr (.var "a4") scratchLen mountDataCall)
        (.ite (.eq (.var "ret") (.lit 0))
           (withPath (.var "a1") (plain "ret = sys_mount(a0 != 0, a2 != 0, a3, a4 != 0)"))
           .skip))))

def sysSocket : Expr := .sym "SYS_socket" 41
def sysConnect : Expr := .sym "SYS_connect" 42
def sysUnlink : Expr := .sym "SYS_unlink" 87
def sysUnlinkat : Expr := .sym "SYS_unlinkat" 263
def sockaddrInLen : Expr := .sym "SOCKADDR_IN_LEN" 16

/-- `connect(fd, addr, addrlen)`: the address, NULL or SOCKADDR_IN_LEN
bytes of it (a struct sockaddr_in: the one family this kernel
connects, PLAN.md n2b), into the scratch area; the primitive is told
whether it was given and checks `addrlen` (files/sock_glue.c: EFAULT
with none, EINVAL for a length under SOCKADDR_IN_LEN). The range
checked is SOCKADDR_IN_LEN bytes whatever `addrlen` says, so a
shorter address at the very end of user memory is EFAULT where Linux
answers EINVAL (syscall/ABI.md). -/
def connect : Stmt :=
  inOpt (.var "a1") sockaddrInLen "SOCKADDR_IN_LEN" "ret = sys_connect(a0, p != 0, a2)"
-- From n2f.2 this arm is the case `alen` = SOCKADDR_IN_LEN alone; any
-- other length is `connectName`'s, below, which copies `alen` bytes.

/-- `umount2(target, flags)`: a flag Linux does not know is EINVAL
before the path is looked at; then the path in, and the call. -/
def umount2 : Stmt :=
  .seq (.call "ret = sys_umount2_flags(a1)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0)) (withPath (.var "a0") (plain "ret = sys_umount2(a1)")) .skip)

/-- `unlink(path)` and `unlinkat(dirfd, path, flags)`: the path in, as
every path call's, and the call (files/calls.c), which reads the
buffer; the flags are the call's to refuse, after the path as Linux
has it. -/
def unlink : Stmt := withPath (.var "a0") (plain "ret = sys_unlink()")
def unlinkat : Stmt := withPath (.var "a1") (plain "ret = sys_unlinkat((int32_t)a0, a2)")

def sysMkdir : Expr := .sym "SYS_mkdir" 83
def sysRmdir : Expr := .sym "SYS_rmdir" 84
def sysMkdirat : Expr := .sym "SYS_mkdirat" 258
def mkdir : Stmt := withPath (.var "a0") (plain "ret = sys_mkdir(a1)")
def rmdir : Stmt := withPath (.var "a0") (plain "ret = sys_rmdir()")
def mkdirat : Stmt := withPath (.var "a1") (plain "ret = sys_mkdirat((int32_t)a0, a2)")

/-- `link`, `linkat`, `symlink` and `symlinkat` (PLAN.md, w2f): two
strings, the first (link's old path, symlink's target) checked for
EXEC_STR_MAX bytes and copied into the thread's chunk buffer by its
site (`vfs_path2_in`, the emitted copy_in_str, as mount's type), then
the second as every path call's into the path buffer; the trusted call
(files/calls.c) reads both. linkat's flags are refused before either
copy, as Linux's do_linkat refuses them before getname. -/
def sysLink : Expr := .sym "SYS_link" 86
def sysSymlink : Expr := .sym "SYS_symlink" 88
def sysLinkat : Expr := .sym "SYS_linkat" 265
def sysSymlinkat : Expr := .sym "SYS_symlinkat" 266
def path2InCall : String := "left = vfs_path2_in(p)"
def withPath2 (arg1 arg2 : Expr) (body : Stmt) : Stmt :=
  .seq (.assign "p" arg1)
  (.ite (below "p" strMax)
     (.seq (.call path2InCall (flag "left"))
           (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" (.var "left")) (withPath arg2 body)))
     (.assign "ret" efault))
def sysRename : Expr := .sym "SYS_rename" 82
def sysRenameat : Expr := .sym "SYS_renameat" 264
def sysRenameat2 : Expr := .sym "SYS_renameat2" 316

def rename : Stmt := withPath2 (.var "a0") (.var "a1")
  (plain "ret = sys_renameat2(AT_FDCWD, AT_FDCWD, 0)")
def renameat : Stmt := withPath2 (.var "a1") (.var "a3")
  (plain "ret = sys_renameat2((int32_t)a0, (int32_t)a2, 0)")
def renameat2 : Stmt :=
  .seq (.call "ret = sys_rename_flags(a4)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (withPath2 (.var "a1") (.var "a3") (plain "ret = sys_renameat2((int32_t)a0, (int32_t)a2, a4)"))
     .skip)

def link : Stmt := withPath2 (.var "a0") (.var "a1") (plain "ret = sys_link()")
def linkat : Stmt :=
  .seq (.call "ret = sys_linkat_flags(a4)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (withPath2 (.var "a1") (.var "a3") (plain "ret = sys_linkat((int32_t)a0, (int32_t)a2, a4)"))
     .skip)
def symlink : Stmt := withPath2 (.var "a0") (.var "a1") (plain "ret = sys_symlink()")
def symlinkat : Stmt := withPath2 (.var "a0") (.var "a2") (plain "ret = sys_symlinkat((int32_t)a1)")

/-! ### The socket calls (files/sock.h, files/sockcall.c; PLAN.md, n2f)

The family-neutral arms. A call's bytes are moved by write's,
writev's, read's and readv's own statements, at new sites; what the
call adds (its flags, its msghdr, its control bytes) is kept by the
trusted primitives between a first step that may refuse and a last
step that runs on every path after it. -/

def sysSocketpair : Expr := .sym "SYS_socketpair" 53
def sysShutdown : Expr := .sym "SYS_shutdown" 48
def sysSendto : Expr := .sym "SYS_sendto" 44
def sysRecvfrom : Expr := .sym "SYS_recvfrom" 45
def sysSendmsg : Expr := .sym "SYS_sendmsg" 46
def sysRecvmsg : Expr := .sym "SYS_recvmsg" 47
def sysGetsockopt : Expr := .sym "SYS_getsockopt" 55
def sysSetsockopt : Expr := .sym "SYS_setsockopt" 54

/-- `MSGHDR_LEN`: a struct msghdr. -/
def msghdrLen : Expr := .sym "MSGHDR_LEN" 56
/-- `SOCK_OPT_MAX`: the most bytes of an option's value (files/sock.h). -/
def sockOptMax : Expr := .sym "SOCK_OPT_MAX" 64

/-- `socketpair(domain, type, protocol, sv)`: pipe2's shape and
pipe2's second halves (files/pipe2call.lean): the pair made and two
descriptors reserved by `sys_socketpair`, the two numbers copied out,
then both files committed, or on a fault both slots given back, both
files put and EFAULT. -/
def socketpair : Stmt :=
  outThen (.var "a3") (.lit 8) "8" "ret = sys_socketpair(a0, a1, a2)" "ret = sys_pipe2_abort()" "sys_pipe2_commit()"

/-- `shutdown(fd, how)`. -/
def shutdown : Stmt := plain "ret = sys_shutdown(a0, a1)"

/-- `SOCK_NAME_MAX`: the most bytes of an address copied in or out
(a struct sockaddr_storage, files/sock.h). -/
def sockNameMax : Expr := .sym "SOCK_NAME_MAX" 128

/-- A send's destination, the scratch area's first `n` bytes, kept in
the call's state for the family's write. -/
def sendName : Stmt := .call "sys_send_name(n)" (.prim "sys_send_name")

/-- An address in (PLAN.md, n2c): `n`, the length primitive's answer
(the bytes to copy, at most `bound`, or an error, which is the
call's); none to copy is `k` at once; else `getPtr` sets `p`, the
range is checked, the bytes copied into the scratch area by a site,
and `k` takes them from there. A fault, or a range outside the user
half, is EFAULT. -/
def nameIn (lenCall : String) (bound : Expr) (getPtr : Stmt) (k : Stmt) : Stmt :=
  .seq (.call lenCall (result "n"))
  (.ite (.lt (.var "n") (.add bound (.lit 1)))
     (.ite (.eq (.var "n") (.lit 0)) k
        (.seq getPtr
        (.ite (inUser "p" "n")
           (.seq (.call "left = copy_in_scratch(p, n)" (flag "left"))
                 (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) k))
           (.assign "ret" efault))))
     (.assign "ret" (.var "n")))

/-- An address out, after the call's name is in its state
(sys_getname's, or a receive's source): the program's length (an
int at `lenp`) copied in; `sock_name_out` refuses a negative one and
lays the name cut to it in the scratch area; its `n` bytes (at most
SOCK_NAME_MAX) out to `ptr`; the whole length back to `lenp`. An
error is put in `r`, which is otherwise left as it is. `nameOutBody`
is the part after `sock_name_out` answered 0. -/
def nameOutBody (ptr : Expr) (r : String) : Stmt :=
  .seq (.call "n = sock_name_n()" (.choose "n" (.add sockNameMax (.lit 1))))
  (.seq (.assign "p" ptr)
  (.ite (inUser "p" "n")
     (.seq (.assign "left" (.lit 0))
     (.seq (.ite (.ne (.var "n") (.lit 0)) (.call "left = copy_out_scratch(p, n)" (flag "left")) .skip)
     (.ite (.ne (.var "left") (.lit 0))
        (.assign r efault)
        (.seq (.call "sock_name_put()" (.prim "sock_name_put"))
        (.seq (.call (outCall "4") (flag "left"))
              (.ite (.ne (.var "left") (.lit 0)) (.assign r efault) .skip))))))
     (.assign r efault)))

def nameOut (ptr lenp : Expr) (r : String) : Stmt :=
  .seq (.assign "q" lenp)
  (.ite (below "q" (.lit 4))
     (.seq (.assign "p" (.var "q"))
     (.seq (.call (inCall "4") (flag "left"))
     (.ite (.ne (.var "left") (.lit 0))
        (.assign r efault)
        (.seq (.call "e = sock_name_out()" (result "e"))
        (.ite (.eq (.var "e") (.lit 0)) (nameOutBody ptr r) (.assign r (.var "e")))))))
     (.assign r efault))

/-- sendmsg's msg_name in, after its begin (which refused a negative
length): `sock_msg_namelen` answers the bytes to copy, at most
SOCK_NAME_MAX (0 with no msg_name); they are copied into the scratch
area from the msghdr's msg_name, checked here, and kept in the call's
state (`sys_send_name`). A fault is EFAULT. -/
def msgNameIn : Stmt :=
  .seq (.call "n = sock_msg_namelen()" (.choose "n" (.add sockNameMax (.lit 1))))
  (.ite (.ne (.var "n") (.lit 0))
     (.seq (.call "p = sock_msg_name()" (result "p"))
     (.ite (inUser "p" "n")
        (.seq (.call "left = copy_in_scratch(p, n)" (flag "left"))
              (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) sendName))
        (.assign "ret" efault)))
     .skip)

/-- recvmsg's source out, after its bytes: `sock_msg_nameout` lays it
in the scratch area cut to the msghdr's room and answers its length
`n` (at most SOCK_NAME_MAX; 0 with no msg_name); copied out to the
msghdr's msg_name, checked here. A fault is EFAULT in `sv`. -/
def msgNameOut : Stmt :=
  .seq (.call "n = sock_msg_nameout()" (.choose "n" (.add sockNameMax (.lit 1))))
  (.ite (.ne (.var "n") (.lit 0))
     (.seq (.call "p = sock_msg_name()" (result "p"))
     (.ite (inUser "p" "n")
        (.seq (.call "left = copy_out_scratch(p, n)" (flag "left"))
              (.ite (.ne (.var "left") (.lit 0)) (.assign "sv" efault) .skip))
        (.assign "sv" efault)))
     .skip)

/-- `sendto(fd, buf, n, flags, addr, alen)` with no address (`addr`
NULL; the case's condition): the call's flags kept
(`sys_send_begin`, which may refuse), then write's statement on the
same three arguments, then the call's end, which sends the empty
message a send of no bytes is. -/
def sendto : Stmt :=
  .seq (.call "ret = sys_send_begin(a0, a3, a4, a5)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (.seq write (.call "ret = sys_send_end(a0, a2, ret)" (result "ret")))
     .skip)

/-- `recvfrom(fd, buf, n, flags, addr, alen)` with no address
(`addr` NULL; the case's condition): as sendto, around read's
statement. -/
def recvfrom : Stmt :=
  .seq (.call "ret = sys_recv_begin(a0, a3)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (.seq read (.call "ret = sys_recv_end(ret)" (result "ret")))
     .skip)

/-- writev's work on a vector whose address and count are in `v` and
`c`: its check, then the gather for a record file and an iovec at a
time for any other, as `writev` has it. -/
def writevFrom : Stmt :=
  .ite (.and (.lt (.var "c") (.add iovMax (.lit 1))) (below "v" iovBytes))
     (.seq (.call recordCall (result "rec"))
        (.ite (.eq (.var "rec") (.lit 0)) (vecBody writeCall)
           (.ite (.lt recordMsgMax (.var "rec")) (.assign "ret" (.var "rec"))
              (.seq gather (.call recordDoneCall (.prim "record_done"))))))
     (.call vecErrCall (result "ret"))

/-- readv's work on a vector in `v` and `c`. -/
def readvFrom : Stmt :=
  .ite (.and (.lt (.var "c") (.add iovMax (.lit 1))) (below "v" iovBytes))
     (vecBody readCall)
     (.call vecErrCall (result "ret"))

/-- `sendmsg(fd, msg, flags)`: the msghdr into the scratch area by a
site; `sys_sendmsg_begin` reads it and may refuse; its control bytes,
`n` of them at `p` (the primitive's answers, checked here like any
range), copied in by chunks through a site and handed to the family
(`sys_sendmsg_ctl`); then the vector the msghdr names, as writev's;
then the call's end on every path after the begin. A control range
outside the user half or a fault in it is EFAULT, nothing sent. -/
def sendmsg : Stmt :=
  .seq (.assign "p" (.var "a1"))
  (.ite (below "p" msghdrLen)
     (.seq (.call (inCall "MSGHDR_LEN") (flag "left"))
     (.ite (.ne (.var "left") (.lit 0))
        (.assign "ret" efault)
        (.seq (.call "ret = sys_sendmsg_begin(a0, a2)" (result "ret"))
        (.ite (.eq (.var "ret") (.lit 0))
           (.seq msgNameIn
           (.seq (.ite (.eq (.var "ret") (.lit 0))
                    (.seq (.call "n = sock_ctl_len()" (result "n"))
                    (.ite (.ne (.var "n") (.lit 0))
                       (.seq (.call "p = sock_ctl_ptr()" (result "p"))
                       (.ite (inUser "p" "n")
                          (.seq (chunkLoop "left = sock_ctl_in(p + i, k)")
                             (.ite (.eq (.var "ret") (.var "n"))
                                (.call "ret = sys_sendmsg_ctl(a0)" (result "ret"))
                                (.assign "ret" efault)))
                          (.assign "ret" efault)))
                       .skip))
                    .skip)
           (.seq (.ite (.eq (.var "ret") (.lit 0))
                    (.seq (.call "v = sock_iov()" (result "v"))
                    (.seq (.call "c = sock_iovlen()" (result "c")) writevFrom))
                    .skip)
                 (.call "ret = sys_sendmsg_end(a0, ret)" (result "ret")))))
           .skip))))
     (.assign "ret" efault))

/-- `recvmsg(fd, msg, flags)`: the msghdr in; `sys_recvmsg_begin`;
the vector it names, as readv's; then, the bytes received, the
family's control message (`sys_recvmsg_ctl` answers its length `n`,
built in the kernel), copied out by chunks to the range the msghdr
named, checked here; the msghdr back out through the scratch area;
then the call's end. A fault in either copy out is EFAULT; the count
is kept in `sv` across them. -/
def recvmsg : Stmt :=
  .seq (.assign "p" (.var "a1"))
  (.ite (below "p" msghdrLen)
     (.seq (.call (inCall "MSGHDR_LEN") (flag "left"))
     (.ite (.ne (.var "left") (.lit 0))
        (.assign "ret" efault)
        (.seq (.call "ret = sys_recvmsg_begin(a0, a2)" (result "ret"))
        (.ite (.eq (.var "ret") (.lit 0))
           (.seq (.call "v = sock_iov()" (result "v"))
           (.seq (.call "c = sock_iovlen()" (result "c"))
           (.seq readvFrom
           (.seq (.ite (.lt (.var "ret") errFirst)
                    (.seq (.assign "sv" (.var "ret"))
                    (.seq msgNameOut
                    (.seq (.call "n = sys_recvmsg_ctl(a0)" (result "n"))
                    (.seq (.ite (.ne (.var "n") (.lit 0))
                             (.seq (.call "p = sock_ctl_ptr()" (result "p"))
                             (.ite (inUser "p" "n")
                                (.seq (chunkLoop "left = sock_ctl_out(p + i, k)")
                                   (.ite (.eq (.var "ret") (.var "n")) .skip (.assign "sv" efault)))
                                (.assign "sv" efault)))
                             .skip)
                    (.seq (.assign "q" (.var "a1"))
                    (.seq (.ite (below "q" msghdrLen)
                             (.seq (.call (outCall "MSGHDR_LEN") (flag "left"))
                                (.ite (.ne (.var "left") (.lit 0)) (.assign "sv" efault) .skip))
                             (.assign "sv" efault))
                          (.assign "ret" (.var "sv"))))))))
                    .skip)
                 (.call "ret = sys_recvmsg_end(ret)" (result "ret"))))))
           .skip))))
     (.assign "ret" efault))

/-- `getsockopt(fd, level, opt, val, lenp)`: the caller's length (an
int) into the scratch area; `sys_getsockopt` leaves the value there,
cut to that length; `n`, its length (at most SOCK_OPT_MAX), copied
out to `val`, its range checked; then the length itself
(`sys_getsockopt_put` lays it in the scratch area) to `lenp`. -/
def getsockopt : Stmt :=
  .seq (.assign "q" (.var "a4"))
  (.ite (below "q" (.lit 4))
     (.seq (.assign "p" (.var "q"))
     (.seq (.call (inCall "4") (flag "left"))
     (.ite (.ne (.var "left") (.lit 0))
        (.assign "ret" efault)
        (.seq (.call "ret = sys_getsockopt(a0, a1, a2)" (result "ret"))
        (.ite (.lt (.var "ret") errFirst)
           (.seq (.call "n = sys_getsockopt_len()" (.choose "n" (.add sockOptMax (.lit 1))))
           (.seq (.assign "p" (.var "a3"))
           (.ite (inUser "p" "n")
              (.seq (.assign "left" (.lit 0))
              (.seq (.ite (.ne (.var "n") (.lit 0))
                       (.call "left = copy_out_scratch(p, n)" (flag "left")) .skip)
              (.ite (.ne (.var "left") (.lit 0))
                 (.assign "ret" efault)
                 (.seq (.call "sys_getsockopt_put()" (.prim "sys_getsockopt_put"))
                 (.seq (.call (outCall "4") (flag "left"))
                       (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))))))
              (.assign "ret" efault))))
           .skip)))))
     (.assign "ret" efault))

/-- `setsockopt(fd, level, opt, val, len)`: an int copied in when the
length is at least four, and the family told whether one was. -/
def setsockopt : Stmt :=
  .ite (.lt (.var "a4") (.lit 4))
     (plain "ret = sys_setsockopt(a0, a1, a2, 0)")
     (inOnly (.var "a3") (.lit 4) "4" "ret = sys_setsockopt(a0, a1, a2, 1)")

/-! ### Names (files/sockcall.c; PLAN.md, n2c)

Arms at the end of `cases`, so no earlier pc moves but sendmsg's and
recvmsg's own: sendto and recvfrom with an address, and setsockopt of
structured values or SO_BINDTODEVICE, are cases of their own after
the earlier arms, whose
conditions are narrowed to the other shapes. -/

def sysBind : Expr := .sym "SYS_bind" 49
def sysGetsockname : Expr := .sym "SYS_getsockname" 51
def sysGetpeername : Expr := .sym "SYS_getpeername" 52
def solSocket : Expr := .sym "SOL_SOCKET" 1
def soBindtodevice : Expr := .sym "SO_BINDTODEVICE" 25

/-- `bind(fd, addr, alen)`: the socket looked up first, as the
reference kernel does; then the address in (`alen` bytes, at most
SOCK_NAME_MAX, `sock_name_len`'s), and the family's bind. -/
def bind : Stmt :=
  .seq (.call "ret = sock_fd_check(a0)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (nameIn "n = sock_name_len(a2)" sockNameMax (.assign "p" (.var "a1")) (plain "ret = sys_bind(a0, n)"))
     .skip)

/-- `getsockname(fd, addr, lenp)` (`peer` "0") and
`getpeername(fd, addr, lenp)` ("1"): the family's answer first, then
the address out as the program's length allows. -/
def getname (peer : String) : Stmt :=
  .seq (.call s!"ret = sys_getname(a0, {peer})" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0)) (nameOut (.var "a1") (.var "a2") "ret") .skip)

/-- `sendto` with an address: as sendto, with the address copied in
(`alen` bytes, at most SOCK_NAME_MAX) after the call's begin and
before write's statement, into the call's state (`sys_send_name`);
the end runs on every path after the begin. -/
def sendtoName : Stmt :=
  .seq (.call "ret = sys_send_begin(a0, a3, a4, a5)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (.seq (nameIn "n = sock_name_len(a5)" sockNameMax (.assign "p" (.var "a4")) sendName)
     (.seq (.ite (.eq (.var "ret") (.lit 0)) write .skip)
           (.call "ret = sys_send_end(a0, a2, ret)" (result "ret"))))
     .skip)

/-- `recvfrom` with an address: as recvfrom, and after the bytes the
source out to `addr` as the length at `alen` allows; a fault there,
or a negative length, is the call's error in place of its count, as
the reference kernel's (the bytes are gone). -/
def recvfromName : Stmt :=
  .seq (.call "ret = sys_recv_begin(a0, a3)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (.seq read
     (.seq (.ite (.lt (.var "ret") errFirst)
              (.seq (.assign "sv" (.var "ret"))
              (.seq (nameOut (.var "a4") (.var "a5") "sv")
                    (.assign "ret" (.var "sv"))))
              .skip)
           (.call "ret = sys_recv_end(ret)" (result "ret"))))
     .skip)

/-- The variable-length arm also serves linger (8 bytes) and
the two timevals (16). The primitive limits device names to 15. -/
def setsockoptDev : Stmt :=
  nameIn "n = sock_devname_len(a4)" (.lit 16) (.assign "p" (.var "a3"))
    (plain "ret = sys_setsockopt_buf(a0, a1, a2, n)")

/-- Options outside the variable-length arm. -/
def scalarOpt : Cond :=
  .or (.ne (.var "a1") solSocket)
    (.and (.ne (.var "a2") soBindtodevice)
      (.and (.ne (.var "a2") (.lit 13))
        (.and (.ne (.var "a2") (.lit 20)) (.ne (.var "a2") (.lit 21)))))

/-! ### Listeners (files/sockcall.c, files/sock_glue.c; PLAN.md, n2f.2)

Arms at the end of `cases`: listen, accept and accept4, and connect
with an address of any length but SOCKADDR_IN_LEN, the earlier
connect arm narrowed to that one length (a struct sockaddr_in's; a
local socket's address of that length reaches its family through it
too), so no earlier pc moves. -/

def sysAccept : Expr := .sym "SYS_accept" 43
def sysListen : Expr := .sym "SYS_listen" 50
def sysAccept4 : Expr := .sym "SYS_accept4" 288

/-- `listen(fd, backlog)`. -/
def listen : Stmt := plain "ret = sys_listen(a0, a1)"

/-- `accept(fd, addr, lenp)` (`flags` "0") and `accept4(fd, addr,
lenp, flags)` ("a3"): pipe2's shape around an address out. The first
half takes a waiting connection, reserves its descriptor and keeps
the peer's address in the call's state; with an address asked for
(`addr` not NULL) it goes out as getpeername's does; then the file is
committed to its descriptor, which is the call's answer, or, the
address not written, the descriptor is given back and the file put
(the connection is lost, as the reference kernel loses it) and the
error stands. -/
def accept (flags : String) : Stmt :=
  .seq (.call s!"ret = sys_accept(a0, {flags})" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (.seq (.ite (.ne (.var "a1") (.lit 0)) (nameOut (.var "a1") (.var "a2") "ret") .skip)
           (.ite (.eq (.var "ret") (.lit 0))
              (.call "ret = sys_accept_commit()" (result "ret"))
              (.call "sys_accept_abort()" (.prim "sys_accept_abort"))))
     .skip)

/-- `connect(fd, addr, alen)` for every `alen` but SOCKADDR_IN_LEN:
bind's shape: the socket looked up first, then the address in (`alen`
bytes, at most SOCK_NAME_MAX), and the family's connect. -/
def connectName : Stmt :=
  .seq (.call "ret = sock_fd_check(a0)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (nameIn "n = sock_name_len(a2)" sockNameMax (.assign "p" (.var "a1")) (plain "ret = sys_connect_name(a0, n)"))
     .skip)

/-- `statfs(path, buf)` and `fstatfs(fd, buf)`: the struct statfs out
of the scratch area, as stat's and fstat's struct stat (u1e2). -/
def statfs : Stmt :=
  withPath (.var "a0") (outOnly (.var "a1") statfsLen "STATFS_LEN" "ret = sys_statfs(AT_FDCWD)")
def fstatfs : Stmt := outOnly (.var "a1") statfsLen "STATFS_LEN" "ret = sys_fstatfs(a0)"

def sysPread64 : Expr := .sym "SYS_pread64" 17
def sysPwrite64 : Expr := .sym "SYS_pwrite64" 18
def sysFsync : Expr := .sym "SYS_fsync" 74
def sysFdatasync : Expr := .sym "SYS_fdatasync" 75
def sysTruncate : Expr := .sym "SYS_truncate" 76
def sysFtruncate : Expr := .sym "SYS_ftruncate" 77
def sysChmod : Expr := .sym "SYS_chmod" 90
def sysFchmod : Expr := .sym "SYS_fchmod" 91
def sysChown : Expr := .sym "SYS_chown" 92
def sysFchown : Expr := .sym "SYS_fchown" 93
def sysLchown : Expr := .sym "SYS_lchown" 94
def sysUmask : Expr := .sym "SYS_umask" 95
def sysFchownat : Expr := .sym "SYS_fchownat" 260
def sysFchmodat : Expr := .sym "SYS_fchmodat" 268
def sysUtimensat : Expr := .sym "SYS_utimensat" 280
def utimensLen : Expr := .sym "UTIMENS_LEN" 32

/-- `pread64(fd, buf, n, off)` and `pwrite64`: the range checked whole
and handed to the file layer, as read's and write's (`rangeCall`),
with the offset beside it (files/calls.c: the position untouched). -/
def pread64 : Stmt := rangeCall "ret = sys_pread64(a0, p, n, a3)"
def pwrite64 : Stmt := rangeCall "ret = sys_pwrite64(a0, p, n, a3)"

/-- The attribute calls (PLAN.md, w2c; files/calls.c): `chmod(path,
mode)`, `fchmodat(dirfd, path, mode)` (Linux's has no flags),
`chown(path, uid, gid)`, `lchown`, `fchownat(dirfd, path, uid, gid,
flags)` and `truncate(path, length)`, each the path in, as every path
call's, and the call; `fchmod`, `fchown`, `ftruncate`, `fsync`,
`fdatasync` and `umask` touch no user memory. -/
def chmod : Stmt := withPath (.var "a0") (plain "ret = sys_fchmodat(AT_FDCWD, a1)")
def fchmodat : Stmt := withPath (.var "a1") (plain "ret = sys_fchmodat((int32_t)a0, a2)")
def chown : Stmt := withPath (.var "a0") (plain "ret = sys_fchownat(AT_FDCWD, a1, a2, 0)")
def lchown : Stmt := withPath (.var "a0") (plain "ret = sys_fchownat(AT_FDCWD, a1, a2, AT_SYMLINK_NOFOLLOW)")
def fchownat : Stmt := withPath (.var "a1") (plain "ret = sys_fchownat((int32_t)a0, a2, a3, a4)")
def truncate : Stmt := withPath (.var "a0") (plain "ret = sys_truncate(a1)")

/-- `utimensat(dirfd, path, times, flags)`: the two timespecs, NULL or
UTIMENS_LEN bytes checked straight before their copy into the
scratch area (as Linux copies them first); then, with a path, the
path in as every path call's, and with none (NULL: the times of
dirfd's own file, as Linux's), the call alone. -/
def utimensat : Stmt :=
  .seq (.assign "q" (.var "a2"))
  (.ite (optBelow "q" utimensLen)
     (.seq (.assign "left" (.lit 0))
     (.seq (.ite (.ne (.var "q") (.lit 0)) (.call "left = copy_in_scratch(q, UTIMENS_LEN)" (flag "left")) .skip)
     (.ite (.ne (.var "left") (.lit 0))
        (.assign "ret" efault)
        (.ite (.eq (.var "a1") (.lit 0))
           (plain "ret = sys_utimensat((int32_t)a0, 0, q != 0, a3)")
           (withPath (.var "a1") (plain "ret = sys_utimensat((int32_t)a0, 1, q != 0, a3)"))))))
     (.assign "ret" efault))

def lockLen : Expr := .sym "FLOCK_LEN" 32
def getLock : Cond := .eq (.var "a1") (.sym "F_GETLK" 5)
def nonLock : Cond :=
  .and (.ne (.var "a1") (.sym "F_GETLK" 5))
    (.and (.ne (.var "a1") (.sym "F_SETLK" 6)) (.ne (.var "a1") (.sym "F_SETLKW" 7)))

/-- All three commands require input. Only a successful query
copies the normalized record back to the same address. -/
def recordLock : Stmt :=
  .seq (inOnly (.var "a2") lockLen "FLOCK_LEN" "ret = sys_fcntl_lock(a0, a1)")
    (.ite (.and getLock (.lt (.var "ret") errFirst))
      (.seq (.assign "q" (.var "a2"))
        (.ite (below "q" lockLen)
          (.seq (.call (outCall "FLOCK_LEN") (flag "left"))
            (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
          (.assign "ret" efault)))
      .skip)

def itimerLen : Expr := .sym "ITIMER_LEN" 32

/-- Check the destination after the operation. A failed copy
of the old timer leaves the new timer installed. -/
def copyResult (arg : Expr) (wanted : Cond) (len : Expr) (name : String) : Stmt :=
  .seq (.assign "q" arg)
    (.ite (.and (.lt (.var "ret") errFirst) wanted)
      (.ite (below "q" len)
        (.seq (.call (outCall name) (flag "left"))
          (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
        (.assign "ret" efault))
      .skip)

def itimerOut (arg : Expr) (wanted : Cond) : Stmt :=
  copyResult arg wanted itimerLen "ITIMER_LEN"

/-- An optional destination. A successful copy preserves the result,
including time's seconds. -/
def outOpt (arg len : Expr) (name : String) : Stmt :=
  copyResult arg (.ne (.var "q") (.lit 0)) len name

def time : Stmt :=
  .seq (plain "ret = sys_time()") (outOpt (.var "a0") (.lit 8) "8")

/-- Finish the timeval before even checking the timezone pointer. -/
def gettimeofday : Stmt :=
  .seq (plain "ret = sys_timeval()")
    (.seq (outOpt (.var "a0") (.lit 16) "16")
      (.ite (.lt (.var "ret") errFirst)
        (.seq (plain "ret = sys_timezone()") (outOpt (.var "a1") (.lit 8) "8"))
        .skip))

/-- Validate flags before copying the name. A NULL name with
AT_EMPTY_PATH and a nonnegative fd uses the empty path prepared
by statx_begin. Lookup errors precede faults on the output. -/
def statx : Stmt :=
  .seq (plain "ret = statx_begin((int32_t)a0, a1 == 0, a2, a3)")
    (.seq (.ite (.eq (.var "ret") (.lit 0))
            (withPath (.var "a1") (.assign "ret" (.lit 0))) .skip)
      (.ite (.lt (.var "ret") errFirst)
        (.seq (plain "ret = sys_statx((int32_t)a0, a2, a3)")
          (copyResult (.var "a4") .tt (.lit 256) "256"))
        .skip))

/-- Snapshot each optional offset before I/O. The file primitive only
sees values and presence bits. Publish the new offsets in ABI order. -/
def rangeIn (arg dst : String) : Stmt :=
  .seq (.assign "p" (.var arg))
    (.ite (.and (.eq (.var "ret") (.lit 0)) (.ne (.var "p") (.lit 0)))
      (.ite (below "p" (.lit 8))
        (.seq (.call s!"left = copy_in_word(p, &{dst})" (flag "left"))
          (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))
        (.assign "ret" efault))
      (.assign dst (.lit 0)))

def rangeOut (arg src : String) : Stmt :=
  .ite (.and (.lt (.var "ret") errFirst)
             (.and (.ne (.var "ret") (.lit 0)) (.ne (.var arg) (.lit 0))))
    (.seq (.call s!"range_offset({src}, ret)" .skip)
      (copyResult (.var arg) .tt (.lit 8) "8"))
    .skip

def copyRange : Stmt :=
  .seq (.seq (plain "ret = range_begin(a0, a2, &src, &dst)")
  (.seq (rangeIn "a1" "w")
  (.seq (rangeIn "a3" "st")
  (.ite (.eq (.var "ret") (.lit 0))
    (.seq (plain "ret = sys_copy_file_range(src, a1 != 0, w, dst, a3 != 0, st, a4, a5)")
      (.seq (rangeOut "a1" "w") (rangeOut "a3" "st")))
    .skip))))
    (.call "range_end(src, dst)" .skip)

/-- Read at most one scratch buffer at a time, from the end. Check
extension bytes before decoding the versioned prefix. -/
def cloneChunk : Stmt :=
  .seq (.assign "n" (.var "i"))
  (.seq (.ite (.lt (.lit 88) (.var "i"))
    (.seq (.assign "n" (.sub (.var "i") (.lit 88)))
      (.ite (.lt scratchLen (.var "n")) (.assign "n" scratchLen) .skip)) .skip)
  (.seq (.assign "i" (.sub (.var "i") (.var "n")))
  (.seq (.assign "p" (.add (.var "a0") (.var "i")))
  (.ite (.and (.lt (.var "n") (.add scratchLen (.lit 1))) (below "p" (.var "n")))
    (.seq (.call (inCall "n") (flag "left"))
      (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault)
        (.ite (.ne (.var "i") (.lit 0)) (plain "ret = clone3_tail(n)") .skip)))
    (.assign "ret" efault)))))

/-- Reuse clone, including both tid checks and its publication order. -/
def clone3 : Stmt :=
  .ite (.lt (.lit 4096) (.var "a1")) (.assign "ret" e2big)
  (.ite (.lt (.var "a1") (.lit 64)) (.assign "ret" einval)
  (.ite (below "a0" (.var "a1"))
    (.seq (.assign "ret" (.lit 0))
    (.seq (.assign "i" (.var "a1"))
    (.seq (.«while» (.and (.ne (.var "i") (.lit 0)) (.eq (.var "ret") (.lit 0))) cloneChunk)
    (.ite (.eq (.var "ret") (.lit 0))
      (.seq (.call "ret = clone3_args(n, &a0, &a1, &a2, &a3, &a4)"
         (.seq (result "ret") (.seq (result "a0") (.seq (result "a1")
           (.seq (result "a2") (.seq (result "a3") (result "a4")))))))
        (.ite (.eq (.var "ret") (.lit 0)) clone .skip))
      .skip))))
    (.assign "ret" efault)))

/-- Linux takes an int option and four unsigned long arguments.
SET_NAME stops at NUL or fifteen bytes, even at a page boundary. -/
def prctl : Stmt :=
  let op := fun n => Cond.eq (.var "a0") (.lit n)
  let zero := fun a => Cond.eq (.var a) (.lit 0)
  let reserved := Cond.and (zero "a2") (.and (zero "a3") (zero "a4"))
  let bad := Stmt.assign "ret" einval
  let setName := Stmt.seq (.assign "p" (.var "a1"))
    (.ite (below "p" (.lit 15))
      (.seq (.call "left = prctl_name_in(p)" (flag "left"))
        (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault)
          (plain "ret = sys_set_name()")))
      (.assign "ret" efault))
  .seq (.assign "a0" (.mod (.var "a0") intSpan))
  (.ite (op 15) setName
  (.ite (op 16) (outOnly (.var "a1") (.lit 16) "16" "ret = sys_get_name()")
  (.ite (op 23) (.ite (.lt (.var "a1") (.lit 41)) (.assign "ret" (.lit 1)) bad)
  (.ite (op 3) (plain "ret = sys_get_dumpable()")
  (.ite (op 4) (.ite (.lt (.var "a1") (.lit 2)) (plain "ret = sys_set_dumpable(a1)") bad)
  (.ite (.and (op 38) (.and (.eq (.var "a1") (.lit 1)) reserved))
    (plain "ret = sys_set_no_new_privs()")
  (.ite (.and (op 39) (.and (zero "a1") reserved))
    (plain "ret = sys_get_no_new_privs()") bad)))))))

def setitimer : Stmt :=
  .seq (inOpt (.var "a1") itimerLen "ITIMER_LEN" "ret = sys_setitimer(a0, p != 0)")
    (itimerOut (.var "a2") (.ne (.var "q") (.lit 0)))

def getitimer : Stmt :=
  .seq (plain "ret = sys_getitimer(a0)") (itimerOut (.var "a1") .tt)

/-- Snapshot all three IDs before the first faultable store. -/
def resWord (arg index : String) : Stmt :=
  .seq (.assign "p" (.var arg))
    (.ite (below "p" (.lit 4))
      (.seq (.call ("st = sys_resid(" ++ index ++ ")") (result "st"))
        (.seq (.call waitStatusCall (flag "left"))
          (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip)))
      (.assign "ret" efault))

def getRes : Stmt :=
  let ok := Cond.eq (.var "ret") (.lit 0)
  .seq (plain "ret = sys_res_snapshot(nr)")
    (.seq (resWord "a0" "0")
      (.ite ok (.seq (resWord "a1" "1") (.ite ok (resWord "a2" "2") .skip)) .skip))

/-- Preparation returns a byte count or errno. A zero length never
inspects the address, including for a count-only query. -/
def groupList (writing : Bool) : Stmt :=
  let finish := plain "ret = sys_groups_finish(nr, n)"
  let text := if writing then inCall "n" else setOutCall
  .seq (plain "ret = sys_groups_prepare(nr, a0)")
    (.seq (.assign "n" (.var "ret"))
      (.seq (.assign "p" (.var "a1"))
        (.ite (.lt (.var "n") (.lit 257))
          (.ite (.eq (.var "n") (.lit 0)) finish
            (.ite (.and (.lt (.var "n") (.lit 257)) (below "p" (.var "n")))
              (.seq (.call text (flag "left"))
                (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) finish))
              (.assign "ret" efault))) .skip)))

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
   (.or (on sysMadvise) (on (.sym "SYS_msync" 26)), plain "ret = sys_madvise(a0, a1, a2, nr == SYS_msync)"),
   (on sysIoctl, ioctl),
   (on sysSchedYield, plain "ret = sys_sched_yield()"),
   (on sysGetuid, plain "ret = sys_getuid()"),
   (on sysGeteuid, plain "ret = sys_geteuid()"),
   (on sysGetgid, plain "ret = sys_getgid()"),
   (on sysGetegid, plain "ret = sys_getegid()"),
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
   (.and (on sysFcntl) nonLock, plain "ret = sys_fcntl(a0, a1, a2)"),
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
   (on sysGetrusage, getrusage),
   (on sysMount, mount),
   (on sysUmount2, umount2),
   (on sysSocket, plain "ret = sys_socket(a0, a1, a2)"),
   (.and (on sysConnect) (.eq (.var "a2") sockaddrInLen), connect),
   (on sysUnlink, unlink),
   (on sysUnlinkat, unlinkat),
   (on sysSocketpair, socketpair),
   (on sysShutdown, shutdown),
   (.and (on sysSendto) (.eq (.var "a4") (.lit 0)), sendto),
   (.and (on sysRecvfrom) (.eq (.var "a4") (.lit 0)), recvfrom),
   (on sysSendmsg, sendmsg),
   (on sysRecvmsg, recvmsg),
   (on sysGetsockopt, getsockopt),
   (.and (on sysSetsockopt) scalarOpt, setsockopt),
   (on sysStatfs, statfs),
   (on sysFstatfs, fstatfs),
   (on sysChmod, chmod),
   (on sysFchmod, plain "ret = sys_fchmod(a0, a1)"),
   (on sysFchmodat, fchmodat),
   (on sysChown, chown),
   (on sysFchown, plain "ret = sys_fchown(a0, a1, a2)"),
   (on sysLchown, lchown),
   (on sysFchownat, fchownat),
   (on sysUtimensat, utimensat),
   (on sysUmask, plain "ret = sys_umask(a0)"),
   (on sysTruncate, truncate),
   (on sysFtruncate, plain "ret = sys_ftruncate(a0, a1)"),
   (on sysPread64, pread64),
   (on sysPwrite64, pwrite64),
   (.or (on sysFsync) (on sysFdatasync), plain "ret = sys_fsync(a0, nr == SYS_fdatasync)"),
   (on sysMkdir, mkdir),
   (on sysRmdir, rmdir),
   (on sysMkdirat, mkdirat),
   (on sysLink, link),
   (on sysSymlink, symlink),
   (on sysLinkat, linkat),
   (on sysSymlinkat, symlinkat),
   (on sysBind, bind),
   (on sysGetsockname, getname "0"),
   (on sysGetpeername, getname "1"),
   (on sysSendto, sendtoName),
   (on sysRecvfrom, recvfromName),
   (on sysSetsockopt, setsockoptDev),
   (on sysListen, listen),
   (on sysAccept, accept "0"),
   (on sysAccept4, accept "a3"),
   (on sysConnect, connectName),
   (on sysRename, rename),
   (on sysRenameat, renameat),
   (on sysRenameat2, renameat2),
   (on (.sym "SYS_flock" 73), plain "ret = sys_flock(a0, a1)"),
   (on sysFcntl, recordLock),
   (on (.sym "SYS_fchdir" 81), plain "ret = sys_fchdir(a0)"),
   (on (.sym "SYS_chroot" 161), withPath (.var "a0") (plain "ret = sys_chroot()")),
   (on (.sym "SYS_pivot_root" 155), withPath2 (.var "a0") (.var "a1") (plain "ret = sys_pivot_root()")),
   (on (.sym "SYS_mknod" 133), withPath (.var "a0") (plain "ret = sys_mknodat(AT_FDCWD, a1)")),
   (on (.sym "SYS_mknodat" 259), withPath (.var "a1") (plain "ret = sys_mknodat((int32_t)a0, a2)")),
   (on (.sym "SYS_mremap" 25), plain "ret = sys_mremap(a0, a1, a2, a3, a4)"),
   (on (.sym "SYS_sysinfo" 99),
    outOnly (.var "a0") (.sym "SYSINFO_LEN" 112) "SYSINFO_LEN" "ret = sys_sysinfo()"),
   (on (.sym "SYS_faccessat2" 439), faccessat2),
   (on (.sym "SYS_setitimer" 38), setitimer),
   (on (.sym "SYS_getitimer" 36), getitimer),
   (on (.sym "SYS_creat" 85), withPath (.var "a0")
    (plain "ret = sys_openat(AT_FDCWD, O_CREAT | O_WRONLY | O_TRUNC, a1)")),
   (on (.sym "SYS_time" 201), time),
   (on (.sym "SYS_gettimeofday" 96), gettimeofday),
   (on (.sym "SYS_statx" 332), statx),
   (on (.sym "SYS_fadvise64" 221), plain "ret = sys_fadvise64(a0, a1, a2, a3)"),
   (on (.sym "SYS_sync_file_range" 277), plain "ret = sys_sync_file_range(a0, a1, a2, a3)"),
   (on (.sym "SYS_copy_file_range" 326), copyRange),
   (on (.sym "SYS_clone3" 435), clone3),
   (on (.sym "SYS_prctl" 157), prctl),
   (on (.sym "SYS_setuid" 105), plain "ret = sys_setids(nr, a0, a1, a2)"),
   (on (.sym "SYS_setgid" 106), plain "ret = sys_setids(nr, a0, a1, a2)"),
   (on (.sym "SYS_setreuid" 113), plain "ret = sys_setids(nr, a0, a1, a2)"),
   (on (.sym "SYS_setregid" 114), plain "ret = sys_setids(nr, a0, a1, a2)"),
   (on (.sym "SYS_setresuid" 117), plain "ret = sys_setids(nr, a0, a1, a2)"),
   (on (.sym "SYS_setresgid" 119), plain "ret = sys_setids(nr, a0, a1, a2)"),
   (.or (on (.sym "SYS_getresuid" 118)) (on (.sym "SYS_getresgid" 120)), getRes),
   (on (.sym "SYS_getgroups" 115), groupList false),
   (on (.sym "SYS_setgroups" 116), groupList true)]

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
      .br .tt 2777,   -- 0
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
      .jmp 2776,   -- 15
      .br (.eq (.var "nr") (.sym "SYS_writev" 20)) 119,   -- 16
      .assign "v" (.var "a1"),   -- 17
      .assign "c" (.var "a2"),   -- 18
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 117,   -- 19
      .choose "rec" (.lit 18446744073709551616),   -- 20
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
      .jmp 116,   -- 61
      .br (.lt (.sym "RECORD_MSG_MAX" 65507) (.var "rec")) 65,   -- 62
      .assign "ret" (.var "rec"),   -- 63
      .jmp 116,   -- 64
      .assign "j" (.lit 0),   -- 65
      .assign "tot" (.lit 0),   -- 66
      .assign "ok" (.lit 1),   -- 67
      .assign "ret" (.lit 0),   -- 68
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 112,   -- 69
      .choose "left" (.lit 2),   -- 70
      .choose "w" (.lit 18446744073709551616),   -- 71
      .br (.ne (.var "left") (.lit 0)) 76,   -- 72
      .assign "ok" (.lit 0),   -- 73
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 74
      .jmp 111,   -- 75
      .assign "p" (.var "w"),   -- 76
      .choose "left" (.lit 2),   -- 77
      .choose "w" (.lit 18446744073709551616),   -- 78
      .br (.ne (.var "left") (.lit 0)) 83,   -- 79
      .assign "ok" (.lit 0),   -- 80
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 81
      .jmp 111,   -- 82
      .assign "n" (.var "w"),   -- 83
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 109,   -- 84
      .br (.and (.lt (.var "n") (.add (.var "rec") (.lit 1))) (.lt (.var "tot") (.add (.sub (.var "rec") (.var "n")) (.lit 1)))) 106,   -- 85
      .assign "i" (.lit 0),   -- 86
      .assign "left" (.lit 0),   -- 87
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 99,   -- 88
      .assign "k" (.sub (.var "n") (.var "i")),   -- 89
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 93,   -- 90
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 91
      .jmp 93,   -- 92
      .choose "left" (.lit 2),   -- 93
      .br (.eq (.var "left") (.lit 0)) 98,   -- 94
      .prim "record_put",   -- 95
      .assign "i" (.add (.var "i") (.var "k")),   -- 96
      .jmp 98,   -- 97
      .jmp 88,   -- 98
      .br (.eq (.var "left") (.lit 0)) 103,   -- 99
      .assign "tot" (.add (.var "tot") (.var "n")),   -- 100
      .assign "j" (.add (.var "j") (.lit 1)),   -- 101
      .jmp 105,   -- 102
      .assign "ok" (.lit 0),   -- 103
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 104
      .jmp 108,   -- 105
      .assign "ok" (.lit 0),   -- 106
      .choose "ret" (.lit 18446744073709551616),   -- 107
      .jmp 111,   -- 108
      .assign "ok" (.lit 0),   -- 109
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 110
      .jmp 69,   -- 111
      .br (.and (.eq (.var "ok") (.lit 1)) (.ne (.var "tot") (.lit 0))) 115,   -- 112
      .choose "ret" (.lit 18446744073709551616),   -- 113
      .jmp 115,   -- 114
      .prim "record_done",   -- 115
      .jmp 118,   -- 116
      .choose "ret" (.lit 18446744073709551616),   -- 117
      .jmp 2776,   -- 118
      .br (.eq (.var "nr") (.sym "SYS_execve" 59)) 186,   -- 119
      .assign "p" (.var "a0"),   -- 120
      .assign "v" (.var "a1"),   -- 121
      .assign "e" (.var "a2"),   -- 122
      .br (.and (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) (.and (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 4096)) (.lit 1))) (.lt (.var "e") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 4096)) (.lit 1))))) 184,   -- 123
      .prim "exec_begin",   -- 124
      .choose "left" (.lit 2),   -- 125
      .assign "ret" (.var "left"),   -- 126
      .br (.eq (.var "ret") (.lit 0)) 182,   -- 127
      .assign "i" (.lit 0),   -- 128
      .assign "argc" (.sym "EXEC_ARGV_MAX" 512),   -- 129
      .br (.and (.lt (.var "i") (.sym "EXEC_ARGV_MAX" 512)) (.eq (.var "ret") (.lit 0))) 149,   -- 130
      .choose "left" (.lit 2),   -- 131
      .choose "w" (.lit 18446744073709551616),   -- 132
      .br (.ne (.var "left") (.lit 0)) 136,   -- 133
      .assign "ret" (.var "left"),   -- 134
      .jmp 148,   -- 135
      .br (.eq (.var "w") (.lit 0)) 140,   -- 136
      .assign "argc" (.var "i"),   -- 137
      .assign "i" (.sym "EXEC_ARGV_MAX" 512),   -- 138
      .jmp 148,   -- 139
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARG_STR_MAX" 4096)) (.lit 1))) 147,   -- 140
      .choose "left" (.lit 2),   -- 141
      .br (.ne (.var "left") (.lit 0)) 145,   -- 142
      .assign "ret" (.var "left"),   -- 143
      .jmp 145,   -- 144
      .assign "i" (.add (.var "i") (.lit 1)),   -- 145
      .jmp 148,   -- 146
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 147
      .jmp 130,   -- 148
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "argc") (.sym "EXEC_ARGV_MAX" 512))) 152,   -- 149
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 150
      .jmp 152,   -- 151
      .br (.eq (.var "ret") (.lit 0)) 178,   -- 152
      .assign "j" (.lit 0),   -- 153
      .assign "envc" (.sym "EXEC_ARGV_MAX" 512),   -- 154
      .br (.and (.lt (.var "j") (.sym "EXEC_ARGV_MAX" 512)) (.eq (.var "ret") (.lit 0))) 174,   -- 155
      .choose "left" (.lit 2),   -- 156
      .choose "w" (.lit 18446744073709551616),   -- 157
      .br (.ne (.var "left") (.lit 0)) 161,   -- 158
      .assign "ret" (.var "left"),   -- 159
      .jmp 173,   -- 160
      .br (.eq (.var "w") (.lit 0)) 165,   -- 161
      .assign "envc" (.var "j"),   -- 162
      .assign "j" (.sym "EXEC_ARGV_MAX" 512),   -- 163
      .jmp 173,   -- 164
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARG_STR_MAX" 4096)) (.lit 1))) 172,   -- 165
      .choose "left" (.lit 2),   -- 166
      .br (.ne (.var "left") (.lit 0)) 170,   -- 167
      .assign "ret" (.var "left"),   -- 168
      .jmp 170,   -- 169
      .assign "j" (.add (.var "j") (.lit 1)),   -- 170
      .jmp 173,   -- 171
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 172
      .jmp 155,   -- 173
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "envc") (.sym "EXEC_ARGV_MAX" 512))) 177,   -- 174
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 175
      .jmp 177,   -- 176
      .jmp 178,   -- 177
      .br (.eq (.var "ret") (.lit 0)) 181,   -- 178
      .choose "ret" (.lit 18446744073709551616),   -- 179
      .jmp 181,   -- 180
      .jmp 182,   -- 181
      .prim "exec_end",   -- 182
      .jmp 185,   -- 183
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 184
      .jmp 2776,   -- 185
      .br (.and (.eq (.var "nr") (.sym "SYS_wait4" 61)) (.eq (.var "a3") (.lit 0))) 199,   -- 186
      .assign "p" (.var "a1"),   -- 187
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 197,   -- 188
      .choose "ret" (.lit 18446744073709551616),   -- 189
      .br (.and (.ne (.var "p") (.lit 0)) (.and (.ne (.var "ret") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)))) 196,   -- 190
      .choose "left" (.lit 2),   -- 191
      .br (.ne (.var "left") (.lit 0)) 195,   -- 192
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 193
      .jmp 195,   -- 194
      .jmp 196,   -- 195
      .jmp 198,   -- 196
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 197
      .jmp 2776,   -- 198
      .br (.eq (.var "nr") (.sym "SYS_exit" 60)) 203,   -- 199
      .prim "sys_exit",   -- 200
      .assign "ret" (.lit 0),   -- 201
      .jmp 2776,   -- 202
      .br (.eq (.var "nr") (.sym "SYS_exit_group" 231)) 207,   -- 203
      .prim "sys_exit_group",   -- 204
      .assign "ret" (.lit 0),   -- 205
      .jmp 2776,   -- 206
      .br (.eq (.var "nr") (.sym "SYS_getpid" 39)) 210,   -- 207
      .choose "ret" (.lit 18446744073709551616),   -- 208
      .jmp 2776,   -- 209
      .br (.eq (.var "nr") (.sym "SYS_gettid" 186)) 213,   -- 210
      .choose "ret" (.lit 18446744073709551616),   -- 211
      .jmp 2776,   -- 212
      .br (.eq (.var "nr") (.sym "SYS_getppid" 110)) 216,   -- 213
      .choose "ret" (.lit 18446744073709551616),   -- 214
      .jmp 2776,   -- 215
      .br (.eq (.var "nr") (.sym "SYS_clone" 56)) 230,   -- 216
      .assign "p" (.var "a2"),   -- 217
      .assign "q" (.var "a3"),   -- 218
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))))) 228,   -- 219
      .choose "ret" (.lit 18446744073709551616),   -- 220
      .br (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 227,   -- 221
      .choose "left" (.lit 2),   -- 222
      .br (.ne (.var "left") (.lit 0)) 226,   -- 223
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 224
      .jmp 226,   -- 225
      .jmp 227,   -- 226
      .jmp 229,   -- 227
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 228
      .jmp 2776,   -- 229
      .br (.eq (.var "nr") (.sym "SYS_fork" 57)) 233,   -- 230
      .choose "ret" (.lit 18446744073709551616),   -- 231
      .jmp 2776,   -- 232
      .br (.eq (.var "nr") (.sym "SYS_vfork" 58)) 236,   -- 233
      .choose "ret" (.lit 18446744073709551616),   -- 234
      .jmp 2776,   -- 235
      .br (.eq (.var "nr") (.sym "SYS_kill" 62)) 239,   -- 236
      .choose "ret" (.lit 18446744073709551616),   -- 237
      .jmp 2776,   -- 238
      .br (.eq (.var "nr") (.sym "SYS_rt_sigaction" 13)) 260,   -- 239
      .assign "p" (.var "a1"),   -- 240
      .assign "q" (.var "a2"),   -- 241
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGACTION_LEN" 32)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGACTION_LEN" 32)) (.lit 1))))) 258,   -- 242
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
      .jmp 2776,   -- 259
      .br (.eq (.var "nr") (.sym "SYS_rt_sigprocmask" 14)) 281,   -- 260
      .assign "p" (.var "a1"),   -- 261
      .assign "q" (.var "a2"),   -- 262
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))))) 279,   -- 263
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
      .jmp 2776,   -- 280
      .br (.eq (.var "nr") (.sym "SYS_prlimit64" 302)) 302,   -- 281
      .assign "p" (.var "a2"),   -- 282
      .assign "q" (.var "a3"),   -- 283
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RLIMIT_LEN" 16)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RLIMIT_LEN" 16)) (.lit 1))))) 300,   -- 284
      .assign "left" (.lit 0),   -- 285
      .br (.ne (.var "p") (.lit 0)) 289,   -- 286
      .choose "left" (.lit 2),   -- 287
      .jmp 289,   -- 288
      .br (.ne (.var "left") (.lit 0)) 292,   -- 289
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 290
      .jmp 299,   -- 291
      .choose "ret" (.lit 18446744073709551616),   -- 292
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 299,   -- 293
      .choose "left" (.lit 2),   -- 294
      .br (.ne (.var "left") (.lit 0)) 298,   -- 295
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 296
      .jmp 298,   -- 297
      .jmp 299,   -- 298
      .jmp 301,   -- 299
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 300
      .jmp 2776,   -- 301
      .br (.eq (.var "nr") (.sym "SYS_clock_gettime" 228)) 315,   -- 302
      .assign "q" (.var "a1"),   -- 303
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 313,   -- 304
      .choose "ret" (.lit 18446744073709551616),   -- 305
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 312,   -- 306
      .choose "left" (.lit 2),   -- 307
      .br (.ne (.var "left") (.lit 0)) 311,   -- 308
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 309
      .jmp 311,   -- 310
      .jmp 312,   -- 311
      .jmp 314,   -- 312
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 313
      .jmp 2776,   -- 314
      .br (.eq (.var "nr") (.sym "SYS_nanosleep" 35)) 326,   -- 315
      .assign "p" (.var "a0"),   -- 316
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 324,   -- 317
      .choose "left" (.lit 2),   -- 318
      .br (.ne (.var "left") (.lit 0)) 322,   -- 319
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 320
      .jmp 323,   -- 321
      .choose "ret" (.lit 18446744073709551616),   -- 322
      .jmp 325,   -- 323
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 324
      .jmp 2776,   -- 325
      .br (.eq (.var "nr") (.sym "SYS_uname" 63)) 339,   -- 326
      .assign "q" (.var "a0"),   -- 327
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "UTS_LEN" 390)) (.lit 1))) 337,   -- 328
      .choose "ret" (.lit 18446744073709551616),   -- 329
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 336,   -- 330
      .choose "left" (.lit 2),   -- 331
      .br (.ne (.var "left") (.lit 0)) 335,   -- 332
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 333
      .jmp 335,   -- 334
      .jmp 336,   -- 335
      .jmp 338,   -- 336
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 337
      .jmp 2776,   -- 338
      .br (.and (.eq (.var "nr") (.sym "SYS_getrandom" 318)) (.lt (.mod (.var "a2") (.sym "GRND_FLAGS_WORD" 4294967296)) (.sym "GRND_FLAGS_END" 6))) 365,   -- 339
      .assign "p" (.var "a0"),   -- 340
      .assign "n" (.var "a1"),   -- 341
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 363,   -- 342
      .assign "i" (.lit 0),   -- 343
      .assign "left" (.lit 0),   -- 344
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 355,   -- 345
      .assign "k" (.sub (.var "n") (.var "i")),   -- 346
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 350,   -- 347
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 348
      .jmp 350,   -- 349
      .choose "left" (.lit 2),   -- 350
      .br (.eq (.var "left") (.lit 0)) 354,   -- 351
      .assign "i" (.add (.var "i") (.var "k")),   -- 352
      .jmp 354,   -- 353
      .jmp 345,   -- 354
      .br (.eq (.var "left") (.lit 0)) 358,   -- 355
      .assign "ret" (.var "n"),   -- 356
      .jmp 362,   -- 357
      .br (.eq (.var "i") (.lit 0)) 361,   -- 358
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 359
      .jmp 362,   -- 360
      .assign "ret" (.var "i"),   -- 361
      .jmp 364,   -- 362
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 363
      .jmp 2776,   -- 364
      .br (.eq (.var "nr") (.sym "SYS_arch_prctl" 158)) 381,   -- 365
      .br (.eq (.var "a0") (.sym "ARCH_GET_FS" 4099)) 379,   -- 366
      .assign "q" (.var "a1"),   -- 367
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 377,   -- 368
      .choose "ret" (.lit 18446744073709551616),   -- 369
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 376,   -- 370
      .choose "left" (.lit 2),   -- 371
      .br (.ne (.var "left") (.lit 0)) 375,   -- 372
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 373
      .jmp 375,   -- 374
      .jmp 376,   -- 375
      .jmp 378,   -- 376
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 377
      .jmp 380,   -- 378
      .choose "ret" (.lit 18446744073709551616),   -- 379
      .jmp 2776,   -- 380
      .br (.eq (.var "nr") (.sym "SYS_set_tid_address" 218)) 388,   -- 381
      .assign "p" (.var "a0"),   -- 382
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 385,   -- 383
      .jmp 386,   -- 384
      .assign "p" (.lit 0),   -- 385
      .choose "ret" (.lit 18446744073709551616),   -- 386
      .jmp 2776,   -- 387
      .br (.eq (.var "nr") (.sym "SYS_set_robust_list" 273)) 391,   -- 388
      .choose "ret" (.lit 18446744073709551616),   -- 389
      .jmp 2776,   -- 390
      .br (.eq (.var "nr") (.sym "SYS_brk" 12)) 394,   -- 391
      .choose "ret" (.lit 18446744073709551616),   -- 392
      .jmp 2776,   -- 393
      .br (.eq (.var "nr") (.sym "SYS_mmap" 9)) 397,   -- 394
      .choose "ret" (.lit 18446744073709551616),   -- 395
      .jmp 2776,   -- 396
      .br (.eq (.var "nr") (.sym "SYS_munmap" 11)) 400,   -- 397
      .choose "ret" (.lit 18446744073709551616),   -- 398
      .jmp 2776,   -- 399
      .br (.or (.eq (.var "nr") (.sym "SYS_madvise" 28)) (.eq (.var "nr") (.sym "SYS_msync" 26))) 403,   -- 400
      .choose "ret" (.lit 18446744073709551616),   -- 401
      .jmp 2776,   -- 402
      .br (.eq (.var "nr") (.sym "SYS_ioctl" 16)) 424,   -- 403
      .choose "n" (.add (.sym "SCRATCH_LEN" 512) (.lit 1)),   -- 404
      .br (.eq (.var "n") (.lit 0)) 408,   -- 405
      .choose "ret" (.lit 18446744073709551616),   -- 406
      .jmp 423,   -- 407
      .assign "p" (.var "a2"),   -- 408
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 422,   -- 409
      .choose "left" (.lit 2),   -- 410
      .br (.ne (.var "left") (.lit 0)) 414,   -- 411
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 412
      .jmp 421,   -- 413
      .choose "ret" (.lit 18446744073709551616),   -- 414
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 421,   -- 415
      .choose "left" (.lit 2),   -- 416
      .br (.ne (.var "left") (.lit 0)) 420,   -- 417
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 418
      .jmp 420,   -- 419
      .jmp 421,   -- 420
      .jmp 423,   -- 421
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 422
      .jmp 2776,   -- 423
      .br (.eq (.var "nr") (.sym "SYS_sched_yield" 24)) 427,   -- 424
      .choose "ret" (.lit 18446744073709551616),   -- 425
      .jmp 2776,   -- 426
      .br (.eq (.var "nr") (.sym "SYS_getuid" 102)) 430,   -- 427
      .choose "ret" (.lit 18446744073709551616),   -- 428
      .jmp 2776,   -- 429
      .br (.eq (.var "nr") (.sym "SYS_geteuid" 107)) 433,   -- 430
      .choose "ret" (.lit 18446744073709551616),   -- 431
      .jmp 2776,   -- 432
      .br (.eq (.var "nr") (.sym "SYS_getgid" 104)) 436,   -- 433
      .choose "ret" (.lit 18446744073709551616),   -- 434
      .jmp 2776,   -- 435
      .br (.eq (.var "nr") (.sym "SYS_getegid" 108)) 439,   -- 436
      .choose "ret" (.lit 18446744073709551616),   -- 437
      .jmp 2776,   -- 438
      .br (.eq (.var "nr") (.sym "SYS_sigaltstack" 131)) 460,   -- 439
      .assign "p" (.var "a0"),   -- 440
      .assign "q" (.var "a1"),   -- 441
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STACK_T_LEN" 24)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STACK_T_LEN" 24)) (.lit 1))))) 458,   -- 442
      .assign "left" (.lit 0),   -- 443
      .br (.ne (.var "p") (.lit 0)) 447,   -- 444
      .choose "left" (.lit 2),   -- 445
      .jmp 447,   -- 446
      .br (.ne (.var "left") (.lit 0)) 450,   -- 447
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 448
      .jmp 457,   -- 449
      .choose "ret" (.lit 18446744073709551616),   -- 450
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 457,   -- 451
      .choose "left" (.lit 2),   -- 452
      .br (.ne (.var "left") (.lit 0)) 456,   -- 453
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 454
      .jmp 456,   -- 455
      .jmp 457,   -- 456
      .jmp 459,   -- 457
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 458
      .jmp 2776,   -- 459
      .br (.eq (.var "nr") (.sym "SYS_rt_sigreturn" 15)) 481,   -- 460
      .choose "p" (.lit 18446744073709551616),   -- 461
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGFRAME_UC_LEN" 304)) (.lit 1))) 479,   -- 462
      .choose "left" (.lit 2),   -- 463
      .br (.ne (.var "left") (.lit 0)) 467,   -- 464
      .choose "ret" (.lit 18446744073709551616),   -- 465
      .jmp 478,   -- 466
      .choose "w" (.lit 18446744073709551616),   -- 467
      .br (.eq (.var "w") (.lit 0)) 470,   -- 468
      .jmp 474,   -- 469
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "FPSTATE_LEN" 512)) (.lit 1))) 473,   -- 470
      .choose "left" (.lit 2),   -- 471
      .jmp 474,   -- 472
      .assign "left" (.lit 1),   -- 473
      .br (.ne (.var "left") (.lit 0)) 477,   -- 474
      .choose "ret" (.lit 18446744073709551616),   -- 475
      .jmp 478,   -- 476
      .choose "ret" (.lit 18446744073709551616),   -- 477
      .jmp 480,   -- 478
      .choose "ret" (.lit 18446744073709551616),   -- 479
      .jmp 2776,   -- 480
      .br (.eq (.var "nr") (.sym "SYS_mprotect" 10)) 484,   -- 481
      .choose "ret" (.lit 18446744073709551616),   -- 482
      .jmp 2776,   -- 483
      .br (.eq (.var "nr") (.sym "SYS_futex" 202)) 505,   -- 484
      .br (.lt (.var "a0") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 488,   -- 485
      .assign "w" (.var "a0"),   -- 486
      .jmp 489,   -- 487
      .assign "w" (.mod (.var "a0") (.lit 4)),   -- 488
      .br (.and (.lt (.mod (.var "a1") (.sym "INT_ARG_SPAN" 4294967296)) (.lit 512)) (.or (.eq (.mod (.mod (.var "a1") (.sym "INT_ARG_SPAN" 4294967296)) (.sym "FUTEX_PRIVATE_FLAG" 128)) (.sym "FUTEX_WAIT" 0)) (.eq (.mod (.mod (.var "a1") (.sym "INT_ARG_SPAN" 4294967296)) (.sym "FUTEX_PRIVATE_FLAG" 128)) (.sym "FUTEX_WAIT_BITSET" 9)))) 492,   -- 489
      .assign "p" (.var "a3"),   -- 490
      .jmp 493,   -- 491
      .assign "p" (.lit 0),   -- 492
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 503,   -- 493
      .assign "left" (.lit 0),   -- 494
      .br (.ne (.var "p") (.lit 0)) 498,   -- 495
      .choose "left" (.lit 2),   -- 496
      .jmp 498,   -- 497
      .br (.ne (.var "left") (.lit 0)) 501,   -- 498
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 499
      .jmp 502,   -- 500
      .choose "ret" (.lit 18446744073709551616),   -- 501
      .jmp 504,   -- 502
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 503
      .jmp 2776,   -- 504
      .br (.eq (.var "nr") (.sym "SYS_tkill" 200)) 508,   -- 505
      .choose "ret" (.lit 18446744073709551616),   -- 506
      .jmp 2776,   -- 507
      .br (.eq (.var "nr") (.sym "SYS_tgkill" 234)) 511,   -- 508
      .choose "ret" (.lit 18446744073709551616),   -- 509
      .jmp 2776,   -- 510
      .br (.eq (.var "nr") (.sym "SYS_clock_nanosleep" 230)) 522,   -- 511
      .assign "p" (.var "a2"),   -- 512
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1))) 520,   -- 513
      .choose "left" (.lit 2),   -- 514
      .br (.ne (.var "left") (.lit 0)) 518,   -- 515
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 516
      .jmp 519,   -- 517
      .choose "ret" (.lit 18446744073709551616),   -- 518
      .jmp 521,   -- 519
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 520
      .jmp 2776,   -- 521
      .br (.eq (.var "nr") (.sym "SYS_read" 0)) 530,   -- 522
      .assign "p" (.var "a1"),   -- 523
      .assign "n" (.var "a2"),   -- 524
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 528,   -- 525
      .choose "ret" (.lit 18446744073709551616),   -- 526
      .jmp 529,   -- 527
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 528
      .jmp 2776,   -- 529
      .br (.eq (.var "nr") (.sym "SYS_readv" 19)) 576,   -- 530
      .assign "v" (.var "a1"),   -- 531
      .assign "c" (.var "a2"),   -- 532
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 574,   -- 533
      .assign "j" (.lit 0),   -- 534
      .assign "tot" (.lit 0),   -- 535
      .assign "ok" (.lit 1),   -- 536
      .assign "ret" (.lit 0),   -- 537
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 567,   -- 538
      .choose "left" (.lit 2),   -- 539
      .choose "w" (.lit 18446744073709551616),   -- 540
      .br (.ne (.var "left") (.lit 0)) 545,   -- 541
      .assign "ok" (.lit 0),   -- 542
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 543
      .jmp 566,   -- 544
      .assign "p" (.var "w"),   -- 545
      .choose "left" (.lit 2),   -- 546
      .choose "w" (.lit 18446744073709551616),   -- 547
      .br (.ne (.var "left") (.lit 0)) 552,   -- 548
      .assign "ok" (.lit 0),   -- 549
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 550
      .jmp 566,   -- 551
      .assign "n" (.var "w"),   -- 552
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 564,   -- 553
      .choose "ret" (.lit 18446744073709551616),   -- 554
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 562,   -- 555
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 556
      .br (.ne (.var "ret") (.var "n")) 560,   -- 557
      .assign "ok" (.lit 0),   -- 558
      .jmp 560,   -- 559
      .assign "j" (.add (.var "j") (.lit 1)),   -- 560
      .jmp 563,   -- 561
      .assign "ok" (.lit 0),   -- 562
      .jmp 566,   -- 563
      .assign "ok" (.lit 0),   -- 564
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 565
      .jmp 538,   -- 566
      .br (.ne (.var "tot") (.lit 0)) 570,   -- 567
      .assign "ret" (.var "tot"),   -- 568
      .jmp 573,   -- 569
      .br (.eq (.var "ok") (.lit 1)) 573,   -- 570
      .assign "ret" (.lit 0),   -- 571
      .jmp 573,   -- 572
      .jmp 575,   -- 573
      .choose "ret" (.lit 18446744073709551616),   -- 574
      .jmp 2776,   -- 575
      .br (.eq (.var "nr") (.sym "SYS_open" 2)) 587,   -- 576
      .assign "p" (.var "a0"),   -- 577
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 585,   -- 578
      .choose "left" (.lit 2),   -- 579
      .br (.ne (.var "left") (.lit 0)) 583,   -- 580
      .assign "ret" (.var "left"),   -- 581
      .jmp 584,   -- 582
      .choose "ret" (.lit 18446744073709551616),   -- 583
      .jmp 586,   -- 584
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 585
      .jmp 2776,   -- 586
      .br (.eq (.var "nr") (.sym "SYS_openat" 257)) 598,   -- 587
      .assign "p" (.var "a1"),   -- 588
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 596,   -- 589
      .choose "left" (.lit 2),   -- 590
      .br (.ne (.var "left") (.lit 0)) 594,   -- 591
      .assign "ret" (.var "left"),   -- 592
      .jmp 595,   -- 593
      .choose "ret" (.lit 18446744073709551616),   -- 594
      .jmp 597,   -- 595
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 596
      .jmp 2776,   -- 597
      .br (.eq (.var "nr") (.sym "SYS_close" 3)) 601,   -- 598
      .choose "ret" (.lit 18446744073709551616),   -- 599
      .jmp 2776,   -- 600
      .br (.eq (.var "nr") (.sym "SYS_lseek" 8)) 604,   -- 601
      .choose "ret" (.lit 18446744073709551616),   -- 602
      .jmp 2776,   -- 603
      .br (.eq (.var "nr") (.sym "SYS_fstat" 5)) 617,   -- 604
      .assign "q" (.var "a1"),   -- 605
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 615,   -- 606
      .choose "ret" (.lit 18446744073709551616),   -- 607
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 614,   -- 608
      .choose "left" (.lit 2),   -- 609
      .br (.ne (.var "left") (.lit 0)) 613,   -- 610
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 611
      .jmp 613,   -- 612
      .jmp 614,   -- 613
      .jmp 616,   -- 614
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 615
      .jmp 2776,   -- 616
      .br (.eq (.var "nr") (.sym "SYS_stat" 4)) 638,   -- 617
      .assign "p" (.var "a0"),   -- 618
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 636,   -- 619
      .choose "left" (.lit 2),   -- 620
      .br (.ne (.var "left") (.lit 0)) 624,   -- 621
      .assign "ret" (.var "left"),   -- 622
      .jmp 635,   -- 623
      .assign "q" (.var "a1"),   -- 624
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 634,   -- 625
      .choose "ret" (.lit 18446744073709551616),   -- 626
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 633,   -- 627
      .choose "left" (.lit 2),   -- 628
      .br (.ne (.var "left") (.lit 0)) 632,   -- 629
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 630
      .jmp 632,   -- 631
      .jmp 633,   -- 632
      .jmp 635,   -- 633
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 634
      .jmp 637,   -- 635
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 636
      .jmp 2776,   -- 637
      .br (.eq (.var "nr") (.sym "SYS_lstat" 6)) 659,   -- 638
      .assign "p" (.var "a0"),   -- 639
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 657,   -- 640
      .choose "left" (.lit 2),   -- 641
      .br (.ne (.var "left") (.lit 0)) 645,   -- 642
      .assign "ret" (.var "left"),   -- 643
      .jmp 656,   -- 644
      .assign "q" (.var "a1"),   -- 645
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 655,   -- 646
      .choose "ret" (.lit 18446744073709551616),   -- 647
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 654,   -- 648
      .choose "left" (.lit 2),   -- 649
      .br (.ne (.var "left") (.lit 0)) 653,   -- 650
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 651
      .jmp 653,   -- 652
      .jmp 654,   -- 653
      .jmp 656,   -- 654
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 655
      .jmp 658,   -- 656
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 657
      .jmp 2776,   -- 658
      .br (.eq (.var "nr") (.sym "SYS_newfstatat" 262)) 680,   -- 659
      .assign "p" (.var "a1"),   -- 660
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 678,   -- 661
      .choose "left" (.lit 2),   -- 662
      .br (.ne (.var "left") (.lit 0)) 666,   -- 663
      .assign "ret" (.var "left"),   -- 664
      .jmp 677,   -- 665
      .assign "q" (.var "a2"),   -- 666
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STAT_LEN" 144)) (.lit 1))) 676,   -- 667
      .choose "ret" (.lit 18446744073709551616),   -- 668
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 675,   -- 669
      .choose "left" (.lit 2),   -- 670
      .br (.ne (.var "left") (.lit 0)) 674,   -- 671
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 672
      .jmp 674,   -- 673
      .jmp 675,   -- 674
      .jmp 677,   -- 675
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 676
      .jmp 679,   -- 677
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 678
      .jmp 2776,   -- 679
      .br (.eq (.var "nr") (.sym "SYS_getdents64" 217)) 688,   -- 680
      .assign "p" (.var "a1"),   -- 681
      .assign "n" (.var "a2"),   -- 682
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 686,   -- 683
      .choose "ret" (.lit 18446744073709551616),   -- 684
      .jmp 687,   -- 685
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 686
      .jmp 2776,   -- 687
      .br (.eq (.var "nr") (.sym "SYS_dup" 32)) 691,   -- 688
      .choose "ret" (.lit 18446744073709551616),   -- 689
      .jmp 2776,   -- 690
      .br (.eq (.var "nr") (.sym "SYS_dup2" 33)) 694,   -- 691
      .choose "ret" (.lit 18446744073709551616),   -- 692
      .jmp 2776,   -- 693
      .br (.eq (.var "nr") (.sym "SYS_dup3" 292)) 697,   -- 694
      .choose "ret" (.lit 18446744073709551616),   -- 695
      .jmp 2776,   -- 696
      .br (.and (.eq (.var "nr") (.sym "SYS_fcntl" 72)) (.and (.ne (.var "a1") (.sym "F_GETLK" 5)) (.and (.ne (.var "a1") (.sym "F_SETLK" 6)) (.ne (.var "a1") (.sym "F_SETLKW" 7))))) 700,   -- 697
      .choose "ret" (.lit 18446744073709551616),   -- 698
      .jmp 2776,   -- 699
      .br (.eq (.var "nr") (.sym "SYS_access" 21)) 711,   -- 700
      .assign "p" (.var "a0"),   -- 701
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 709,   -- 702
      .choose "left" (.lit 2),   -- 703
      .br (.ne (.var "left") (.lit 0)) 707,   -- 704
      .assign "ret" (.var "left"),   -- 705
      .jmp 708,   -- 706
      .choose "ret" (.lit 18446744073709551616),   -- 707
      .jmp 710,   -- 708
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 709
      .jmp 2776,   -- 710
      .br (.eq (.var "nr") (.sym "SYS_faccessat" 269)) 722,   -- 711
      .assign "p" (.var "a1"),   -- 712
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 720,   -- 713
      .choose "left" (.lit 2),   -- 714
      .br (.ne (.var "left") (.lit 0)) 718,   -- 715
      .assign "ret" (.var "left"),   -- 716
      .jmp 719,   -- 717
      .choose "ret" (.lit 18446744073709551616),   -- 718
      .jmp 721,   -- 719
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 720
      .jmp 2776,   -- 721
      .br (.eq (.var "nr") (.sym "SYS_getcwd" 79)) 742,   -- 722
      .assign "q" (.var "a0"),   -- 723
      .assign "n" (.var "a1"),   -- 724
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 728,   -- 725
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 726
      .jmp 728,   -- 727
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 740,   -- 728
      .choose "left" (.lit 2),   -- 729
      .choose "len" (.add (.var "n") (.lit 1)),   -- 730
      .br (.ne (.var "left") (.lit 0)) 734,   -- 731
      .assign "ret" (.var "left"),   -- 732
      .jmp 739,   -- 733
      .choose "left" (.lit 2),   -- 734
      .br (.ne (.var "left") (.lit 0)) 738,   -- 735
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 736
      .jmp 739,   -- 737
      .assign "ret" (.var "len"),   -- 738
      .jmp 741,   -- 739
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 740
      .jmp 2776,   -- 741
      .br (.eq (.var "nr") (.sym "SYS_chdir" 80)) 753,   -- 742
      .assign "p" (.var "a0"),   -- 743
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 751,   -- 744
      .choose "left" (.lit 2),   -- 745
      .br (.ne (.var "left") (.lit 0)) 749,   -- 746
      .assign "ret" (.var "left"),   -- 747
      .jmp 750,   -- 748
      .choose "ret" (.lit 18446744073709551616),   -- 749
      .jmp 752,   -- 750
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 751
      .jmp 2776,   -- 752
      .br (.eq (.var "nr") (.sym "SYS_readlinkat" 267)) 786,   -- 753
      .assign "q" (.var "a2"),   -- 754
      .assign "n" (.mod (.var "a3") (.sym "INT_ARG_SPAN" 4294967296)),   -- 755
      .br (.or (.eq (.var "n") (.lit 0)) (.lt (.sym "INT_ARG_MAX" 2147483647) (.var "n"))) 759,   -- 756
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 757
      .jmp 785,   -- 758
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 762,   -- 759
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 760
      .jmp 762,   -- 761
      .assign "p" (.var "a1"),   -- 762
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 784,   -- 763
      .choose "left" (.lit 2),   -- 764
      .br (.ne (.var "left") (.lit 0)) 768,   -- 765
      .assign "ret" (.var "left"),   -- 766
      .jmp 783,   -- 767
      .choose "len" (.lit 18446744073709551616),   -- 768
      .br (.lt (.var "len") (.sym "ERR_FIRST" 18446744073709547521)) 782,   -- 769
      .br (.lt (.var "n") (.var "len")) 773,   -- 770
      .assign "len" (.var "n"),   -- 771
      .jmp 773,   -- 772
      .br (.and (.lt (.var "len") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "len")) (.lit 1)))) 780,   -- 773
      .choose "left" (.lit 2),   -- 774
      .br (.ne (.var "left") (.lit 0)) 778,   -- 775
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 776
      .jmp 779,   -- 777
      .assign "ret" (.var "len"),   -- 778
      .jmp 781,   -- 779
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 780
      .jmp 783,   -- 781
      .assign "ret" (.var "len"),   -- 782
      .jmp 785,   -- 783
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 784
      .jmp 2776,   -- 785
      .br (.eq (.var "nr") (.sym "SYS_readlink" 89)) 819,   -- 786
      .assign "q" (.var "a1"),   -- 787
      .assign "n" (.mod (.var "a2") (.sym "INT_ARG_SPAN" 4294967296)),   -- 788
      .br (.or (.eq (.var "n") (.lit 0)) (.lt (.sym "INT_ARG_MAX" 2147483647) (.var "n"))) 792,   -- 789
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 790
      .jmp 818,   -- 791
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 795,   -- 792
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 793
      .jmp 795,   -- 794
      .assign "p" (.var "a0"),   -- 795
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 817,   -- 796
      .choose "left" (.lit 2),   -- 797
      .br (.ne (.var "left") (.lit 0)) 801,   -- 798
      .assign "ret" (.var "left"),   -- 799
      .jmp 816,   -- 800
      .choose "len" (.lit 18446744073709551616),   -- 801
      .br (.lt (.var "len") (.sym "ERR_FIRST" 18446744073709547521)) 815,   -- 802
      .br (.lt (.var "n") (.var "len")) 806,   -- 803
      .assign "len" (.var "n"),   -- 804
      .jmp 806,   -- 805
      .br (.and (.lt (.var "len") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "len")) (.lit 1)))) 813,   -- 806
      .choose "left" (.lit 2),   -- 807
      .br (.ne (.var "left") (.lit 0)) 811,   -- 808
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 809
      .jmp 812,   -- 810
      .assign "ret" (.var "len"),   -- 811
      .jmp 814,   -- 812
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 813
      .jmp 816,   -- 814
      .assign "ret" (.var "len"),   -- 815
      .jmp 818,   -- 816
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 817
      .jmp 2776,   -- 818
      .br (.eq (.var "nr") (.sym "SYS_pipe2" 293)) 832,   -- 819
      .assign "q" (.var "a0"),   -- 820
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 830,   -- 821
      .choose "ret" (.lit 18446744073709551616),   -- 822
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 829,   -- 823
      .choose "left" (.lit 2),   -- 824
      .br (.ne (.var "left") (.lit 0)) 828,   -- 825
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 826
      .jmp 828,   -- 827
      .jmp 829,   -- 828
      .jmp 831,   -- 829
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 830
      .jmp 2776,   -- 831
      .br (.eq (.var "nr") (.sym "SYS_pipe" 22)) 845,   -- 832
      .assign "q" (.var "a0"),   -- 833
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 843,   -- 834
      .choose "ret" (.lit 18446744073709551616),   -- 835
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 842,   -- 836
      .choose "left" (.lit 2),   -- 837
      .br (.ne (.var "left") (.lit 0)) 841,   -- 838
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 839
      .jmp 841,   -- 840
      .jmp 842,   -- 841
      .jmp 844,   -- 842
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 843
      .jmp 2776,   -- 844
      .br (.eq (.var "nr") (.sym "SYS_poll" 7)) 853,   -- 845
      .assign "p" (.var "a0"),   -- 846
      .assign "n" (.mul (.var "a1") (.lit 8)),   -- 847
      .br (.and (.lt (.var "a1") (.add (.sym "POLL_MAX_FDS" 1024) (.lit 1))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 851,   -- 848
      .choose "ret" (.lit 18446744073709551616),   -- 849
      .jmp 852,   -- 850
      .choose "ret" (.lit 18446744073709551616),   -- 851
      .jmp 2776,   -- 852
      .br (.eq (.var "nr") (.sym "SYS_setpgid" 109)) 856,   -- 853
      .choose "ret" (.lit 18446744073709551616),   -- 854
      .jmp 2776,   -- 855
      .br (.eq (.var "nr") (.sym "SYS_getpgid" 121)) 859,   -- 856
      .choose "ret" (.lit 18446744073709551616),   -- 857
      .jmp 2776,   -- 858
      .br (.eq (.var "nr") (.sym "SYS_getpgrp" 111)) 862,   -- 859
      .choose "ret" (.lit 18446744073709551616),   -- 860
      .jmp 2776,   -- 861
      .br (.eq (.var "nr") (.sym "SYS_setsid" 112)) 865,   -- 862
      .choose "ret" (.lit 18446744073709551616),   -- 863
      .jmp 2776,   -- 864
      .br (.eq (.var "nr") (.sym "SYS_getsid" 124)) 868,   -- 865
      .choose "ret" (.lit 18446744073709551616),   -- 866
      .jmp 2776,   -- 867
      .br (.eq (.var "nr") (.sym "SYS_pause" 34)) 871,   -- 868
      .choose "ret" (.lit 18446744073709551616),   -- 869
      .jmp 2776,   -- 870
      .br (.eq (.var "nr") (.sym "SYS_rt_sigsuspend" 130)) 882,   -- 871
      .assign "p" (.var "a0"),   -- 872
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 880,   -- 873
      .choose "left" (.lit 2),   -- 874
      .br (.ne (.var "left") (.lit 0)) 878,   -- 875
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 876
      .jmp 879,   -- 877
      .choose "ret" (.lit 18446744073709551616),   -- 878
      .jmp 881,   -- 879
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 880
      .jmp 2776,   -- 881
      .br (.or (.eq (.var "nr") (.sym "SYS_select" 23)) (.eq (.var "nr") (.sym "SYS_pselect6" 270))) 1036,   -- 882
      .assign "ok" (.lit 1),   -- 883
      .assign "t0" (.lit 0),   -- 884
      .assign "t1" (.lit 0),   -- 885
      .assign "m" (.lit 0),   -- 886
      .assign "v" (.lit 0),   -- 887
      .assign "c" (.lit 0),   -- 888
      .br (.eq (.var "nr") (.sym "SYS_pselect6" 270)) 914,   -- 889
      .assign "p" (.var "a5"),   -- 890
      .br (.ne (.var "p") (.lit 0)) 913,   -- 891
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 910,   -- 892
      .assign "q" (.var "p"),   -- 893
      .choose "left" (.lit 2),   -- 894
      .choose "w" (.lit 18446744073709551616),   -- 895
      .br (.ne (.var "left") (.lit 0)) 900,   -- 896
      .assign "ok" (.lit 0),   -- 897
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 898
      .jmp 909,   -- 899
      .assign "v" (.var "w"),   -- 900
      .assign "q" (.add (.var "p") (.lit 8)),   -- 901
      .choose "left" (.lit 2),   -- 902
      .choose "w" (.lit 18446744073709551616),   -- 903
      .br (.ne (.var "left") (.lit 0)) 908,   -- 904
      .assign "ok" (.lit 0),   -- 905
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 906
      .jmp 909,   -- 907
      .assign "c" (.var "w"),   -- 908
      .jmp 912,   -- 909
      .assign "ok" (.lit 0),   -- 910
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 911
      .jmp 913,   -- 912
      .jmp 914,   -- 913
      .br (.eq (.var "ok") (.lit 1)) 939,   -- 914
      .assign "p" (.var "a4"),   -- 915
      .br (.ne (.var "p") (.lit 0)) 938,   -- 916
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 935,   -- 917
      .assign "q" (.var "p"),   -- 918
      .choose "left" (.lit 2),   -- 919
      .choose "w" (.lit 18446744073709551616),   -- 920
      .br (.ne (.var "left") (.lit 0)) 925,   -- 921
      .assign "ok" (.lit 0),   -- 922
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 923
      .jmp 934,   -- 924
      .assign "t0" (.var "w"),   -- 925
      .assign "q" (.add (.var "p") (.lit 8)),   -- 926
      .choose "left" (.lit 2),   -- 927
      .choose "w" (.lit 18446744073709551616),   -- 928
      .br (.ne (.var "left") (.lit 0)) 933,   -- 929
      .assign "ok" (.lit 0),   -- 930
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 931
      .jmp 934,   -- 932
      .assign "t1" (.var "w"),   -- 933
      .jmp 937,   -- 934
      .assign "ok" (.lit 0),   -- 935
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 936
      .jmp 938,   -- 937
      .jmp 939,   -- 938
      .br (.eq (.var "ok") (.lit 1)) 960,   -- 939
      .br (.ne (.var "v") (.lit 0)) 959,   -- 940
      .br (.ne (.var "c") (.sym "SIGSET_LEN" 8)) 945,   -- 941
      .assign "ok" (.lit 0),   -- 942
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 943
      .jmp 958,   -- 944
      .assign "p" (.var "v"),   -- 945
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 956,   -- 946
      .assign "q" (.var "p"),   -- 947
      .choose "left" (.lit 2),   -- 948
      .choose "w" (.lit 18446744073709551616),   -- 949
      .br (.ne (.var "left") (.lit 0)) 954,   -- 950
      .assign "ok" (.lit 0),   -- 951
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 952
      .jmp 955,   -- 953
      .assign "m" (.var "w"),   -- 954
      .jmp 958,   -- 955
      .assign "ok" (.lit 0),   -- 956
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 957
      .jmp 959,   -- 958
      .jmp 960,   -- 959
      .br (.eq (.var "ok") (.lit 1)) 1035,   -- 960
      .choose "n" (.add (.sym "SEL_SET_BYTES" 128) (.lit 1)),   -- 961
      .br (.eq (.var "ok") (.lit 1)) 976,   -- 962
      .assign "p" (.var "a1"),   -- 963
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 975,   -- 964
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 972,   -- 965
      .choose "left" (.lit 2),   -- 966
      .br (.ne (.var "left") (.lit 0)) 971,   -- 967
      .assign "ok" (.lit 0),   -- 968
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 969
      .jmp 971,   -- 970
      .jmp 974,   -- 971
      .assign "ok" (.lit 0),   -- 972
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 973
      .jmp 975,   -- 974
      .jmp 976,   -- 975
      .br (.eq (.var "ok") (.lit 1)) 990,   -- 976
      .assign "p" (.var "a2"),   -- 977
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 989,   -- 978
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 986,   -- 979
      .choose "left" (.lit 2),   -- 980
      .br (.ne (.var "left") (.lit 0)) 985,   -- 981
      .assign "ok" (.lit 0),   -- 982
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 983
      .jmp 985,   -- 984
      .jmp 988,   -- 985
      .assign "ok" (.lit 0),   -- 986
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 987
      .jmp 989,   -- 988
      .jmp 990,   -- 989
      .br (.eq (.var "ok") (.lit 1)) 1004,   -- 990
      .assign "p" (.var "a3"),   -- 991
      .br (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) 1003,   -- 992
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1000,   -- 993
      .choose "left" (.lit 2),   -- 994
      .br (.ne (.var "left") (.lit 0)) 999,   -- 995
      .assign "ok" (.lit 0),   -- 996
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 997
      .jmp 999,   -- 998
      .jmp 1002,   -- 999
      .assign "ok" (.lit 0),   -- 1000
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1001
      .jmp 1003,   -- 1002
      .jmp 1004,   -- 1003
      .br (.eq (.var "ok") (.lit 1)) 1034,   -- 1004
      .choose "ret" (.lit 18446744073709551616),   -- 1005
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1029,   -- 1006
      .assign "p" (.var "a1"),   -- 1007
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 1014,   -- 1008
      .choose "left" (.lit 2),   -- 1009
      .br (.ne (.var "left") (.lit 0)) 1013,   -- 1010
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1011
      .jmp 1013,   -- 1012
      .jmp 1014,   -- 1013
      .assign "p" (.var "a2"),   -- 1014
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 1021,   -- 1015
      .choose "left" (.lit 2),   -- 1016
      .br (.ne (.var "left") (.lit 0)) 1020,   -- 1017
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1018
      .jmp 1020,   -- 1019
      .jmp 1021,   -- 1020
      .assign "p" (.var "a3"),   -- 1021
      .br (.and (.and (.ne (.var "p") (.lit 0)) (.ne (.var "n") (.lit 0))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 1028,   -- 1022
      .choose "left" (.lit 2),   -- 1023
      .br (.ne (.var "left") (.lit 0)) 1027,   -- 1024
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1025
      .jmp 1027,   -- 1026
      .jmp 1028,   -- 1027
      .jmp 1029,   -- 1028
      .assign "q" (.var "a4"),   -- 1029
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 1033,   -- 1030
      .choose "left" (.lit 2),   -- 1031
      .jmp 1033,   -- 1032
      .jmp 1034,   -- 1033
      .jmp 1035,   -- 1034
      .jmp 2776,   -- 1035
      .br (.eq (.var "nr") (.sym "SYS_ppoll" 271)) 1101,   -- 1036
      .assign "ok" (.lit 1),   -- 1037
      .assign "t0" (.lit 0),   -- 1038
      .assign "t1" (.lit 0),   -- 1039
      .assign "m" (.lit 0),   -- 1040
      .assign "v" (.lit 0),   -- 1041
      .assign "c" (.lit 0),   -- 1042
      .assign "p" (.var "a2"),   -- 1043
      .br (.ne (.var "p") (.lit 0)) 1066,   -- 1044
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 1063,   -- 1045
      .assign "q" (.var "p"),   -- 1046
      .choose "left" (.lit 2),   -- 1047
      .choose "w" (.lit 18446744073709551616),   -- 1048
      .br (.ne (.var "left") (.lit 0)) 1053,   -- 1049
      .assign "ok" (.lit 0),   -- 1050
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1051
      .jmp 1062,   -- 1052
      .assign "t0" (.var "w"),   -- 1053
      .assign "q" (.add (.var "p") (.lit 8)),   -- 1054
      .choose "left" (.lit 2),   -- 1055
      .choose "w" (.lit 18446744073709551616),   -- 1056
      .br (.ne (.var "left") (.lit 0)) 1061,   -- 1057
      .assign "ok" (.lit 0),   -- 1058
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1059
      .jmp 1062,   -- 1060
      .assign "t1" (.var "w"),   -- 1061
      .jmp 1065,   -- 1062
      .assign "ok" (.lit 0),   -- 1063
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1064
      .jmp 1066,   -- 1065
      .br (.eq (.var "ok") (.lit 1)) 1088,   -- 1066
      .assign "v" (.var "a3"),   -- 1067
      .br (.ne (.var "v") (.lit 0)) 1087,   -- 1068
      .br (.ne (.var "a4") (.sym "SIGSET_LEN" 8)) 1073,   -- 1069
      .assign "ok" (.lit 0),   -- 1070
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1071
      .jmp 1086,   -- 1072
      .assign "p" (.var "v"),   -- 1073
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 1084,   -- 1074
      .assign "q" (.var "p"),   -- 1075
      .choose "left" (.lit 2),   -- 1076
      .choose "w" (.lit 18446744073709551616),   -- 1077
      .br (.ne (.var "left") (.lit 0)) 1082,   -- 1078
      .assign "ok" (.lit 0),   -- 1079
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1080
      .jmp 1083,   -- 1081
      .assign "m" (.var "w"),   -- 1082
      .jmp 1086,   -- 1083
      .assign "ok" (.lit 0),   -- 1084
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1085
      .jmp 1087,   -- 1086
      .jmp 1088,   -- 1087
      .br (.eq (.var "ok") (.lit 1)) 1100,   -- 1088
      .assign "p" (.var "a0"),   -- 1089
      .assign "n" (.mul (.var "a1") (.lit 8)),   -- 1090
      .br (.and (.lt (.var "a1") (.add (.sym "POLL_MAX_FDS" 1024) (.lit 1))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 1098,   -- 1091
      .choose "ret" (.lit 18446744073709551616),   -- 1092
      .assign "q" (.var "a2"),   -- 1093
      .br (.and (.ne (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 1097,   -- 1094
      .choose "left" (.lit 2),   -- 1095
      .jmp 1097,   -- 1096
      .jmp 1099,   -- 1097
      .choose "ret" (.lit 18446744073709551616),   -- 1098
      .jmp 1100,   -- 1099
      .jmp 2776,   -- 1100
      .br (.eq (.var "nr") (.sym "SYS_sched_getaffinity" 204)) 1118,   -- 1101
      .assign "q" (.var "a2"),   -- 1102
      .choose "ret" (.lit 18446744073709551616),   -- 1103
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1117,   -- 1104
      .assign "n" (.var "ret"),   -- 1105
      .br (.lt (.sym "CPUMASK_LEN" 32) (.var "n")) 1109,   -- 1106
      .assign "n" (.sym "CPUMASK_LEN" 32),   -- 1107
      .jmp 1109,   -- 1108
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1115,   -- 1109
      .choose "left" (.lit 2),   -- 1110
      .br (.ne (.var "left") (.lit 0)) 1114,   -- 1111
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1112
      .jmp 1114,   -- 1113
      .jmp 1116,   -- 1114
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1115
      .jmp 1117,   -- 1116
      .jmp 2776,   -- 1117
      .br (.eq (.var "nr") (.sym "SYS_getrandom" 318)) 1121,   -- 1118
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1119
      .jmp 2776,   -- 1120
      .br (.eq (.var "nr") (.sym "SYS_eventfd2" 290)) 1124,   -- 1121
      .choose "ret" (.lit 18446744073709551616),   -- 1122
      .jmp 2776,   -- 1123
      .br (.eq (.var "nr") (.sym "SYS_epoll_create1" 291)) 1127,   -- 1124
      .choose "ret" (.lit 18446744073709551616),   -- 1125
      .jmp 2776,   -- 1126
      .br (.eq (.var "nr") (.sym "SYS_epoll_ctl" 233)) 1141,   -- 1127
      .assign "p" (.var "a3"),   -- 1128
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EPOLL_EVENT_LEN" 12)) (.lit 1)))) 1139,   -- 1129
      .assign "left" (.lit 0),   -- 1130
      .br (.ne (.var "p") (.lit 0)) 1134,   -- 1131
      .choose "left" (.lit 2),   -- 1132
      .jmp 1134,   -- 1133
      .br (.ne (.var "left") (.lit 0)) 1137,   -- 1134
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1135
      .jmp 1138,   -- 1136
      .choose "ret" (.lit 18446744073709551616),   -- 1137
      .jmp 1140,   -- 1138
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1139
      .jmp 2776,   -- 1140
      .br (.or (.eq (.var "nr") (.sym "SYS_epoll_wait" 232)) (.eq (.var "nr") (.sym "SYS_epoll_pwait" 281))) 1183,   -- 1141
      .assign "ok" (.lit 1),   -- 1142
      .assign "t0" (.lit 0),   -- 1143
      .assign "t1" (.lit 0),   -- 1144
      .assign "m" (.lit 0),   -- 1145
      .assign "v" (.lit 0),   -- 1146
      .assign "c" (.lit 0),   -- 1147
      .br (.eq (.var "nr") (.sym "SYS_epoll_pwait" 281)) 1170,   -- 1148
      .assign "v" (.var "a4"),   -- 1149
      .br (.ne (.var "v") (.lit 0)) 1169,   -- 1150
      .br (.ne (.var "a5") (.sym "SIGSET_LEN" 8)) 1155,   -- 1151
      .assign "ok" (.lit 0),   -- 1152
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1153
      .jmp 1168,   -- 1154
      .assign "p" (.var "v"),   -- 1155
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SIGSET_LEN" 8)) (.lit 1))) 1166,   -- 1156
      .assign "q" (.var "p"),   -- 1157
      .choose "left" (.lit 2),   -- 1158
      .choose "w" (.lit 18446744073709551616),   -- 1159
      .br (.ne (.var "left") (.lit 0)) 1164,   -- 1160
      .assign "ok" (.lit 0),   -- 1161
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1162
      .jmp 1165,   -- 1163
      .assign "m" (.var "w"),   -- 1164
      .jmp 1168,   -- 1165
      .assign "ok" (.lit 0),   -- 1166
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1167
      .jmp 1169,   -- 1168
      .jmp 1170,   -- 1169
      .br (.eq (.var "ok") (.lit 1)) 1182,   -- 1170
      .assign "p" (.var "a1"),   -- 1171
      .assign "c" (.var "a2"),   -- 1172
      .br (.lt (.sym "EPOLL_WATCH_MAX" 64) (.var "c")) 1176,   -- 1173
      .assign "c" (.sym "EPOLL_WATCH_MAX" 64),   -- 1174
      .jmp 1176,   -- 1175
      .assign "n" (.mul (.var "c") (.sym "EPOLL_EVENT_LEN" 12)),   -- 1176
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1180,   -- 1177
      .choose "ret" (.lit 18446744073709551616),   -- 1178
      .jmp 1181,   -- 1179
      .choose "ret" (.lit 18446744073709551616),   -- 1180
      .jmp 1182,   -- 1181
      .jmp 2776,   -- 1182
      .br (.eq (.var "nr") (.sym "SYS_wait4" 61)) 1206,   -- 1183
      .assign "p" (.var "a1"),   -- 1184
      .assign "q" (.var "a3"),   -- 1185
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 1204,   -- 1186
      .choose "ret" (.lit 18446744073709551616),   -- 1187
      .br (.and (.ne (.var "p") (.lit 0)) (.and (.ne (.var "ret") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)))) 1194,   -- 1188
      .choose "left" (.lit 2),   -- 1189
      .br (.ne (.var "left") (.lit 0)) 1193,   -- 1190
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1191
      .jmp 1193,   -- 1192
      .jmp 1194,   -- 1193
      .br (.and (.ne (.var "ret") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 1203,   -- 1194
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RUSAGE_LEN" 144)) (.lit 1))) 1201,   -- 1195
      .choose "left" (.lit 2),   -- 1196
      .br (.ne (.var "left") (.lit 0)) 1200,   -- 1197
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1198
      .jmp 1200,   -- 1199
      .jmp 1202,   -- 1200
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1201
      .jmp 1203,   -- 1202
      .jmp 1205,   -- 1203
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1204
      .jmp 2776,   -- 1205
      .br (.eq (.var "nr") (.sym "SYS_getrusage" 98)) 1219,   -- 1206
      .assign "q" (.var "a1"),   -- 1207
      .choose "ret" (.lit 18446744073709551616),   -- 1208
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1218,   -- 1209
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "RUSAGE_LEN" 144)) (.lit 1))) 1216,   -- 1210
      .choose "left" (.lit 2),   -- 1211
      .br (.ne (.var "left") (.lit 0)) 1215,   -- 1212
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1213
      .jmp 1215,   -- 1214
      .jmp 1217,   -- 1215
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1216
      .jmp 1218,   -- 1217
      .jmp 2776,   -- 1218
      .br (.eq (.var "nr") (.sym "SYS_mount" 165)) 1269,   -- 1219
      .assign "ret" (.lit 0),   -- 1220
      .br (.eq (.var "ret") (.lit 0)) 1233,   -- 1221
      .assign "p" (.var "a2"),   -- 1222
      .br (.eq (.var "p") (.lit 0)) 1225,   -- 1223
      .jmp 1232,   -- 1224
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1231,   -- 1225
      .choose "left" (.lit 2),   -- 1226
      .br (.ne (.var "left") (.lit 0)) 1230,   -- 1227
      .assign "ret" (.var "left"),   -- 1228
      .jmp 1230,   -- 1229
      .jmp 1232,   -- 1230
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1231
      .jmp 1233,   -- 1232
      .br (.eq (.var "ret") (.lit 0)) 1245,   -- 1233
      .assign "p" (.var "a0"),   -- 1234
      .br (.eq (.var "p") (.lit 0)) 1237,   -- 1235
      .jmp 1244,   -- 1236
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1243,   -- 1237
      .choose "left" (.lit 2),   -- 1238
      .br (.ne (.var "left") (.lit 0)) 1242,   -- 1239
      .assign "ret" (.var "left"),   -- 1240
      .jmp 1242,   -- 1241
      .jmp 1244,   -- 1242
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1243
      .jmp 1245,   -- 1244
      .br (.eq (.var "ret") (.lit 0)) 1257,   -- 1245
      .assign "p" (.var "a4"),   -- 1246
      .br (.eq (.var "p") (.lit 0)) 1249,   -- 1247
      .jmp 1256,   -- 1248
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SCRATCH_LEN" 512)) (.lit 1))) 1255,   -- 1249
      .choose "left" (.lit 2),   -- 1250
      .br (.ne (.var "left") (.lit 0)) 1254,   -- 1251
      .assign "ret" (.var "left"),   -- 1252
      .jmp 1254,   -- 1253
      .jmp 1256,   -- 1254
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1255
      .jmp 1257,   -- 1256
      .br (.eq (.var "ret") (.lit 0)) 1268,   -- 1257
      .assign "p" (.var "a1"),   -- 1258
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1266,   -- 1259
      .choose "left" (.lit 2),   -- 1260
      .br (.ne (.var "left") (.lit 0)) 1264,   -- 1261
      .assign "ret" (.var "left"),   -- 1262
      .jmp 1265,   -- 1263
      .choose "ret" (.lit 18446744073709551616),   -- 1264
      .jmp 1267,   -- 1265
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1266
      .jmp 1268,   -- 1267
      .jmp 2776,   -- 1268
      .br (.eq (.var "nr") (.sym "SYS_umount2" 166)) 1283,   -- 1269
      .choose "ret" (.lit 18446744073709551616),   -- 1270
      .br (.eq (.var "ret") (.lit 0)) 1282,   -- 1271
      .assign "p" (.var "a0"),   -- 1272
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1280,   -- 1273
      .choose "left" (.lit 2),   -- 1274
      .br (.ne (.var "left") (.lit 0)) 1278,   -- 1275
      .assign "ret" (.var "left"),   -- 1276
      .jmp 1279,   -- 1277
      .choose "ret" (.lit 18446744073709551616),   -- 1278
      .jmp 1281,   -- 1279
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1280
      .jmp 1282,   -- 1281
      .jmp 2776,   -- 1282
      .br (.eq (.var "nr") (.sym "SYS_socket" 41)) 1286,   -- 1283
      .choose "ret" (.lit 18446744073709551616),   -- 1284
      .jmp 2776,   -- 1285
      .br (.and (.eq (.var "nr") (.sym "SYS_connect" 42)) (.eq (.var "a2") (.sym "SOCKADDR_IN_LEN" 16))) 1300,   -- 1286
      .assign "p" (.var "a1"),   -- 1287
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SOCKADDR_IN_LEN" 16)) (.lit 1)))) 1298,   -- 1288
      .assign "left" (.lit 0),   -- 1289
      .br (.ne (.var "p") (.lit 0)) 1293,   -- 1290
      .choose "left" (.lit 2),   -- 1291
      .jmp 1293,   -- 1292
      .br (.ne (.var "left") (.lit 0)) 1296,   -- 1293
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1294
      .jmp 1297,   -- 1295
      .choose "ret" (.lit 18446744073709551616),   -- 1296
      .jmp 1299,   -- 1297
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1298
      .jmp 2776,   -- 1299
      .br (.eq (.var "nr") (.sym "SYS_unlink" 87)) 1311,   -- 1300
      .assign "p" (.var "a0"),   -- 1301
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1309,   -- 1302
      .choose "left" (.lit 2),   -- 1303
      .br (.ne (.var "left") (.lit 0)) 1307,   -- 1304
      .assign "ret" (.var "left"),   -- 1305
      .jmp 1308,   -- 1306
      .choose "ret" (.lit 18446744073709551616),   -- 1307
      .jmp 1310,   -- 1308
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1309
      .jmp 2776,   -- 1310
      .br (.eq (.var "nr") (.sym "SYS_unlinkat" 263)) 1322,   -- 1311
      .assign "p" (.var "a1"),   -- 1312
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1320,   -- 1313
      .choose "left" (.lit 2),   -- 1314
      .br (.ne (.var "left") (.lit 0)) 1318,   -- 1315
      .assign "ret" (.var "left"),   -- 1316
      .jmp 1319,   -- 1317
      .choose "ret" (.lit 18446744073709551616),   -- 1318
      .jmp 1321,   -- 1319
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1320
      .jmp 2776,   -- 1321
      .br (.eq (.var "nr") (.sym "SYS_socketpair" 53)) 1335,   -- 1322
      .assign "q" (.var "a3"),   -- 1323
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 1333,   -- 1324
      .choose "ret" (.lit 18446744073709551616),   -- 1325
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1332,   -- 1326
      .choose "left" (.lit 2),   -- 1327
      .br (.ne (.var "left") (.lit 0)) 1331,   -- 1328
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1329
      .jmp 1331,   -- 1330
      .jmp 1332,   -- 1331
      .jmp 1334,   -- 1332
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1333
      .jmp 2776,   -- 1334
      .br (.eq (.var "nr") (.sym "SYS_shutdown" 48)) 1338,   -- 1335
      .choose "ret" (.lit 18446744073709551616),   -- 1336
      .jmp 2776,   -- 1337
      .br (.and (.eq (.var "nr") (.sym "SYS_sendto" 44)) (.eq (.var "a4") (.lit 0))) 1350,   -- 1338
      .choose "ret" (.lit 18446744073709551616),   -- 1339
      .br (.eq (.var "ret") (.lit 0)) 1349,   -- 1340
      .assign "p" (.var "a1"),   -- 1341
      .assign "n" (.var "a2"),   -- 1342
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1346,   -- 1343
      .choose "ret" (.lit 18446744073709551616),   -- 1344
      .jmp 1347,   -- 1345
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1346
      .choose "ret" (.lit 18446744073709551616),   -- 1347
      .jmp 1349,   -- 1348
      .jmp 2776,   -- 1349
      .br (.and (.eq (.var "nr") (.sym "SYS_recvfrom" 45)) (.eq (.var "a4") (.lit 0))) 1362,   -- 1350
      .choose "ret" (.lit 18446744073709551616),   -- 1351
      .br (.eq (.var "ret") (.lit 0)) 1361,   -- 1352
      .assign "p" (.var "a1"),   -- 1353
      .assign "n" (.var "a2"),   -- 1354
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1358,   -- 1355
      .choose "ret" (.lit 18446744073709551616),   -- 1356
      .jmp 1359,   -- 1357
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1358
      .choose "ret" (.lit 18446744073709551616),   -- 1359
      .jmp 1361,   -- 1360
      .jmp 2776,   -- 1361
      .br (.eq (.var "nr") (.sym "SYS_sendmsg" 46)) 1523,   -- 1362
      .assign "p" (.var "a1"),   -- 1363
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "MSGHDR_LEN" 56)) (.lit 1))) 1521,   -- 1364
      .choose "left" (.lit 2),   -- 1365
      .br (.ne (.var "left") (.lit 0)) 1369,   -- 1366
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1367
      .jmp 1520,   -- 1368
      .choose "ret" (.lit 18446744073709551616),   -- 1369
      .br (.eq (.var "ret") (.lit 0)) 1520,   -- 1370
      .choose "n" (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1)),   -- 1371
      .br (.ne (.var "n") (.lit 0)) 1383,   -- 1372
      .choose "p" (.lit 18446744073709551616),   -- 1373
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1381,   -- 1374
      .choose "left" (.lit 2),   -- 1375
      .br (.ne (.var "left") (.lit 0)) 1379,   -- 1376
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1377
      .jmp 1380,   -- 1378
      .prim "sys_send_name",   -- 1379
      .jmp 1382,   -- 1380
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1381
      .jmp 1383,   -- 1382
      .br (.eq (.var "ret") (.lit 0)) 1415,   -- 1383
      .choose "n" (.lit 18446744073709551616),   -- 1384
      .br (.ne (.var "n") (.lit 0)) 1414,   -- 1385
      .choose "p" (.lit 18446744073709551616),   -- 1386
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1412,   -- 1387
      .assign "i" (.lit 0),   -- 1388
      .assign "left" (.lit 0),   -- 1389
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 1400,   -- 1390
      .assign "k" (.sub (.var "n") (.var "i")),   -- 1391
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 1395,   -- 1392
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 1393
      .jmp 1395,   -- 1394
      .choose "left" (.lit 2),   -- 1395
      .br (.eq (.var "left") (.lit 0)) 1399,   -- 1396
      .assign "i" (.add (.var "i") (.var "k")),   -- 1397
      .jmp 1399,   -- 1398
      .jmp 1390,   -- 1399
      .br (.eq (.var "left") (.lit 0)) 1403,   -- 1400
      .assign "ret" (.var "n"),   -- 1401
      .jmp 1407,   -- 1402
      .br (.eq (.var "i") (.lit 0)) 1406,   -- 1403
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1404
      .jmp 1407,   -- 1405
      .assign "ret" (.var "i"),   -- 1406
      .br (.eq (.var "ret") (.var "n")) 1410,   -- 1407
      .choose "ret" (.lit 18446744073709551616),   -- 1408
      .jmp 1411,   -- 1409
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1410
      .jmp 1413,   -- 1411
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1412
      .jmp 1414,   -- 1413
      .jmp 1415,   -- 1414
      .br (.eq (.var "ret") (.lit 0)) 1518,   -- 1415
      .choose "v" (.lit 18446744073709551616),   -- 1416
      .choose "c" (.lit 18446744073709551616),   -- 1417
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 1516,   -- 1418
      .choose "rec" (.lit 18446744073709551616),   -- 1419
      .br (.eq (.var "rec") (.lit 0)) 1461,   -- 1420
      .assign "j" (.lit 0),   -- 1421
      .assign "tot" (.lit 0),   -- 1422
      .assign "ok" (.lit 1),   -- 1423
      .assign "ret" (.lit 0),   -- 1424
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 1454,   -- 1425
      .choose "left" (.lit 2),   -- 1426
      .choose "w" (.lit 18446744073709551616),   -- 1427
      .br (.ne (.var "left") (.lit 0)) 1432,   -- 1428
      .assign "ok" (.lit 0),   -- 1429
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1430
      .jmp 1453,   -- 1431
      .assign "p" (.var "w"),   -- 1432
      .choose "left" (.lit 2),   -- 1433
      .choose "w" (.lit 18446744073709551616),   -- 1434
      .br (.ne (.var "left") (.lit 0)) 1439,   -- 1435
      .assign "ok" (.lit 0),   -- 1436
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1437
      .jmp 1453,   -- 1438
      .assign "n" (.var "w"),   -- 1439
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1451,   -- 1440
      .choose "ret" (.lit 18446744073709551616),   -- 1441
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1449,   -- 1442
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 1443
      .br (.ne (.var "ret") (.var "n")) 1447,   -- 1444
      .assign "ok" (.lit 0),   -- 1445
      .jmp 1447,   -- 1446
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1447
      .jmp 1450,   -- 1448
      .assign "ok" (.lit 0),   -- 1449
      .jmp 1453,   -- 1450
      .assign "ok" (.lit 0),   -- 1451
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1452
      .jmp 1425,   -- 1453
      .br (.ne (.var "tot") (.lit 0)) 1457,   -- 1454
      .assign "ret" (.var "tot"),   -- 1455
      .jmp 1460,   -- 1456
      .br (.eq (.var "ok") (.lit 1)) 1460,   -- 1457
      .assign "ret" (.lit 0),   -- 1458
      .jmp 1460,   -- 1459
      .jmp 1515,   -- 1460
      .br (.lt (.sym "RECORD_MSG_MAX" 65507) (.var "rec")) 1464,   -- 1461
      .assign "ret" (.var "rec"),   -- 1462
      .jmp 1515,   -- 1463
      .assign "j" (.lit 0),   -- 1464
      .assign "tot" (.lit 0),   -- 1465
      .assign "ok" (.lit 1),   -- 1466
      .assign "ret" (.lit 0),   -- 1467
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 1511,   -- 1468
      .choose "left" (.lit 2),   -- 1469
      .choose "w" (.lit 18446744073709551616),   -- 1470
      .br (.ne (.var "left") (.lit 0)) 1475,   -- 1471
      .assign "ok" (.lit 0),   -- 1472
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1473
      .jmp 1510,   -- 1474
      .assign "p" (.var "w"),   -- 1475
      .choose "left" (.lit 2),   -- 1476
      .choose "w" (.lit 18446744073709551616),   -- 1477
      .br (.ne (.var "left") (.lit 0)) 1482,   -- 1478
      .assign "ok" (.lit 0),   -- 1479
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1480
      .jmp 1510,   -- 1481
      .assign "n" (.var "w"),   -- 1482
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1508,   -- 1483
      .br (.and (.lt (.var "n") (.add (.var "rec") (.lit 1))) (.lt (.var "tot") (.add (.sub (.var "rec") (.var "n")) (.lit 1)))) 1505,   -- 1484
      .assign "i" (.lit 0),   -- 1485
      .assign "left" (.lit 0),   -- 1486
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 1498,   -- 1487
      .assign "k" (.sub (.var "n") (.var "i")),   -- 1488
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 1492,   -- 1489
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 1490
      .jmp 1492,   -- 1491
      .choose "left" (.lit 2),   -- 1492
      .br (.eq (.var "left") (.lit 0)) 1497,   -- 1493
      .prim "record_put",   -- 1494
      .assign "i" (.add (.var "i") (.var "k")),   -- 1495
      .jmp 1497,   -- 1496
      .jmp 1487,   -- 1497
      .br (.eq (.var "left") (.lit 0)) 1502,   -- 1498
      .assign "tot" (.add (.var "tot") (.var "n")),   -- 1499
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1500
      .jmp 1504,   -- 1501
      .assign "ok" (.lit 0),   -- 1502
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1503
      .jmp 1507,   -- 1504
      .assign "ok" (.lit 0),   -- 1505
      .choose "ret" (.lit 18446744073709551616),   -- 1506
      .jmp 1510,   -- 1507
      .assign "ok" (.lit 0),   -- 1508
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1509
      .jmp 1468,   -- 1510
      .br (.and (.eq (.var "ok") (.lit 1)) (.ne (.var "tot") (.lit 0))) 1514,   -- 1511
      .choose "ret" (.lit 18446744073709551616),   -- 1512
      .jmp 1514,   -- 1513
      .prim "record_done",   -- 1514
      .jmp 1517,   -- 1515
      .choose "ret" (.lit 18446744073709551616),   -- 1516
      .jmp 1518,   -- 1517
      .choose "ret" (.lit 18446744073709551616),   -- 1518
      .jmp 1520,   -- 1519
      .jmp 1522,   -- 1520
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1521
      .jmp 2776,   -- 1522
      .br (.eq (.var "nr") (.sym "SYS_recvmsg" 47)) 1633,   -- 1523
      .assign "p" (.var "a1"),   -- 1524
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "MSGHDR_LEN" 56)) (.lit 1))) 1631,   -- 1525
      .choose "left" (.lit 2),   -- 1526
      .br (.ne (.var "left") (.lit 0)) 1530,   -- 1527
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1528
      .jmp 1630,   -- 1529
      .choose "ret" (.lit 18446744073709551616),   -- 1530
      .br (.eq (.var "ret") (.lit 0)) 1630,   -- 1531
      .choose "v" (.lit 18446744073709551616),   -- 1532
      .choose "c" (.lit 18446744073709551616),   -- 1533
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 1575,   -- 1534
      .assign "j" (.lit 0),   -- 1535
      .assign "tot" (.lit 0),   -- 1536
      .assign "ok" (.lit 1),   -- 1537
      .assign "ret" (.lit 0),   -- 1538
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 1568,   -- 1539
      .choose "left" (.lit 2),   -- 1540
      .choose "w" (.lit 18446744073709551616),   -- 1541
      .br (.ne (.var "left") (.lit 0)) 1546,   -- 1542
      .assign "ok" (.lit 0),   -- 1543
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1544
      .jmp 1567,   -- 1545
      .assign "p" (.var "w"),   -- 1546
      .choose "left" (.lit 2),   -- 1547
      .choose "w" (.lit 18446744073709551616),   -- 1548
      .br (.ne (.var "left") (.lit 0)) 1553,   -- 1549
      .assign "ok" (.lit 0),   -- 1550
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1551
      .jmp 1567,   -- 1552
      .assign "n" (.var "w"),   -- 1553
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1565,   -- 1554
      .choose "ret" (.lit 18446744073709551616),   -- 1555
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1563,   -- 1556
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 1557
      .br (.ne (.var "ret") (.var "n")) 1561,   -- 1558
      .assign "ok" (.lit 0),   -- 1559
      .jmp 1561,   -- 1560
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1561
      .jmp 1564,   -- 1562
      .assign "ok" (.lit 0),   -- 1563
      .jmp 1567,   -- 1564
      .assign "ok" (.lit 0),   -- 1565
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1566
      .jmp 1539,   -- 1567
      .br (.ne (.var "tot") (.lit 0)) 1571,   -- 1568
      .assign "ret" (.var "tot"),   -- 1569
      .jmp 1574,   -- 1570
      .br (.eq (.var "ok") (.lit 1)) 1574,   -- 1571
      .assign "ret" (.lit 0),   -- 1572
      .jmp 1574,   -- 1573
      .jmp 1576,   -- 1574
      .choose "ret" (.lit 18446744073709551616),   -- 1575
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1628,   -- 1576
      .assign "sv" (.var "ret"),   -- 1577
      .choose "n" (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1)),   -- 1578
      .br (.ne (.var "n") (.lit 0)) 1589,   -- 1579
      .choose "p" (.lit 18446744073709551616),   -- 1580
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1587,   -- 1581
      .choose "left" (.lit 2),   -- 1582
      .br (.ne (.var "left") (.lit 0)) 1586,   -- 1583
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1584
      .jmp 1586,   -- 1585
      .jmp 1588,   -- 1586
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1587
      .jmp 1589,   -- 1588
      .choose "n" (.lit 18446744073709551616),   -- 1589
      .br (.ne (.var "n") (.lit 0)) 1618,   -- 1590
      .choose "p" (.lit 18446744073709551616),   -- 1591
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1616,   -- 1592
      .assign "i" (.lit 0),   -- 1593
      .assign "left" (.lit 0),   -- 1594
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 1605,   -- 1595
      .assign "k" (.sub (.var "n") (.var "i")),   -- 1596
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 1600,   -- 1597
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 1598
      .jmp 1600,   -- 1599
      .choose "left" (.lit 2),   -- 1600
      .br (.eq (.var "left") (.lit 0)) 1604,   -- 1601
      .assign "i" (.add (.var "i") (.var "k")),   -- 1602
      .jmp 1604,   -- 1603
      .jmp 1595,   -- 1604
      .br (.eq (.var "left") (.lit 0)) 1608,   -- 1605
      .assign "ret" (.var "n"),   -- 1606
      .jmp 1612,   -- 1607
      .br (.eq (.var "i") (.lit 0)) 1611,   -- 1608
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1609
      .jmp 1612,   -- 1610
      .assign "ret" (.var "i"),   -- 1611
      .br (.eq (.var "ret") (.var "n")) 1614,   -- 1612
      .jmp 1615,   -- 1613
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1614
      .jmp 1617,   -- 1615
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1616
      .jmp 1618,   -- 1617
      .assign "q" (.var "a1"),   -- 1618
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "MSGHDR_LEN" 56)) (.lit 1))) 1625,   -- 1619
      .choose "left" (.lit 2),   -- 1620
      .br (.ne (.var "left") (.lit 0)) 1624,   -- 1621
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1622
      .jmp 1624,   -- 1623
      .jmp 1626,   -- 1624
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1625
      .assign "ret" (.var "sv"),   -- 1626
      .jmp 1628,   -- 1627
      .choose "ret" (.lit 18446744073709551616),   -- 1628
      .jmp 1630,   -- 1629
      .jmp 1632,   -- 1630
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1631
      .jmp 2776,   -- 1632
      .br (.eq (.var "nr") (.sym "SYS_getsockopt" 55)) 1664,   -- 1633
      .assign "q" (.var "a4"),   -- 1634
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 1662,   -- 1635
      .assign "p" (.var "q"),   -- 1636
      .choose "left" (.lit 2),   -- 1637
      .br (.ne (.var "left") (.lit 0)) 1641,   -- 1638
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1639
      .jmp 1661,   -- 1640
      .choose "ret" (.lit 18446744073709551616),   -- 1641
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1661,   -- 1642
      .choose "n" (.add (.sym "SOCK_OPT_MAX" 64) (.lit 1)),   -- 1643
      .assign "p" (.var "a3"),   -- 1644
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1659,   -- 1645
      .assign "left" (.lit 0),   -- 1646
      .br (.ne (.var "n") (.lit 0)) 1650,   -- 1647
      .choose "left" (.lit 2),   -- 1648
      .jmp 1650,   -- 1649
      .br (.ne (.var "left") (.lit 0)) 1653,   -- 1650
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1651
      .jmp 1658,   -- 1652
      .prim "sys_getsockopt_put",   -- 1653
      .choose "left" (.lit 2),   -- 1654
      .br (.ne (.var "left") (.lit 0)) 1658,   -- 1655
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1656
      .jmp 1658,   -- 1657
      .jmp 1660,   -- 1658
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1659
      .jmp 1661,   -- 1660
      .jmp 1663,   -- 1661
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1662
      .jmp 2776,   -- 1663
      .br (.and (.eq (.var "nr") (.sym "SYS_setsockopt" 54)) (.or (.ne (.var "a1") (.sym "SOL_SOCKET" 1)) (.and (.ne (.var "a2") (.sym "SO_BINDTODEVICE" 25)) (.and (.ne (.var "a2") (.lit 13)) (.and (.ne (.var "a2") (.lit 20)) (.ne (.var "a2") (.lit 21))))))) 1678,   -- 1664
      .br (.lt (.var "a4") (.lit 4)) 1668,   -- 1665
      .choose "ret" (.lit 18446744073709551616),   -- 1666
      .jmp 1677,   -- 1667
      .assign "p" (.var "a3"),   -- 1668
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 1676,   -- 1669
      .choose "left" (.lit 2),   -- 1670
      .br (.ne (.var "left") (.lit 0)) 1674,   -- 1671
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1672
      .jmp 1675,   -- 1673
      .choose "ret" (.lit 18446744073709551616),   -- 1674
      .jmp 1677,   -- 1675
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1676
      .jmp 2776,   -- 1677
      .br (.eq (.var "nr") (.sym "SYS_statfs" 137)) 1699,   -- 1678
      .assign "p" (.var "a0"),   -- 1679
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1697,   -- 1680
      .choose "left" (.lit 2),   -- 1681
      .br (.ne (.var "left") (.lit 0)) 1685,   -- 1682
      .assign "ret" (.var "left"),   -- 1683
      .jmp 1696,   -- 1684
      .assign "q" (.var "a1"),   -- 1685
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STATFS_LEN" 120)) (.lit 1))) 1695,   -- 1686
      .choose "ret" (.lit 18446744073709551616),   -- 1687
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1694,   -- 1688
      .choose "left" (.lit 2),   -- 1689
      .br (.ne (.var "left") (.lit 0)) 1693,   -- 1690
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1691
      .jmp 1693,   -- 1692
      .jmp 1694,   -- 1693
      .jmp 1696,   -- 1694
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1695
      .jmp 1698,   -- 1696
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1697
      .jmp 2776,   -- 1698
      .br (.eq (.var "nr") (.sym "SYS_fstatfs" 138)) 1712,   -- 1699
      .assign "q" (.var "a1"),   -- 1700
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STATFS_LEN" 120)) (.lit 1))) 1710,   -- 1701
      .choose "ret" (.lit 18446744073709551616),   -- 1702
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1709,   -- 1703
      .choose "left" (.lit 2),   -- 1704
      .br (.ne (.var "left") (.lit 0)) 1708,   -- 1705
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1706
      .jmp 1708,   -- 1707
      .jmp 1709,   -- 1708
      .jmp 1711,   -- 1709
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1710
      .jmp 2776,   -- 1711
      .br (.eq (.var "nr") (.sym "SYS_chmod" 90)) 1723,   -- 1712
      .assign "p" (.var "a0"),   -- 1713
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1721,   -- 1714
      .choose "left" (.lit 2),   -- 1715
      .br (.ne (.var "left") (.lit 0)) 1719,   -- 1716
      .assign "ret" (.var "left"),   -- 1717
      .jmp 1720,   -- 1718
      .choose "ret" (.lit 18446744073709551616),   -- 1719
      .jmp 1722,   -- 1720
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1721
      .jmp 2776,   -- 1722
      .br (.eq (.var "nr") (.sym "SYS_fchmod" 91)) 1726,   -- 1723
      .choose "ret" (.lit 18446744073709551616),   -- 1724
      .jmp 2776,   -- 1725
      .br (.eq (.var "nr") (.sym "SYS_fchmodat" 268)) 1737,   -- 1726
      .assign "p" (.var "a1"),   -- 1727
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1735,   -- 1728
      .choose "left" (.lit 2),   -- 1729
      .br (.ne (.var "left") (.lit 0)) 1733,   -- 1730
      .assign "ret" (.var "left"),   -- 1731
      .jmp 1734,   -- 1732
      .choose "ret" (.lit 18446744073709551616),   -- 1733
      .jmp 1736,   -- 1734
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1735
      .jmp 2776,   -- 1736
      .br (.eq (.var "nr") (.sym "SYS_chown" 92)) 1748,   -- 1737
      .assign "p" (.var "a0"),   -- 1738
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1746,   -- 1739
      .choose "left" (.lit 2),   -- 1740
      .br (.ne (.var "left") (.lit 0)) 1744,   -- 1741
      .assign "ret" (.var "left"),   -- 1742
      .jmp 1745,   -- 1743
      .choose "ret" (.lit 18446744073709551616),   -- 1744
      .jmp 1747,   -- 1745
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1746
      .jmp 2776,   -- 1747
      .br (.eq (.var "nr") (.sym "SYS_fchown" 93)) 1751,   -- 1748
      .choose "ret" (.lit 18446744073709551616),   -- 1749
      .jmp 2776,   -- 1750
      .br (.eq (.var "nr") (.sym "SYS_lchown" 94)) 1762,   -- 1751
      .assign "p" (.var "a0"),   -- 1752
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1760,   -- 1753
      .choose "left" (.lit 2),   -- 1754
      .br (.ne (.var "left") (.lit 0)) 1758,   -- 1755
      .assign "ret" (.var "left"),   -- 1756
      .jmp 1759,   -- 1757
      .choose "ret" (.lit 18446744073709551616),   -- 1758
      .jmp 1761,   -- 1759
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1760
      .jmp 2776,   -- 1761
      .br (.eq (.var "nr") (.sym "SYS_fchownat" 260)) 1773,   -- 1762
      .assign "p" (.var "a1"),   -- 1763
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1771,   -- 1764
      .choose "left" (.lit 2),   -- 1765
      .br (.ne (.var "left") (.lit 0)) 1769,   -- 1766
      .assign "ret" (.var "left"),   -- 1767
      .jmp 1770,   -- 1768
      .choose "ret" (.lit 18446744073709551616),   -- 1769
      .jmp 1772,   -- 1770
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1771
      .jmp 2776,   -- 1772
      .br (.eq (.var "nr") (.sym "SYS_utimensat" 280)) 1798,   -- 1773
      .assign "q" (.var "a2"),   -- 1774
      .br (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "UTIMENS_LEN" 32)) (.lit 1)))) 1796,   -- 1775
      .assign "left" (.lit 0),   -- 1776
      .br (.ne (.var "q") (.lit 0)) 1780,   -- 1777
      .choose "left" (.lit 2),   -- 1778
      .jmp 1780,   -- 1779
      .br (.ne (.var "left") (.lit 0)) 1783,   -- 1780
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1781
      .jmp 1795,   -- 1782
      .br (.eq (.var "a1") (.lit 0)) 1786,   -- 1783
      .choose "ret" (.lit 18446744073709551616),   -- 1784
      .jmp 1795,   -- 1785
      .assign "p" (.var "a1"),   -- 1786
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1794,   -- 1787
      .choose "left" (.lit 2),   -- 1788
      .br (.ne (.var "left") (.lit 0)) 1792,   -- 1789
      .assign "ret" (.var "left"),   -- 1790
      .jmp 1793,   -- 1791
      .choose "ret" (.lit 18446744073709551616),   -- 1792
      .jmp 1795,   -- 1793
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1794
      .jmp 1797,   -- 1795
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1796
      .jmp 2776,   -- 1797
      .br (.eq (.var "nr") (.sym "SYS_umask" 95)) 1801,   -- 1798
      .choose "ret" (.lit 18446744073709551616),   -- 1799
      .jmp 2776,   -- 1800
      .br (.eq (.var "nr") (.sym "SYS_truncate" 76)) 1812,   -- 1801
      .assign "p" (.var "a0"),   -- 1802
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1810,   -- 1803
      .choose "left" (.lit 2),   -- 1804
      .br (.ne (.var "left") (.lit 0)) 1808,   -- 1805
      .assign "ret" (.var "left"),   -- 1806
      .jmp 1809,   -- 1807
      .choose "ret" (.lit 18446744073709551616),   -- 1808
      .jmp 1811,   -- 1809
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1810
      .jmp 2776,   -- 1811
      .br (.eq (.var "nr") (.sym "SYS_ftruncate" 77)) 1815,   -- 1812
      .choose "ret" (.lit 18446744073709551616),   -- 1813
      .jmp 2776,   -- 1814
      .br (.eq (.var "nr") (.sym "SYS_pread64" 17)) 1823,   -- 1815
      .assign "p" (.var "a1"),   -- 1816
      .assign "n" (.var "a2"),   -- 1817
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1821,   -- 1818
      .choose "ret" (.lit 18446744073709551616),   -- 1819
      .jmp 1822,   -- 1820
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1821
      .jmp 2776,   -- 1822
      .br (.eq (.var "nr") (.sym "SYS_pwrite64" 18)) 1831,   -- 1823
      .assign "p" (.var "a1"),   -- 1824
      .assign "n" (.var "a2"),   -- 1825
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1829,   -- 1826
      .choose "ret" (.lit 18446744073709551616),   -- 1827
      .jmp 1830,   -- 1828
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1829
      .jmp 2776,   -- 1830
      .br (.or (.eq (.var "nr") (.sym "SYS_fsync" 74)) (.eq (.var "nr") (.sym "SYS_fdatasync" 75))) 1834,   -- 1831
      .choose "ret" (.lit 18446744073709551616),   -- 1832
      .jmp 2776,   -- 1833
      .br (.eq (.var "nr") (.sym "SYS_mkdir" 83)) 1845,   -- 1834
      .assign "p" (.var "a0"),   -- 1835
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1843,   -- 1836
      .choose "left" (.lit 2),   -- 1837
      .br (.ne (.var "left") (.lit 0)) 1841,   -- 1838
      .assign "ret" (.var "left"),   -- 1839
      .jmp 1842,   -- 1840
      .choose "ret" (.lit 18446744073709551616),   -- 1841
      .jmp 1844,   -- 1842
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1843
      .jmp 2776,   -- 1844
      .br (.eq (.var "nr") (.sym "SYS_rmdir" 84)) 1856,   -- 1845
      .assign "p" (.var "a0"),   -- 1846
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1854,   -- 1847
      .choose "left" (.lit 2),   -- 1848
      .br (.ne (.var "left") (.lit 0)) 1852,   -- 1849
      .assign "ret" (.var "left"),   -- 1850
      .jmp 1853,   -- 1851
      .choose "ret" (.lit 18446744073709551616),   -- 1852
      .jmp 1855,   -- 1853
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1854
      .jmp 2776,   -- 1855
      .br (.eq (.var "nr") (.sym "SYS_mkdirat" 258)) 1867,   -- 1856
      .assign "p" (.var "a1"),   -- 1857
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1865,   -- 1858
      .choose "left" (.lit 2),   -- 1859
      .br (.ne (.var "left") (.lit 0)) 1863,   -- 1860
      .assign "ret" (.var "left"),   -- 1861
      .jmp 1864,   -- 1862
      .choose "ret" (.lit 18446744073709551616),   -- 1863
      .jmp 1866,   -- 1864
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1865
      .jmp 2776,   -- 1866
      .br (.eq (.var "nr") (.sym "SYS_link" 86)) 1886,   -- 1867
      .assign "p" (.var "a0"),   -- 1868
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1884,   -- 1869
      .choose "left" (.lit 2),   -- 1870
      .br (.ne (.var "left") (.lit 0)) 1874,   -- 1871
      .assign "ret" (.var "left"),   -- 1872
      .jmp 1883,   -- 1873
      .assign "p" (.var "a1"),   -- 1874
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1882,   -- 1875
      .choose "left" (.lit 2),   -- 1876
      .br (.ne (.var "left") (.lit 0)) 1880,   -- 1877
      .assign "ret" (.var "left"),   -- 1878
      .jmp 1881,   -- 1879
      .choose "ret" (.lit 18446744073709551616),   -- 1880
      .jmp 1883,   -- 1881
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1882
      .jmp 1885,   -- 1883
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1884
      .jmp 2776,   -- 1885
      .br (.eq (.var "nr") (.sym "SYS_symlink" 88)) 1905,   -- 1886
      .assign "p" (.var "a0"),   -- 1887
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1903,   -- 1888
      .choose "left" (.lit 2),   -- 1889
      .br (.ne (.var "left") (.lit 0)) 1893,   -- 1890
      .assign "ret" (.var "left"),   -- 1891
      .jmp 1902,   -- 1892
      .assign "p" (.var "a1"),   -- 1893
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1901,   -- 1894
      .choose "left" (.lit 2),   -- 1895
      .br (.ne (.var "left") (.lit 0)) 1899,   -- 1896
      .assign "ret" (.var "left"),   -- 1897
      .jmp 1900,   -- 1898
      .choose "ret" (.lit 18446744073709551616),   -- 1899
      .jmp 1902,   -- 1900
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1901
      .jmp 1904,   -- 1902
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1903
      .jmp 2776,   -- 1904
      .br (.eq (.var "nr") (.sym "SYS_linkat" 265)) 1927,   -- 1905
      .choose "ret" (.lit 18446744073709551616),   -- 1906
      .br (.eq (.var "ret") (.lit 0)) 1926,   -- 1907
      .assign "p" (.var "a1"),   -- 1908
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1924,   -- 1909
      .choose "left" (.lit 2),   -- 1910
      .br (.ne (.var "left") (.lit 0)) 1914,   -- 1911
      .assign "ret" (.var "left"),   -- 1912
      .jmp 1923,   -- 1913
      .assign "p" (.var "a3"),   -- 1914
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1922,   -- 1915
      .choose "left" (.lit 2),   -- 1916
      .br (.ne (.var "left") (.lit 0)) 1920,   -- 1917
      .assign "ret" (.var "left"),   -- 1918
      .jmp 1921,   -- 1919
      .choose "ret" (.lit 18446744073709551616),   -- 1920
      .jmp 1923,   -- 1921
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1922
      .jmp 1925,   -- 1923
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1924
      .jmp 1926,   -- 1925
      .jmp 2776,   -- 1926
      .br (.eq (.var "nr") (.sym "SYS_symlinkat" 266)) 1946,   -- 1927
      .assign "p" (.var "a0"),   -- 1928
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1944,   -- 1929
      .choose "left" (.lit 2),   -- 1930
      .br (.ne (.var "left") (.lit 0)) 1934,   -- 1931
      .assign "ret" (.var "left"),   -- 1932
      .jmp 1943,   -- 1933
      .assign "p" (.var "a2"),   -- 1934
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1942,   -- 1935
      .choose "left" (.lit 2),   -- 1936
      .br (.ne (.var "left") (.lit 0)) 1940,   -- 1937
      .assign "ret" (.var "left"),   -- 1938
      .jmp 1941,   -- 1939
      .choose "ret" (.lit 18446744073709551616),   -- 1940
      .jmp 1943,   -- 1941
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1942
      .jmp 1945,   -- 1943
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1944
      .jmp 2776,   -- 1945
      .br (.eq (.var "nr") (.sym "SYS_bind" 49)) 1967,   -- 1946
      .choose "ret" (.lit 18446744073709551616),   -- 1947
      .br (.eq (.var "ret") (.lit 0)) 1966,   -- 1948
      .choose "n" (.lit 18446744073709551616),   -- 1949
      .br (.lt (.var "n") (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1))) 1964,   -- 1950
      .br (.eq (.var "n") (.lit 0)) 1954,   -- 1951
      .choose "ret" (.lit 18446744073709551616),   -- 1952
      .jmp 1963,   -- 1953
      .assign "p" (.var "a1"),   -- 1954
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1962,   -- 1955
      .choose "left" (.lit 2),   -- 1956
      .br (.ne (.var "left") (.lit 0)) 1960,   -- 1957
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1958
      .jmp 1961,   -- 1959
      .choose "ret" (.lit 18446744073709551616),   -- 1960
      .jmp 1963,   -- 1961
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1962
      .jmp 1965,   -- 1963
      .assign "ret" (.var "n"),   -- 1964
      .jmp 1966,   -- 1965
      .jmp 2776,   -- 1966
      .br (.eq (.var "nr") (.sym "SYS_getsockname" 51)) 2002,   -- 1967
      .choose "ret" (.lit 18446744073709551616),   -- 1968
      .br (.eq (.var "ret") (.lit 0)) 2001,   -- 1969
      .assign "q" (.var "a2"),   -- 1970
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 1999,   -- 1971
      .assign "p" (.var "q"),   -- 1972
      .choose "left" (.lit 2),   -- 1973
      .br (.ne (.var "left") (.lit 0)) 1977,   -- 1974
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1975
      .jmp 1998,   -- 1976
      .choose "e" (.lit 18446744073709551616),   -- 1977
      .br (.eq (.var "e") (.lit 0)) 1997,   -- 1978
      .choose "n" (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1)),   -- 1979
      .assign "p" (.var "a1"),   -- 1980
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1995,   -- 1981
      .assign "left" (.lit 0),   -- 1982
      .br (.ne (.var "n") (.lit 0)) 1986,   -- 1983
      .choose "left" (.lit 2),   -- 1984
      .jmp 1986,   -- 1985
      .br (.ne (.var "left") (.lit 0)) 1989,   -- 1986
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1987
      .jmp 1994,   -- 1988
      .prim "sock_name_put",   -- 1989
      .choose "left" (.lit 2),   -- 1990
      .br (.ne (.var "left") (.lit 0)) 1994,   -- 1991
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1992
      .jmp 1994,   -- 1993
      .jmp 1996,   -- 1994
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1995
      .jmp 1998,   -- 1996
      .assign "ret" (.var "e"),   -- 1997
      .jmp 2000,   -- 1998
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1999
      .jmp 2001,   -- 2000
      .jmp 2776,   -- 2001
      .br (.eq (.var "nr") (.sym "SYS_getpeername" 52)) 2037,   -- 2002
      .choose "ret" (.lit 18446744073709551616),   -- 2003
      .br (.eq (.var "ret") (.lit 0)) 2036,   -- 2004
      .assign "q" (.var "a2"),   -- 2005
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 2034,   -- 2006
      .assign "p" (.var "q"),   -- 2007
      .choose "left" (.lit 2),   -- 2008
      .br (.ne (.var "left") (.lit 0)) 2012,   -- 2009
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2010
      .jmp 2033,   -- 2011
      .choose "e" (.lit 18446744073709551616),   -- 2012
      .br (.eq (.var "e") (.lit 0)) 2032,   -- 2013
      .choose "n" (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1)),   -- 2014
      .assign "p" (.var "a1"),   -- 2015
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2030,   -- 2016
      .assign "left" (.lit 0),   -- 2017
      .br (.ne (.var "n") (.lit 0)) 2021,   -- 2018
      .choose "left" (.lit 2),   -- 2019
      .jmp 2021,   -- 2020
      .br (.ne (.var "left") (.lit 0)) 2024,   -- 2021
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2022
      .jmp 2029,   -- 2023
      .prim "sock_name_put",   -- 2024
      .choose "left" (.lit 2),   -- 2025
      .br (.ne (.var "left") (.lit 0)) 2029,   -- 2026
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2027
      .jmp 2029,   -- 2028
      .jmp 2031,   -- 2029
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2030
      .jmp 2033,   -- 2031
      .assign "ret" (.var "e"),   -- 2032
      .jmp 2035,   -- 2033
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2034
      .jmp 2036,   -- 2035
      .jmp 2776,   -- 2036
      .br (.eq (.var "nr") (.sym "SYS_sendto" 44)) 2067,   -- 2037
      .choose "ret" (.lit 18446744073709551616),   -- 2038
      .br (.eq (.var "ret") (.lit 0)) 2066,   -- 2039
      .choose "n" (.lit 18446744073709551616),   -- 2040
      .br (.lt (.var "n") (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1))) 2055,   -- 2041
      .br (.eq (.var "n") (.lit 0)) 2045,   -- 2042
      .prim "sys_send_name",   -- 2043
      .jmp 2054,   -- 2044
      .assign "p" (.var "a4"),   -- 2045
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2053,   -- 2046
      .choose "left" (.lit 2),   -- 2047
      .br (.ne (.var "left") (.lit 0)) 2051,   -- 2048
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2049
      .jmp 2052,   -- 2050
      .prim "sys_send_name",   -- 2051
      .jmp 2054,   -- 2052
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2053
      .jmp 2056,   -- 2054
      .assign "ret" (.var "n"),   -- 2055
      .br (.eq (.var "ret") (.lit 0)) 2064,   -- 2056
      .assign "p" (.var "a1"),   -- 2057
      .assign "n" (.var "a2"),   -- 2058
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2062,   -- 2059
      .choose "ret" (.lit 18446744073709551616),   -- 2060
      .jmp 2063,   -- 2061
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2062
      .jmp 2064,   -- 2063
      .choose "ret" (.lit 18446744073709551616),   -- 2064
      .jmp 2066,   -- 2065
      .jmp 2776,   -- 2066
      .br (.eq (.var "nr") (.sym "SYS_recvfrom" 45)) 2113,   -- 2067
      .choose "ret" (.lit 18446744073709551616),   -- 2068
      .br (.eq (.var "ret") (.lit 0)) 2112,   -- 2069
      .assign "p" (.var "a1"),   -- 2070
      .assign "n" (.var "a2"),   -- 2071
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2075,   -- 2072
      .choose "ret" (.lit 18446744073709551616),   -- 2073
      .jmp 2076,   -- 2074
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2075
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 2110,   -- 2076
      .assign "sv" (.var "ret"),   -- 2077
      .assign "q" (.var "a5"),   -- 2078
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 2107,   -- 2079
      .assign "p" (.var "q"),   -- 2080
      .choose "left" (.lit 2),   -- 2081
      .br (.ne (.var "left") (.lit 0)) 2085,   -- 2082
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2083
      .jmp 2106,   -- 2084
      .choose "e" (.lit 18446744073709551616),   -- 2085
      .br (.eq (.var "e") (.lit 0)) 2105,   -- 2086
      .choose "n" (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1)),   -- 2087
      .assign "p" (.var "a4"),   -- 2088
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2103,   -- 2089
      .assign "left" (.lit 0),   -- 2090
      .br (.ne (.var "n") (.lit 0)) 2094,   -- 2091
      .choose "left" (.lit 2),   -- 2092
      .jmp 2094,   -- 2093
      .br (.ne (.var "left") (.lit 0)) 2097,   -- 2094
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2095
      .jmp 2102,   -- 2096
      .prim "sock_name_put",   -- 2097
      .choose "left" (.lit 2),   -- 2098
      .br (.ne (.var "left") (.lit 0)) 2102,   -- 2099
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2100
      .jmp 2102,   -- 2101
      .jmp 2104,   -- 2102
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2103
      .jmp 2106,   -- 2104
      .assign "sv" (.var "e"),   -- 2105
      .jmp 2108,   -- 2106
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2107
      .assign "ret" (.var "sv"),   -- 2108
      .jmp 2110,   -- 2109
      .choose "ret" (.lit 18446744073709551616),   -- 2110
      .jmp 2112,   -- 2111
      .jmp 2776,   -- 2112
      .br (.eq (.var "nr") (.sym "SYS_setsockopt" 54)) 2131,   -- 2113
      .choose "n" (.lit 18446744073709551616),   -- 2114
      .br (.lt (.var "n") (.add (.lit 16) (.lit 1))) 2129,   -- 2115
      .br (.eq (.var "n") (.lit 0)) 2119,   -- 2116
      .choose "ret" (.lit 18446744073709551616),   -- 2117
      .jmp 2128,   -- 2118
      .assign "p" (.var "a3"),   -- 2119
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2127,   -- 2120
      .choose "left" (.lit 2),   -- 2121
      .br (.ne (.var "left") (.lit 0)) 2125,   -- 2122
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2123
      .jmp 2126,   -- 2124
      .choose "ret" (.lit 18446744073709551616),   -- 2125
      .jmp 2128,   -- 2126
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2127
      .jmp 2130,   -- 2128
      .assign "ret" (.var "n"),   -- 2129
      .jmp 2776,   -- 2130
      .br (.eq (.var "nr") (.sym "SYS_listen" 50)) 2134,   -- 2131
      .choose "ret" (.lit 18446744073709551616),   -- 2132
      .jmp 2776,   -- 2133
      .br (.eq (.var "nr") (.sym "SYS_accept" 43)) 2175,   -- 2134
      .choose "ret" (.lit 18446744073709551616),   -- 2135
      .br (.eq (.var "ret") (.lit 0)) 2174,   -- 2136
      .br (.ne (.var "a1") (.lit 0)) 2169,   -- 2137
      .assign "q" (.var "a2"),   -- 2138
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 2167,   -- 2139
      .assign "p" (.var "q"),   -- 2140
      .choose "left" (.lit 2),   -- 2141
      .br (.ne (.var "left") (.lit 0)) 2145,   -- 2142
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2143
      .jmp 2166,   -- 2144
      .choose "e" (.lit 18446744073709551616),   -- 2145
      .br (.eq (.var "e") (.lit 0)) 2165,   -- 2146
      .choose "n" (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1)),   -- 2147
      .assign "p" (.var "a1"),   -- 2148
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2163,   -- 2149
      .assign "left" (.lit 0),   -- 2150
      .br (.ne (.var "n") (.lit 0)) 2154,   -- 2151
      .choose "left" (.lit 2),   -- 2152
      .jmp 2154,   -- 2153
      .br (.ne (.var "left") (.lit 0)) 2157,   -- 2154
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2155
      .jmp 2162,   -- 2156
      .prim "sock_name_put",   -- 2157
      .choose "left" (.lit 2),   -- 2158
      .br (.ne (.var "left") (.lit 0)) 2162,   -- 2159
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2160
      .jmp 2162,   -- 2161
      .jmp 2164,   -- 2162
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2163
      .jmp 2166,   -- 2164
      .assign "ret" (.var "e"),   -- 2165
      .jmp 2168,   -- 2166
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2167
      .jmp 2169,   -- 2168
      .br (.eq (.var "ret") (.lit 0)) 2172,   -- 2169
      .choose "ret" (.lit 18446744073709551616),   -- 2170
      .jmp 2173,   -- 2171
      .prim "sys_accept_abort",   -- 2172
      .jmp 2174,   -- 2173
      .jmp 2776,   -- 2174
      .br (.eq (.var "nr") (.sym "SYS_accept4" 288)) 2216,   -- 2175
      .choose "ret" (.lit 18446744073709551616),   -- 2176
      .br (.eq (.var "ret") (.lit 0)) 2215,   -- 2177
      .br (.ne (.var "a1") (.lit 0)) 2210,   -- 2178
      .assign "q" (.var "a2"),   -- 2179
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 2208,   -- 2180
      .assign "p" (.var "q"),   -- 2181
      .choose "left" (.lit 2),   -- 2182
      .br (.ne (.var "left") (.lit 0)) 2186,   -- 2183
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2184
      .jmp 2207,   -- 2185
      .choose "e" (.lit 18446744073709551616),   -- 2186
      .br (.eq (.var "e") (.lit 0)) 2206,   -- 2187
      .choose "n" (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1)),   -- 2188
      .assign "p" (.var "a1"),   -- 2189
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2204,   -- 2190
      .assign "left" (.lit 0),   -- 2191
      .br (.ne (.var "n") (.lit 0)) 2195,   -- 2192
      .choose "left" (.lit 2),   -- 2193
      .jmp 2195,   -- 2194
      .br (.ne (.var "left") (.lit 0)) 2198,   -- 2195
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2196
      .jmp 2203,   -- 2197
      .prim "sock_name_put",   -- 2198
      .choose "left" (.lit 2),   -- 2199
      .br (.ne (.var "left") (.lit 0)) 2203,   -- 2200
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2201
      .jmp 2203,   -- 2202
      .jmp 2205,   -- 2203
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2204
      .jmp 2207,   -- 2205
      .assign "ret" (.var "e"),   -- 2206
      .jmp 2209,   -- 2207
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2208
      .jmp 2210,   -- 2209
      .br (.eq (.var "ret") (.lit 0)) 2213,   -- 2210
      .choose "ret" (.lit 18446744073709551616),   -- 2211
      .jmp 2214,   -- 2212
      .prim "sys_accept_abort",   -- 2213
      .jmp 2215,   -- 2214
      .jmp 2776,   -- 2215
      .br (.eq (.var "nr") (.sym "SYS_connect" 42)) 2237,   -- 2216
      .choose "ret" (.lit 18446744073709551616),   -- 2217
      .br (.eq (.var "ret") (.lit 0)) 2236,   -- 2218
      .choose "n" (.lit 18446744073709551616),   -- 2219
      .br (.lt (.var "n") (.add (.sym "SOCK_NAME_MAX" 128) (.lit 1))) 2234,   -- 2220
      .br (.eq (.var "n") (.lit 0)) 2224,   -- 2221
      .choose "ret" (.lit 18446744073709551616),   -- 2222
      .jmp 2233,   -- 2223
      .assign "p" (.var "a1"),   -- 2224
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2232,   -- 2225
      .choose "left" (.lit 2),   -- 2226
      .br (.ne (.var "left") (.lit 0)) 2230,   -- 2227
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2228
      .jmp 2231,   -- 2229
      .choose "ret" (.lit 18446744073709551616),   -- 2230
      .jmp 2233,   -- 2231
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2232
      .jmp 2235,   -- 2233
      .assign "ret" (.var "n"),   -- 2234
      .jmp 2236,   -- 2235
      .jmp 2776,   -- 2236
      .br (.eq (.var "nr") (.sym "SYS_rename" 82)) 2256,   -- 2237
      .assign "p" (.var "a0"),   -- 2238
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2254,   -- 2239
      .choose "left" (.lit 2),   -- 2240
      .br (.ne (.var "left") (.lit 0)) 2244,   -- 2241
      .assign "ret" (.var "left"),   -- 2242
      .jmp 2253,   -- 2243
      .assign "p" (.var "a1"),   -- 2244
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2252,   -- 2245
      .choose "left" (.lit 2),   -- 2246
      .br (.ne (.var "left") (.lit 0)) 2250,   -- 2247
      .assign "ret" (.var "left"),   -- 2248
      .jmp 2251,   -- 2249
      .choose "ret" (.lit 18446744073709551616),   -- 2250
      .jmp 2253,   -- 2251
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2252
      .jmp 2255,   -- 2253
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2254
      .jmp 2776,   -- 2255
      .br (.eq (.var "nr") (.sym "SYS_renameat" 264)) 2275,   -- 2256
      .assign "p" (.var "a1"),   -- 2257
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2273,   -- 2258
      .choose "left" (.lit 2),   -- 2259
      .br (.ne (.var "left") (.lit 0)) 2263,   -- 2260
      .assign "ret" (.var "left"),   -- 2261
      .jmp 2272,   -- 2262
      .assign "p" (.var "a3"),   -- 2263
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2271,   -- 2264
      .choose "left" (.lit 2),   -- 2265
      .br (.ne (.var "left") (.lit 0)) 2269,   -- 2266
      .assign "ret" (.var "left"),   -- 2267
      .jmp 2270,   -- 2268
      .choose "ret" (.lit 18446744073709551616),   -- 2269
      .jmp 2272,   -- 2270
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2271
      .jmp 2274,   -- 2272
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2273
      .jmp 2776,   -- 2274
      .br (.eq (.var "nr") (.sym "SYS_renameat2" 316)) 2297,   -- 2275
      .choose "ret" (.lit 18446744073709551616),   -- 2276
      .br (.eq (.var "ret") (.lit 0)) 2296,   -- 2277
      .assign "p" (.var "a1"),   -- 2278
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2294,   -- 2279
      .choose "left" (.lit 2),   -- 2280
      .br (.ne (.var "left") (.lit 0)) 2284,   -- 2281
      .assign "ret" (.var "left"),   -- 2282
      .jmp 2293,   -- 2283
      .assign "p" (.var "a3"),   -- 2284
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2292,   -- 2285
      .choose "left" (.lit 2),   -- 2286
      .br (.ne (.var "left") (.lit 0)) 2290,   -- 2287
      .assign "ret" (.var "left"),   -- 2288
      .jmp 2291,   -- 2289
      .choose "ret" (.lit 18446744073709551616),   -- 2290
      .jmp 2293,   -- 2291
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2292
      .jmp 2295,   -- 2293
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2294
      .jmp 2296,   -- 2295
      .jmp 2776,   -- 2296
      .br (.eq (.var "nr") (.sym "SYS_flock" 73)) 2300,   -- 2297
      .choose "ret" (.lit 18446744073709551616),   -- 2298
      .jmp 2776,   -- 2299
      .br (.eq (.var "nr") (.sym "SYS_fcntl" 72)) 2321,   -- 2300
      .assign "p" (.var "a2"),   -- 2301
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "FLOCK_LEN" 32)) (.lit 1))) 2309,   -- 2302
      .choose "left" (.lit 2),   -- 2303
      .br (.ne (.var "left") (.lit 0)) 2307,   -- 2304
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2305
      .jmp 2308,   -- 2306
      .choose "ret" (.lit 18446744073709551616),   -- 2307
      .jmp 2310,   -- 2308
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2309
      .br (.and (.eq (.var "a1") (.sym "F_GETLK" 5)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 2320,   -- 2310
      .assign "q" (.var "a2"),   -- 2311
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "FLOCK_LEN" 32)) (.lit 1))) 2318,   -- 2312
      .choose "left" (.lit 2),   -- 2313
      .br (.ne (.var "left") (.lit 0)) 2317,   -- 2314
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2315
      .jmp 2317,   -- 2316
      .jmp 2319,   -- 2317
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2318
      .jmp 2320,   -- 2319
      .jmp 2776,   -- 2320
      .br (.eq (.var "nr") (.sym "SYS_fchdir" 81)) 2324,   -- 2321
      .choose "ret" (.lit 18446744073709551616),   -- 2322
      .jmp 2776,   -- 2323
      .br (.eq (.var "nr") (.sym "SYS_chroot" 161)) 2335,   -- 2324
      .assign "p" (.var "a0"),   -- 2325
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2333,   -- 2326
      .choose "left" (.lit 2),   -- 2327
      .br (.ne (.var "left") (.lit 0)) 2331,   -- 2328
      .assign "ret" (.var "left"),   -- 2329
      .jmp 2332,   -- 2330
      .choose "ret" (.lit 18446744073709551616),   -- 2331
      .jmp 2334,   -- 2332
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2333
      .jmp 2776,   -- 2334
      .br (.eq (.var "nr") (.sym "SYS_pivot_root" 155)) 2354,   -- 2335
      .assign "p" (.var "a0"),   -- 2336
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2352,   -- 2337
      .choose "left" (.lit 2),   -- 2338
      .br (.ne (.var "left") (.lit 0)) 2342,   -- 2339
      .assign "ret" (.var "left"),   -- 2340
      .jmp 2351,   -- 2341
      .assign "p" (.var "a1"),   -- 2342
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2350,   -- 2343
      .choose "left" (.lit 2),   -- 2344
      .br (.ne (.var "left") (.lit 0)) 2348,   -- 2345
      .assign "ret" (.var "left"),   -- 2346
      .jmp 2349,   -- 2347
      .choose "ret" (.lit 18446744073709551616),   -- 2348
      .jmp 2351,   -- 2349
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2350
      .jmp 2353,   -- 2351
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2352
      .jmp 2776,   -- 2353
      .br (.eq (.var "nr") (.sym "SYS_mknod" 133)) 2365,   -- 2354
      .assign "p" (.var "a0"),   -- 2355
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2363,   -- 2356
      .choose "left" (.lit 2),   -- 2357
      .br (.ne (.var "left") (.lit 0)) 2361,   -- 2358
      .assign "ret" (.var "left"),   -- 2359
      .jmp 2362,   -- 2360
      .choose "ret" (.lit 18446744073709551616),   -- 2361
      .jmp 2364,   -- 2362
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2363
      .jmp 2776,   -- 2364
      .br (.eq (.var "nr") (.sym "SYS_mknodat" 259)) 2376,   -- 2365
      .assign "p" (.var "a1"),   -- 2366
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2374,   -- 2367
      .choose "left" (.lit 2),   -- 2368
      .br (.ne (.var "left") (.lit 0)) 2372,   -- 2369
      .assign "ret" (.var "left"),   -- 2370
      .jmp 2373,   -- 2371
      .choose "ret" (.lit 18446744073709551616),   -- 2372
      .jmp 2375,   -- 2373
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2374
      .jmp 2776,   -- 2375
      .br (.eq (.var "nr") (.sym "SYS_mremap" 25)) 2379,   -- 2376
      .choose "ret" (.lit 18446744073709551616),   -- 2377
      .jmp 2776,   -- 2378
      .br (.eq (.var "nr") (.sym "SYS_sysinfo" 99)) 2392,   -- 2379
      .assign "q" (.var "a0"),   -- 2380
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "SYSINFO_LEN" 112)) (.lit 1))) 2390,   -- 2381
      .choose "ret" (.lit 18446744073709551616),   -- 2382
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 2389,   -- 2383
      .choose "left" (.lit 2),   -- 2384
      .br (.ne (.var "left") (.lit 0)) 2388,   -- 2385
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2386
      .jmp 2388,   -- 2387
      .jmp 2389,   -- 2388
      .jmp 2391,   -- 2389
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2390
      .jmp 2776,   -- 2391
      .br (.eq (.var "nr") (.sym "SYS_faccessat2" 439)) 2409,   -- 2392
      .assign "a2" (.mod (.var "a2") (.sym "INT_ARG_SPAN" 4294967296)),   -- 2393
      .assign "a3" (.mod (.var "a3") (.sym "INT_ARG_SPAN" 4294967296)),   -- 2394
      .choose "ok" (.lit 2),   -- 2395
      .br (.eq (.var "ok") (.lit 1)) 2407,   -- 2396
      .assign "p" (.var "a1"),   -- 2397
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2405,   -- 2398
      .choose "left" (.lit 2),   -- 2399
      .br (.ne (.var "left") (.lit 0)) 2403,   -- 2400
      .assign "ret" (.var "left"),   -- 2401
      .jmp 2404,   -- 2402
      .choose "ret" (.lit 18446744073709551616),   -- 2403
      .jmp 2406,   -- 2404
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2405
      .jmp 2408,   -- 2406
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2407
      .jmp 2776,   -- 2408
      .br (.eq (.var "nr") (.sym "SYS_setitimer" 38)) 2433,   -- 2409
      .assign "p" (.var "a1"),   -- 2410
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "ITIMER_LEN" 32)) (.lit 1)))) 2421,   -- 2411
      .assign "left" (.lit 0),   -- 2412
      .br (.ne (.var "p") (.lit 0)) 2416,   -- 2413
      .choose "left" (.lit 2),   -- 2414
      .jmp 2416,   -- 2415
      .br (.ne (.var "left") (.lit 0)) 2419,   -- 2416
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2417
      .jmp 2420,   -- 2418
      .choose "ret" (.lit 18446744073709551616),   -- 2419
      .jmp 2422,   -- 2420
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2421
      .assign "q" (.var "a2"),   -- 2422
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) (.ne (.var "q") (.lit 0))) 2432,   -- 2423
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "ITIMER_LEN" 32)) (.lit 1))) 2430,   -- 2424
      .choose "left" (.lit 2),   -- 2425
      .br (.ne (.var "left") (.lit 0)) 2429,   -- 2426
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2427
      .jmp 2429,   -- 2428
      .jmp 2431,   -- 2429
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2430
      .jmp 2432,   -- 2431
      .jmp 2776,   -- 2432
      .br (.eq (.var "nr") (.sym "SYS_getitimer" 36)) 2446,   -- 2433
      .choose "ret" (.lit 18446744073709551616),   -- 2434
      .assign "q" (.var "a1"),   -- 2435
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) .tt) 2445,   -- 2436
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "ITIMER_LEN" 32)) (.lit 1))) 2443,   -- 2437
      .choose "left" (.lit 2),   -- 2438
      .br (.ne (.var "left") (.lit 0)) 2442,   -- 2439
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2440
      .jmp 2442,   -- 2441
      .jmp 2444,   -- 2442
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2443
      .jmp 2445,   -- 2444
      .jmp 2776,   -- 2445
      .br (.eq (.var "nr") (.sym "SYS_creat" 85)) 2457,   -- 2446
      .assign "p" (.var "a0"),   -- 2447
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2455,   -- 2448
      .choose "left" (.lit 2),   -- 2449
      .br (.ne (.var "left") (.lit 0)) 2453,   -- 2450
      .assign "ret" (.var "left"),   -- 2451
      .jmp 2454,   -- 2452
      .choose "ret" (.lit 18446744073709551616),   -- 2453
      .jmp 2456,   -- 2454
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2455
      .jmp 2776,   -- 2456
      .br (.eq (.var "nr") (.sym "SYS_time" 201)) 2470,   -- 2457
      .choose "ret" (.lit 18446744073709551616),   -- 2458
      .assign "q" (.var "a0"),   -- 2459
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) (.ne (.var "q") (.lit 0))) 2469,   -- 2460
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 2467,   -- 2461
      .choose "left" (.lit 2),   -- 2462
      .br (.ne (.var "left") (.lit 0)) 2466,   -- 2463
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2464
      .jmp 2466,   -- 2465
      .jmp 2468,   -- 2466
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2467
      .jmp 2469,   -- 2468
      .jmp 2776,   -- 2469
      .br (.eq (.var "nr") (.sym "SYS_gettimeofday" 96)) 2496,   -- 2470
      .choose "ret" (.lit 18446744073709551616),   -- 2471
      .assign "q" (.var "a0"),   -- 2472
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) (.ne (.var "q") (.lit 0))) 2482,   -- 2473
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 2480,   -- 2474
      .choose "left" (.lit 2),   -- 2475
      .br (.ne (.var "left") (.lit 0)) 2479,   -- 2476
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2477
      .jmp 2479,   -- 2478
      .jmp 2481,   -- 2479
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2480
      .jmp 2482,   -- 2481
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 2495,   -- 2482
      .choose "ret" (.lit 18446744073709551616),   -- 2483
      .assign "q" (.var "a1"),   -- 2484
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) (.ne (.var "q") (.lit 0))) 2494,   -- 2485
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 2492,   -- 2486
      .choose "left" (.lit 2),   -- 2487
      .br (.ne (.var "left") (.lit 0)) 2491,   -- 2488
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2489
      .jmp 2491,   -- 2490
      .jmp 2493,   -- 2491
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2492
      .jmp 2494,   -- 2493
      .jmp 2495,   -- 2494
      .jmp 2776,   -- 2495
      .br (.eq (.var "nr") (.sym "SYS_statx" 332)) 2523,   -- 2496
      .choose "ret" (.lit 18446744073709551616),   -- 2497
      .br (.eq (.var "ret") (.lit 0)) 2509,   -- 2498
      .assign "p" (.var "a1"),   -- 2499
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 2507,   -- 2500
      .choose "left" (.lit 2),   -- 2501
      .br (.ne (.var "left") (.lit 0)) 2505,   -- 2502
      .assign "ret" (.var "left"),   -- 2503
      .jmp 2506,   -- 2504
      .assign "ret" (.lit 0),   -- 2505
      .jmp 2508,   -- 2506
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2507
      .jmp 2509,   -- 2508
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 2522,   -- 2509
      .choose "ret" (.lit 18446744073709551616),   -- 2510
      .assign "q" (.var "a4"),   -- 2511
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) .tt) 2521,   -- 2512
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 256)) (.lit 1))) 2519,   -- 2513
      .choose "left" (.lit 2),   -- 2514
      .br (.ne (.var "left") (.lit 0)) 2518,   -- 2515
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2516
      .jmp 2518,   -- 2517
      .jmp 2520,   -- 2518
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2519
      .jmp 2521,   -- 2520
      .jmp 2522,   -- 2521
      .jmp 2776,   -- 2522
      .br (.eq (.var "nr") (.sym "SYS_fadvise64" 221)) 2526,   -- 2523
      .choose "ret" (.lit 18446744073709551616),   -- 2524
      .jmp 2776,   -- 2525
      .br (.eq (.var "nr") (.sym "SYS_sync_file_range" 277)) 2529,   -- 2526
      .choose "ret" (.lit 18446744073709551616),   -- 2527
      .jmp 2776,   -- 2528
      .br (.eq (.var "nr") (.sym "SYS_copy_file_range" 326)) 2581,   -- 2529
      .choose "ret" (.lit 18446744073709551616),   -- 2530
      .assign "p" (.var "a1"),   -- 2531
      .br (.and (.eq (.var "ret") (.lit 0)) (.ne (.var "p") (.lit 0))) 2541,   -- 2532
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 2539,   -- 2533
      .choose "left" (.lit 2),   -- 2534
      .br (.ne (.var "left") (.lit 0)) 2538,   -- 2535
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2536
      .jmp 2538,   -- 2537
      .jmp 2540,   -- 2538
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2539
      .jmp 2542,   -- 2540
      .assign "w" (.lit 0),   -- 2541
      .assign "p" (.var "a3"),   -- 2542
      .br (.and (.eq (.var "ret") (.lit 0)) (.ne (.var "p") (.lit 0))) 2552,   -- 2543
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 2550,   -- 2544
      .choose "left" (.lit 2),   -- 2545
      .br (.ne (.var "left") (.lit 0)) 2549,   -- 2546
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2547
      .jmp 2549,   -- 2548
      .jmp 2551,   -- 2549
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2550
      .jmp 2553,   -- 2551
      .assign "st" (.lit 0),   -- 2552
      .br (.eq (.var "ret") (.lit 0)) 2580,   -- 2553
      .choose "ret" (.lit 18446744073709551616),   -- 2554
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) (.and (.ne (.var "ret") (.lit 0)) (.ne (.var "a1") (.lit 0)))) 2567,   -- 2555
      .assign "q" (.var "a1"),   -- 2556
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) .tt) 2566,   -- 2557
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 2564,   -- 2558
      .choose "left" (.lit 2),   -- 2559
      .br (.ne (.var "left") (.lit 0)) 2563,   -- 2560
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2561
      .jmp 2563,   -- 2562
      .jmp 2565,   -- 2563
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2564
      .jmp 2566,   -- 2565
      .jmp 2567,   -- 2566
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) (.and (.ne (.var "ret") (.lit 0)) (.ne (.var "a3") (.lit 0)))) 2579,   -- 2567
      .assign "q" (.var "a3"),   -- 2568
      .br (.and (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) .tt) 2578,   -- 2569
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 8)) (.lit 1))) 2576,   -- 2570
      .choose "left" (.lit 2),   -- 2571
      .br (.ne (.var "left") (.lit 0)) 2575,   -- 2572
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2573
      .jmp 2575,   -- 2574
      .jmp 2577,   -- 2575
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2576
      .jmp 2578,   -- 2577
      .jmp 2579,   -- 2578
      .jmp 2580,   -- 2579
      .jmp 2776,   -- 2580
      .br (.eq (.var "nr") (.sym "SYS_clone3" 435)) 2637,   -- 2581
      .br (.lt (.lit 4096) (.var "a1")) 2585,   -- 2582
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 2583
      .jmp 2636,   -- 2584
      .br (.lt (.var "a1") (.lit 64)) 2588,   -- 2585
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2586
      .jmp 2636,   -- 2587
      .br (.lt (.var "a0") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "a1")) (.lit 1))) 2635,   -- 2588
      .assign "ret" (.lit 0),   -- 2589
      .assign "i" (.var "a1"),   -- 2590
      .br (.and (.ne (.var "i") (.lit 0)) (.eq (.var "ret") (.lit 0))) 2612,   -- 2591
      .assign "n" (.var "i"),   -- 2592
      .br (.lt (.lit 88) (.var "i")) 2599,   -- 2593
      .assign "n" (.sub (.var "i") (.lit 88)),   -- 2594
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 2598,   -- 2595
      .assign "n" (.sym "SCRATCH_LEN" 512),   -- 2596
      .jmp 2598,   -- 2597
      .jmp 2599,   -- 2598
      .assign "i" (.sub (.var "i") (.var "n")),   -- 2599
      .assign "p" (.add (.var "a0") (.var "i")),   -- 2600
      .br (.and (.lt (.var "n") (.add (.sym "SCRATCH_LEN" 512) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2610,   -- 2601
      .choose "left" (.lit 2),   -- 2602
      .br (.ne (.var "left") (.lit 0)) 2606,   -- 2603
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2604
      .jmp 2609,   -- 2605
      .br (.ne (.var "i") (.lit 0)) 2609,   -- 2606
      .choose "ret" (.lit 18446744073709551616),   -- 2607
      .jmp 2609,   -- 2608
      .jmp 2611,   -- 2609
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2610
      .jmp 2591,   -- 2611
      .br (.eq (.var "ret") (.lit 0)) 2634,   -- 2612
      .choose "ret" (.lit 18446744073709551616),   -- 2613
      .choose "a0" (.lit 18446744073709551616),   -- 2614
      .choose "a1" (.lit 18446744073709551616),   -- 2615
      .choose "a2" (.lit 18446744073709551616),   -- 2616
      .choose "a3" (.lit 18446744073709551616),   -- 2617
      .choose "a4" (.lit 18446744073709551616),   -- 2618
      .br (.eq (.var "ret") (.lit 0)) 2633,   -- 2619
      .assign "p" (.var "a2"),   -- 2620
      .assign "q" (.var "a3"),   -- 2621
      .br (.and (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) (.or (.eq (.var "q") (.lit 0)) (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))))) 2631,   -- 2622
      .choose "ret" (.lit 18446744073709551616),   -- 2623
      .br (.and (.ne (.var "p") (.lit 0)) (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521))) 2630,   -- 2624
      .choose "left" (.lit 2),   -- 2625
      .br (.ne (.var "left") (.lit 0)) 2629,   -- 2626
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2627
      .jmp 2629,   -- 2628
      .jmp 2630,   -- 2629
      .jmp 2632,   -- 2630
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2631
      .jmp 2633,   -- 2632
      .jmp 2634,   -- 2633
      .jmp 2636,   -- 2634
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2635
      .jmp 2776,   -- 2636
      .br (.eq (.var "nr") (.sym "SYS_prctl" 157)) 2686,   -- 2637
      .assign "a0" (.mod (.var "a0") (.sym "INT_ARG_SPAN" 4294967296)),   -- 2638
      .br (.eq (.var "a0") (.lit 15)) 2650,   -- 2639
      .assign "p" (.var "a1"),   -- 2640
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 15)) (.lit 1))) 2648,   -- 2641
      .choose "left" (.lit 2),   -- 2642
      .br (.ne (.var "left") (.lit 0)) 2646,   -- 2643
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2644
      .jmp 2647,   -- 2645
      .choose "ret" (.lit 18446744073709551616),   -- 2646
      .jmp 2649,   -- 2647
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2648
      .jmp 2685,   -- 2649
      .br (.eq (.var "a0") (.lit 16)) 2663,   -- 2650
      .assign "q" (.var "a1"),   -- 2651
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 16)) (.lit 1))) 2661,   -- 2652
      .choose "ret" (.lit 18446744073709551616),   -- 2653
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 2660,   -- 2654
      .choose "left" (.lit 2),   -- 2655
      .br (.ne (.var "left") (.lit 0)) 2659,   -- 2656
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2657
      .jmp 2659,   -- 2658
      .jmp 2660,   -- 2659
      .jmp 2662,   -- 2660
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2661
      .jmp 2685,   -- 2662
      .br (.eq (.var "a0") (.lit 23)) 2669,   -- 2663
      .br (.lt (.var "a1") (.lit 41)) 2667,   -- 2664
      .assign "ret" (.lit 1),   -- 2665
      .jmp 2668,   -- 2666
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2667
      .jmp 2685,   -- 2668
      .br (.eq (.var "a0") (.lit 3)) 2672,   -- 2669
      .choose "ret" (.lit 18446744073709551616),   -- 2670
      .jmp 2685,   -- 2671
      .br (.eq (.var "a0") (.lit 4)) 2678,   -- 2672
      .br (.lt (.var "a1") (.lit 2)) 2676,   -- 2673
      .choose "ret" (.lit 18446744073709551616),   -- 2674
      .jmp 2677,   -- 2675
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2676
      .jmp 2685,   -- 2677
      .br (.and (.eq (.var "a0") (.lit 38)) (.and (.eq (.var "a1") (.lit 1)) (.and (.eq (.var "a2") (.lit 0)) (.and (.eq (.var "a3") (.lit 0)) (.eq (.var "a4") (.lit 0)))))) 2681,   -- 2678
      .choose "ret" (.lit 18446744073709551616),   -- 2679
      .jmp 2685,   -- 2680
      .br (.and (.eq (.var "a0") (.lit 39)) (.and (.eq (.var "a1") (.lit 0)) (.and (.eq (.var "a2") (.lit 0)) (.and (.eq (.var "a3") (.lit 0)) (.eq (.var "a4") (.lit 0)))))) 2684,   -- 2681
      .choose "ret" (.lit 18446744073709551616),   -- 2682
      .jmp 2685,   -- 2683
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2684
      .jmp 2776,   -- 2685
      .br (.eq (.var "nr") (.sym "SYS_setuid" 105)) 2689,   -- 2686
      .choose "ret" (.lit 18446744073709551616),   -- 2687
      .jmp 2776,   -- 2688
      .br (.eq (.var "nr") (.sym "SYS_setgid" 106)) 2692,   -- 2689
      .choose "ret" (.lit 18446744073709551616),   -- 2690
      .jmp 2776,   -- 2691
      .br (.eq (.var "nr") (.sym "SYS_setreuid" 113)) 2695,   -- 2692
      .choose "ret" (.lit 18446744073709551616),   -- 2693
      .jmp 2776,   -- 2694
      .br (.eq (.var "nr") (.sym "SYS_setregid" 114)) 2698,   -- 2695
      .choose "ret" (.lit 18446744073709551616),   -- 2696
      .jmp 2776,   -- 2697
      .br (.eq (.var "nr") (.sym "SYS_setresuid" 117)) 2701,   -- 2698
      .choose "ret" (.lit 18446744073709551616),   -- 2699
      .jmp 2776,   -- 2700
      .br (.eq (.var "nr") (.sym "SYS_setresgid" 119)) 2704,   -- 2701
      .choose "ret" (.lit 18446744073709551616),   -- 2702
      .jmp 2776,   -- 2703
      .br (.or (.eq (.var "nr") (.sym "SYS_getresuid" 118)) (.eq (.var "nr") (.sym "SYS_getresgid" 120))) 2738,   -- 2704
      .choose "ret" (.lit 18446744073709551616),   -- 2705
      .assign "p" (.var "a0"),   -- 2706
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 2714,   -- 2707
      .choose "st" (.lit 18446744073709551616),   -- 2708
      .choose "left" (.lit 2),   -- 2709
      .br (.ne (.var "left") (.lit 0)) 2713,   -- 2710
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2711
      .jmp 2713,   -- 2712
      .jmp 2715,   -- 2713
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2714
      .br (.eq (.var "ret") (.lit 0)) 2737,   -- 2715
      .assign "p" (.var "a1"),   -- 2716
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 2724,   -- 2717
      .choose "st" (.lit 18446744073709551616),   -- 2718
      .choose "left" (.lit 2),   -- 2719
      .br (.ne (.var "left") (.lit 0)) 2723,   -- 2720
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2721
      .jmp 2723,   -- 2722
      .jmp 2725,   -- 2723
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2724
      .br (.eq (.var "ret") (.lit 0)) 2736,   -- 2725
      .assign "p" (.var "a2"),   -- 2726
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 2734,   -- 2727
      .choose "st" (.lit 18446744073709551616),   -- 2728
      .choose "left" (.lit 2),   -- 2729
      .br (.ne (.var "left") (.lit 0)) 2733,   -- 2730
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2731
      .jmp 2733,   -- 2732
      .jmp 2735,   -- 2733
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2734
      .jmp 2736,   -- 2735
      .jmp 2737,   -- 2736
      .jmp 2776,   -- 2737
      .br (.eq (.var "nr") (.sym "SYS_getgroups" 115)) 2756,   -- 2738
      .choose "ret" (.lit 18446744073709551616),   -- 2739
      .assign "n" (.var "ret"),   -- 2740
      .assign "p" (.var "a1"),   -- 2741
      .br (.lt (.var "n") (.lit 257)) 2755,   -- 2742
      .br (.eq (.var "n") (.lit 0)) 2746,   -- 2743
      .choose "ret" (.lit 18446744073709551616),   -- 2744
      .jmp 2754,   -- 2745
      .br (.and (.lt (.var "n") (.lit 257)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2753,   -- 2746
      .choose "left" (.lit 2),   -- 2747
      .br (.ne (.var "left") (.lit 0)) 2751,   -- 2748
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2749
      .jmp 2752,   -- 2750
      .choose "ret" (.lit 18446744073709551616),   -- 2751
      .jmp 2754,   -- 2752
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2753
      .jmp 2755,   -- 2754
      .jmp 2776,   -- 2755
      .br (.eq (.var "nr") (.sym "SYS_setgroups" 116)) 2774,   -- 2756
      .choose "ret" (.lit 18446744073709551616),   -- 2757
      .assign "n" (.var "ret"),   -- 2758
      .assign "p" (.var "a1"),   -- 2759
      .br (.lt (.var "n") (.lit 257)) 2773,   -- 2760
      .br (.eq (.var "n") (.lit 0)) 2764,   -- 2761
      .choose "ret" (.lit 18446744073709551616),   -- 2762
      .jmp 2772,   -- 2763
      .br (.and (.lt (.var "n") (.lit 257)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 2771,   -- 2764
      .choose "left" (.lit 2),   -- 2765
      .br (.ne (.var "left") (.lit 0)) 2769,   -- 2766
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2767
      .jmp 2770,   -- 2768
      .choose "ret" (.lit 18446744073709551616),   -- 2769
      .jmp 2772,   -- 2770
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2771
      .jmp 2773,   -- 2772
      .jmp 2776,   -- 2773
      .prim "sys_enosys",   -- 2774
      .assign "ret" (.sym "ERR(ENOSYS)" 18446744073709551578),   -- 2775
      .jmp 0   -- 2776
    ] := by
  decide

/-! ## The sites

The pcs of the calls that touch user memory, or hand a checked range
to the file layer: each the `choose` its call body compiles to, and
the calls that keep a pointer for a later use (set_tid_address,
clone's ctid, futex's word). -/

def sitePath : Nat := 125          -- left = exec_path(p)
def siteArgWord : Nat := 131       -- left = copy_in_word(v + 8 * i, &w); its word is 132
def siteArg : Nat := 141           -- left = exec_arg(i, w)
def siteEnvWord : Nat := 156      -- left = copy_in_word(e + 8 * j, &w); its word is 157
def siteEnv : Nat := 166          -- left = exec_env(j, w)
def siteWaitStatus : Nat := 191   -- left = copy_out_word(p, st)
def siteSigactionIn : Nat := 245  -- left = copy_in_scratch(p, SIGACTION_LEN)
def siteSigactionOut : Nat := 252 -- left = copy_out_scratch(q, SIGACTION_LEN)
def siteSigmaskIn : Nat := 266    -- left = copy_in_scratch(p, SIGSET_LEN)
def siteSigmaskOut : Nat := 273   -- left = copy_out_scratch(q, SIGSET_LEN)
def siteRlimitIn : Nat := 287     -- left = copy_in_scratch(p, RLIMIT_LEN)
def siteRlimitOut : Nat := 294    -- left = copy_out_scratch(q, RLIMIT_LEN)
def siteClock : Nat := 307        -- left = copy_out_scratch(q, TIMESPEC_LEN)
def siteSleep : Nat := 318        -- left = copy_in_scratch(p, TIMESPEC_LEN)
def siteTimerIn : Nat := 2414
def siteTimerOld : Nat := 2425
def siteTimerGet : Nat := 2438
def siteSysinfo : Nat := 2384     -- left = copy_out_scratch(q, SYSINFO_LEN)
def siteUname : Nat := 331        -- left = copy_out_scratch(q, UTS_LEN)
def siteRandom : Nat := 350       -- left = copy_out_random(p + i, k)
def siteGetFs : Nat := 371        -- left = copy_out_scratch(q, 8)
def siteTidAddress : Nat := 386   -- ret = sys_set_tid_address(p): the pointer kept for exit's write
def siteAltstackIn : Nat := 445   -- left = copy_in_scratch(p, STACK_T_LEN)
def siteAltstackOut : Nat := 452  -- left = copy_out_scratch(q, STACK_T_LEN)
def siteSigreturnUc : Nat := 463  -- left = copy_in_scratch(p, SIGFRAME_UC_LEN)
def siteSigreturnFp : Nat := 471  -- left = copy_in_fpu(w)
def siteCloneCtid : Nat := 220    -- ret = sys_clone(a0, a1, a2, a3, a4): q kept by the child for its exit's clear
def siteCloneTid : Nat := 222     -- left = clone_settid(p, ret)
def siteClockSleep : Nat := 514   -- left = copy_in_scratch(p, TIMESPEC_LEN), clock_nanosleep's
def siteFutexIn : Nat := 496      -- left = copy_in_scratch(p, TIMESPEC_LEN), the timeout
def siteFutex : Nat := 501        -- ret = sys_futex(w, ...): the word read under the sleepq lock
def siteWrite : Nat := 12         -- ret = sys_write(a0, p, n): the range handed to the file layer
def siteIovBase : Nat := 27       -- left = copy_in_word(v + 16 * j, &w), writev's; its word is 28
def siteIovLen : Nat := 34        -- left = copy_in_word(v + 16 * j + 8, &w); its word is 35
def siteWritevBuf : Nat := 42     -- ret = sys_write(a0, p, n), one iovec's range
def siteGIovBase : Nat := 70      -- left = copy_in_word(v + 16 * j, &w), a record file's writev; its word is 68
def siteGIovLen : Nat := 77       -- left = copy_in_word(v + 16 * j + 8, &w); its word is 75
def siteGatherIn : Nat := 93      -- left = vfs_copy_in_chunk(p + i, k), one chunk of an iovec gathered
def siteRead : Nat := 526         -- ret = sys_read(a0, p, n, false)
def siteRIovBase : Nat := 539     -- left = copy_in_word(v + 16 * j, &w), readv's; its word is 465
def siteRIovLen : Nat := 546      -- left = copy_in_word(v + 16 * j + 8, &w); its word is 472
def siteReadvBuf : Nat := 554     -- ret = sys_read(a0, p, n, true), one iovec's range
def sitePathOpen : Nat := 579     -- left = vfs_path_in(p), open's
def sitePathOpenat : Nat := 590   -- left = vfs_path_in(p), openat's
def siteFstatOut : Nat := 609     -- left = copy_out_scratch(q, STAT_LEN), fstat's
def sitePathStat : Nat := 620     -- left = vfs_path_in(p), stat's
def siteStatOut : Nat := 628      -- left = copy_out_scratch(q, STAT_LEN), stat's
def sitePathLstat : Nat := 641    -- left = vfs_path_in(p), lstat's
def siteLstatOut : Nat := 649     -- left = copy_out_scratch(q, STAT_LEN), lstat's
def sitePathFstatat : Nat := 662  -- left = vfs_path_in(p), newfstatat's
def siteFstatatOut : Nat := 670   -- left = copy_out_scratch(q, STAT_LEN), newfstatat's
def siteGetdents : Nat := 684     -- ret = sys_getdents64(a0, p, n)
def sitePathAccess : Nat := 703   -- left = vfs_path_in(p), access's
def sitePathFaccessat : Nat := 714-- left = vfs_path_in(p), faccessat's
def sitePathFaccessat2 : Nat := 2399 -- left = vfs_path_in(p), faccessat2's
def siteGetcwdOut : Nat := 734    -- left = copy_out_scratch(q, len), getcwd's: len is at most n
def sitePathChdir : Nat := 745    -- left = vfs_path_in(p), chdir's
def sitePathReadlinkat : Nat := 764 -- left = vfs_path_in(p), readlinkat's
def sitePathReadlink : Nat := 797 -- left = vfs_path_in(p), readlink's
def siteReadlinkatOut : Nat := 774 -- left = copy_out_scratch(q, len), readlinkat's: len ≤ n ≤ SCRATCH_LEN
def siteReadlinkOut : Nat := 807  -- left = copy_out_scratch(q, len), readlink's
def sitePipe2Out : Nat := 824     -- left = copy_out_scratch(q, 8), pipe2's
def sitePipeOut : Nat := 837      -- left = copy_out_scratch(q, 8), pipe's
def siteIoctlIn : Nat := 410      -- left = copy_in_scratch(p, n), ioctl's structure
def siteIoctlOut : Nat := 416     -- left = copy_out_scratch(p, n)
def sitePoll : Nat := 849         -- ret = sys_poll(p, a1, a2): the pollfds handed to the scan
def siteSigsuspendIn : Nat := 874 -- left = copy_in_scratch(p, SIGSET_LEN), rt_sigsuspend's set
def siteSelPairA : Nat := 894 -- left = copy_in_word(q, &w), pselect6's set address
def siteSelPairB : Nat := 902 -- left = copy_in_word(q, &w), pselect6's set size
def siteSelTimeA : Nat := 919 -- left = copy_in_word(q, &w), select's timeout, first word
def siteSelTimeB : Nat := 927 -- left = copy_in_word(q, &w), its second
def siteSelMask : Nat := 948 -- left = copy_in_word(q, &w), pselect6's set, at the address read
def siteSelIn0 : Nat := 966 -- left = copy_in_scratch(p, n), select's read set
def siteSelIn1 : Nat := 980 -- left = copy_in_scratch(p, n), its write set
def siteSelIn2 : Nat := 994 -- left = copy_in_scratch(p, n), its exception set
def siteSelOut0 : Nat := 1009 -- left = copy_out_scratch(p, n), the read set back
def siteSelOut1 : Nat := 1016 -- left = copy_out_scratch(p, n), the write set back
def siteSelOut2 : Nat := 1023 -- left = copy_out_scratch(p, n), the exception set back
def siteSelTimeOut : Nat := 1031 -- left = copy_out_scratch(q, TIMESPEC_LEN), the time left
def sitePpTimeA : Nat := 1047 -- left = copy_in_word(q, &w), ppoll's timeout, first word
def sitePpTimeB : Nat := 1055 -- left = copy_in_word(q, &w), its second
def sitePpMask : Nat := 1076 -- left = copy_in_word(q, &w), ppoll's set
def sitePpoll : Nat := 1092-- ret = sys_ppoll(p, a1, ...): ppoll's pollfds handed to the scan
def sitePpTimeOut : Nat := 1095-- left = copy_out_scratch(q, TIMESPEC_LEN), the time left
def siteAffinity : Nat := 1110 -- left = copy_out_scratch(q, n), sched_getaffinity's mask
def siteEpCtlIn : Nat := 1132 -- left = copy_in_scratch(p, EPOLL_EVENT_LEN), epoll_ctl's event
def siteEpMask : Nat := 1158 -- left = copy_in_word(q, &w), epoll_pwait's set
def siteWaitRuStatus : Nat := 1189 -- left = copy_out_word(p, st), wait4's with a rusage
def siteWaitRu : Nat := 1196 -- left = copy_out_scratch(q, RUSAGE_LEN), wait4's rusage
def siteGetrusage : Nat := 1211 -- left = copy_out_scratch(q, RUSAGE_LEN), getrusage's
def siteMountType : Nat := 1226  -- left = mount_type_in(p), mount's type
def siteMountSrc : Nat := 1238   -- left = vfs_path_in(p), mount's source
def siteMountData : Nat := 1250  -- left = mount_data_in(p), mount's data string
def sitePathMount : Nat := 1260  -- left = vfs_path_in(p), mount's target
def sitePathUmount : Nat := 1274 -- left = vfs_path_in(p), umount2's target
def siteConnectIn : Nat := 1291  -- left = copy_in_scratch(p, SOCKADDR_IN_LEN), connect's address
def sitePathUnlink : Nat := 1303 -- left = vfs_path_in(p), unlink's
def sitePathUnlinkat : Nat := 1314 -- left = vfs_path_in(p), unlinkat's
def siteSockpairOut : Nat := 1327  -- left = copy_out_scratch(q, 8), socketpair's
def siteSendtoBuf : Nat := 1344  -- ret = sys_write(a0, p, n), sendto's
def siteRecvfromBuf : Nat := 1356  -- ret = sys_read(a0, p, n, false), recvfrom's
def siteSendmsgIn : Nat := 1365  -- left = copy_in_scratch(p, MSGHDR_LEN), sendmsg's
def siteSendmsgName : Nat := 1375  -- left = copy_in_scratch(p, n), sendmsg's msg_name
def siteSendmsgCtl : Nat := 1395  -- left = sock_ctl_in(p + i, k), a chunk of sendmsg's control
def siteSIovBase : Nat := 1426  -- left = copy_in_word(v + 16 * j, &w), sendmsg's
def siteSIovLen : Nat := 1433  -- left = copy_in_word(v + 16 * j + 8, &w)
def siteSendmsgBuf : Nat := 1441  -- ret = sys_write(a0, p, n), one iovec of sendmsg's
def siteSGIovBase : Nat := 1469  -- left = copy_in_word(v + 16 * j, &w), sendmsg on a record file
def siteSGIovLen : Nat := 1476  -- left = copy_in_word(v + 16 * j + 8, &w)
def siteSGatherIn : Nat := 1492  -- left = vfs_copy_in_chunk(p + i, k), sendmsg's gather
def siteRecvmsgIn : Nat := 1526  -- left = copy_in_scratch(p, MSGHDR_LEN), recvmsg's
def siteMIovBase : Nat := 1540  -- left = copy_in_word(v + 16 * j, &w), recvmsg's
def siteMIovLen : Nat := 1547  -- left = copy_in_word(v + 16 * j + 8, &w)
def siteRecvmsgBuf : Nat := 1555  -- ret = sys_read(a0, p, n, false), one iovec of recvmsg's
def siteRecvmsgName : Nat := 1582  -- left = copy_out_scratch(p, n), recvmsg's msg_name
def siteRecvmsgCtl : Nat := 1600  -- left = sock_ctl_out(p + i, k), a chunk of recvmsg's control
def siteRecvmsgOut : Nat := 1620  -- left = copy_out_scratch(q, MSGHDR_LEN), recvmsg's msghdr
def siteSockoptLenIn : Nat := 1637  -- left = copy_in_scratch(p, 4), getsockopt's length
def siteSockoptOut : Nat := 1648  -- left = copy_out_scratch(p, n), getsockopt's value
def siteSockoptLenOut : Nat := 1654  -- left = copy_out_scratch(q, 4), getsockopt's length
def siteSetsockoptIn : Nat := 1670  -- left = copy_in_scratch(p, 4), setsockopt's value
def sitePathStatfs : Nat := 1681  -- left = vfs_path_in(p), statfs's
def siteStatfsOut : Nat := 1689   -- left = copy_out_scratch(q, STATFS_LEN), statfs's
def siteFstatfsOut : Nat := 1704  -- left = copy_out_scratch(q, STATFS_LEN), fstatfs's
def sitePathChmod : Nat := 1715  -- left = vfs_path_in(p), chmod's
def sitePathFchmodat : Nat := 1729  -- left = vfs_path_in(p), fchmodat's
def sitePathChown : Nat := 1740  -- left = vfs_path_in(p), chown's
def sitePathLchown : Nat := 1754  -- left = vfs_path_in(p), lchown's
def sitePathFchownat : Nat := 1765  -- left = vfs_path_in(p), fchownat's
def siteUtimensIn : Nat := 1778  -- left = copy_in_scratch(q, UTIMENS_LEN), utimensat's times
def sitePathUtimensat : Nat := 1788  -- left = vfs_path_in(p), utimensat's
def sitePathTruncate : Nat := 1804  -- left = vfs_path_in(p), truncate's
def sitePread : Nat := 1819  -- ret = sys_pread64(a0, p, n, a3)
def sitePwrite : Nat := 1827  -- ret = sys_pwrite64(a0, p, n, a3)

set_option maxRecDepth 100000 in
def sitePathMkdir : Nat := 1837
def sitePathRmdir : Nat := 1848
def sitePathMkdirat : Nat := 1859
def sitePath2Link : Nat := 1870  -- left = vfs_path2_in(p), link's old path
def sitePathLink : Nat := 1876  -- left = vfs_path_in(p), link's new
def sitePath2Symlink : Nat := 1889  -- left = vfs_path2_in(p), symlink's target
def sitePathSymlink : Nat := 1895  -- left = vfs_path_in(p), symlink's new
def sitePath2Linkat : Nat := 1910  -- left = vfs_path2_in(p), linkat's old path
def sitePathLinkat : Nat := 1916  -- left = vfs_path_in(p), linkat's new
def sitePath2Symlinkat : Nat := 1930  -- left = vfs_path2_in(p), symlinkat's target
def sitePathSymlinkat : Nat := 1936  -- left = vfs_path_in(p), symlinkat's new
def siteBindIn : Nat := 1956  -- left = copy_in_scratch(p, n), bind's address
def siteSnameLenIn : Nat := 1973  -- left = copy_in_scratch(p, 4), getsockname's length
def siteSnameOut : Nat := 1984  -- left = copy_out_scratch(p, n), getsockname's address
def siteSnameLenOut : Nat := 1990  -- left = copy_out_scratch(q, 4), getsockname's length
def sitePnameLenIn : Nat := 2008  -- left = copy_in_scratch(p, 4), getpeername's length
def sitePnameOut : Nat := 2019  -- left = copy_out_scratch(p, n), getpeername's address
def sitePnameLenOut : Nat := 2025  -- left = copy_out_scratch(q, 4), getpeername's length
def siteSendtoName : Nat := 2047  -- left = copy_in_scratch(p, n), sendto's address
def siteSendtoNBuf : Nat := 2060  -- ret = sys_write(a0, p, n), sendto's with an address
def siteRecvfromNBuf : Nat := 2073  -- ret = sys_read(a0, p, n, false), recvfrom's with an address
def siteRfromLenIn : Nat := 2081  -- left = copy_in_scratch(p, 4), recvfrom's address length
def siteRfromName : Nat := 2092  -- left = copy_out_scratch(p, n), recvfrom's source
def siteRfromLenOut : Nat := 2098  -- left = copy_out_scratch(q, 4), recvfrom's address length
def siteDevnameIn : Nat := 2121  -- left = copy_in_scratch(p, n), structured option or device name
def siteAcceptLenIn : Nat := 2141  -- left = copy_in_scratch(p, 4), accept's address length
def siteAcceptOut : Nat := 2152  -- left = copy_out_scratch(p, n), accept's address
def siteAcceptLenOut : Nat := 2158  -- left = copy_out_scratch(q, 4), accept's address length
def siteAccept4LenIn : Nat := 2182  -- left = copy_in_scratch(p, 4), accept4's address length
def siteAccept4Out : Nat := 2193  -- left = copy_out_scratch(p, n), accept4's address
def siteAccept4LenOut : Nat := 2199  -- left = copy_out_scratch(q, 4), accept4's address length
def siteConnNameIn : Nat := 2226  -- left = copy_in_scratch(p, n), connect's address of any other length
def sitePath2Rename : Nat := 2240
def sitePathRename : Nat := 2246
def sitePath2Renameat : Nat := 2259
def sitePathRenameat : Nat := 2265
def sitePath2Renameat2 : Nat := 2280
def sitePathRenameat2 : Nat := 2286
def sitePathChroot : Nat := 2327
def sitePath2Pivot : Nat := 2338
def sitePathPivot : Nat := 2344
def sitePathMknod : Nat := 2357
def sitePathMknodat : Nat := 2368
def sitePathCreat : Nat := 2449
def siteLockIn : Nat := 2303
def siteTime : Nat := 2462
def siteTimeval : Nat := 2475
def siteTimezone : Nat := 2487
def sitePathStatx : Nat := 2501
def siteStatxOut : Nat := 2514
def siteRangeSrcIn : Nat := 2534
def siteRangeDstIn : Nat := 2545
def siteRangeSrcOut : Nat := 2559
def siteRangeDstOut : Nat := 2571
def siteCloneArgs : Nat := 2602
def siteClone3Ctid : Nat := 2623
def siteClone3Tid : Nat := 2625
def siteNameIn : Nat := 2642
def siteRealId : Nat := 2709
def siteEffectiveId : Nat := 2719
def siteSavedId : Nat := 2729
def siteGroupsOut : Nat := 2747
def siteGroupsIn : Nat := 2765
def siteNameOut : Nat := 2655
def siteLockOut : Nat := 2313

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
    prog[siteTimerIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteTimerOld]? = some (.choose "left" (.lit 2)) ∧
    prog[siteTimerGet]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSysinfo]? = some (.choose "left" (.lit 2)) ∧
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
    prog[sitePathFaccessat2]? = some (.choose "left" (.lit 2)) ∧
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
    prog[siteGetrusage]? = some (.choose "left" (.lit 2)) ∧
    prog[siteMountType]? = some (.choose "left" (.lit 2)) ∧
    prog[siteMountSrc]? = some (.choose "left" (.lit 2)) ∧
    prog[siteMountData]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathMount]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathUmount]? = some (.choose "left" (.lit 2)) ∧
    prog[siteConnectIn]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathUnlink]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathUnlinkat]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

set_option maxRecDepth 100000 in
theorem sites_are_calls_sock :
    prog[siteSockpairOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSendtoBuf]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteRecvfromBuf]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteSendmsgIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSendmsgCtl]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSIovBase]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSIovLen]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSendmsgBuf]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteSGIovBase]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSGIovLen]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSGatherIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRecvmsgIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteMIovBase]? = some (.choose "left" (.lit 2)) ∧
    prog[siteMIovLen]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRecvmsgBuf]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteRecvmsgCtl]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRecvmsgOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSockoptLenIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSockoptOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSockoptLenOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSetsockoptIn]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathStatfs]? = some (.choose "left" (.lit 2)) ∧
    prog[siteStatfsOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteFstatfsOut]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathChmod]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathFchmodat]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathChown]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathLchown]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathFchownat]? = some (.choose "left" (.lit 2)) ∧
    prog[siteUtimensIn]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathUtimensat]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathTruncate]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePread]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[sitePwrite]? = some (.choose "ret" (.lit 18446744073709551616)) := by
  rw [prog_eq]; decide

set_option maxRecDepth 100000 in
theorem sites_are_calls_dirs :
    prog[sitePathMkdir]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathRmdir]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathMkdirat]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

set_option maxRecDepth 100000 in
theorem sites_are_calls_links :
    prog[sitePath2Link]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathLink]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePath2Symlink]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathSymlink]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePath2Linkat]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathLinkat]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePath2Symlinkat]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathSymlinkat]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

set_option maxRecDepth 100000 in
theorem sites_are_calls_names :
    prog[siteSendmsgName]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRecvmsgName]? = some (.choose "left" (.lit 2)) ∧
    prog[siteBindIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSnameLenIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSnameOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSnameLenOut]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePnameLenIn]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePnameOut]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePnameLenOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSendtoName]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSendtoNBuf]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteRecvfromNBuf]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteRfromLenIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRfromName]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRfromLenOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteDevnameIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteAcceptLenIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteAcceptOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteAcceptLenOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteAccept4LenIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteAccept4Out]? = some (.choose "left" (.lit 2)) ∧
    prog[siteAccept4LenOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteConnNameIn]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePath2Rename]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathRename]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePath2Renameat]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathRenameat]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePath2Renameat2]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathRenameat2]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

set_option maxRecDepth 100000 in
theorem sites_are_calls_tail :
    prog[sitePathChroot]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePath2Pivot]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathPivot]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathMknod]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathMknodat]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathCreat]? = some (.choose "left" (.lit 2)) ∧
    prog[siteLockIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteTime]? = some (.choose "left" (.lit 2)) ∧
    prog[siteTimeval]? = some (.choose "left" (.lit 2)) ∧
    prog[siteTimezone]? = some (.choose "left" (.lit 2)) ∧
    prog[sitePathStatx]? = some (.choose "left" (.lit 2)) ∧
    prog[siteStatxOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRangeSrcIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRangeDstIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRangeSrcOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRangeDstOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteCloneArgs]? = some (.choose "left" (.lit 2)) ∧
    prog[siteClone3Ctid]? = some (.choose "ret" (.lit 18446744073709551616)) ∧
    prog[siteNameIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteRealId]? = some (.choose "left" (.lit 2)) ∧
    prog[siteEffectiveId]? = some (.choose "left" (.lit 2)) ∧
    prog[siteSavedId]? = some (.choose "left" (.lit 2)) ∧
    prog[siteGroupsOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteGroupsIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteNameOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteClone3Tid]? = some (.choose "left" (.lit 2)) ∧
    prog[siteLockOut]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

local notation "T" => (140737488355328 : Nat)

/-- Inside execve after its three pointers passed the check (the
pointers are not written again there). -/
def execRange (pc : Nat) : Prop := 124 ≤ pc ∧ pc ≤ 183
/-- Inside wait4 after the status pointer passed the check. -/
def waitRange (pc : Nat) : Prop := 189 ≤ pc ∧ pc ≤ 190

set_option maxRecDepth 4000 in
/-- A CPU at a site holds that site's checked range; a CPU inside a
checked block still holds the block's pointers as checked, and inside
getrandom's chunk loop the loop's bookkeeping: `i ≤ n` throughout,
`i + k ≤ n` once the chunk is cut (and `SYS_WRITE_MAX < k` at the
instruction that caps it), `k ≤ SYS_WRITE_MAX` once it is capped. The
blocks are named by pc (prog_eq): write's, read's and getdents64's
range call straight after its check; writev's and readv's vectors
(20..111 and 534..566, with `j < c` from the loop's test to its
increment, 27..48 and 70..101 in writev's two loops) and each iovec's
range call after its check; a record file's gather (85..98): each
iovec's range checked, `tot + n ≤ rec` from its check, the stage's
room `rec` nonzero from 62 and at most RECORD_MSG_MAX from 65 to the
stage's return at 115, and
the chunk loop's bookkeeping as getrandom's, so the chunk copied in
is inside the iovec and the append at `tot + i` of `k` bytes inside
the stage (95: `tot + i + k ≤ rec`); getrandom's
chunk loop (343..354); execve's block; wait4's status; the in-and-out
blocks of rt_sigaction, rt_sigprocmask, prlimit64 and sigaltstack;
the out blocks of clock_gettime, getitimer, setitimer, uname, sysinfo,
 arch_prctl's ARCH_GET_FS,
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
(882..1100): each pair of words inside its checked sixteen bytes
(893..902, 918..927, 1046..1055) with `q` the word's address at each
site, a signal set's word straight after its check (947, 1075),
`n ≤ SEL_SET_BYTES` from select's length to its end (962..1034) with
each set's range checked straight before its copy, ppoll's pollfds as
poll's (1091..1092), and the time left's address checked again
straight before its copy; and sched_getaffinity's count, `n ≤
CPUMASK_LEN` from its cap to the copy (1108..1110), its range checked
straight before the copy; wait4's with a rusage (1183..1205): its
status as wait4's (1187..1189), and its rusage's range, as
getrusage's, checked straight before its copy; and mount's three
strings and its target, and umount2's target, each checked straight
before its copy; unlink's and unlinkat's paths likewise. -/
def InvCpu (c : Cpu) : Prop :=
  (c.pc = siteWrite → c.l "p" + c.l "n" ≤ T) ∧
  (20 ≤ c.pc ∧ c.pc ≤ 111 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (27 ≤ c.pc ∧ c.pc ≤ 48 → c.l "j" < c.l "c") ∧
  (70 ≤ c.pc ∧ c.pc ≤ 101 → c.l "j" < c.l "c") ∧
  (c.pc = siteGIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteGIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (85 ≤ c.pc ∧ c.pc ≤ 98 → c.l "p" + c.l "n" ≤ T) ∧
  (62 ≤ c.pc ∧ c.pc ≤ 115 → c.l "rec" ≠ 0) ∧
  (65 ≤ c.pc ∧ c.pc ≤ 115 → c.l "rec" ≤ 65507) ∧
  (86 ≤ c.pc ∧ c.pc ≤ 100 → c.l "tot" + c.l "n" ≤ c.l "rec") ∧
  (67 ≤ c.pc ∧ c.pc ≤ 113 → c.l "tot" ≤ c.l "rec") ∧
  (c.pc = 113 → c.l "ok" = 1 ∧ c.l "tot" ≠ 0 ∧ c.l "tot" ≤ c.l "rec") ∧
  (87 ≤ c.pc ∧ c.pc ≤ 98 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 89 → c.l "i" < c.l "n") ∧
  (c.pc = 90 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 91 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (92 ≤ c.pc ∧ c.pc ≤ 96 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteGatherIn → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (c.pc = 95 → c.l "k" ≤ 256 ∧ c.l "tot" + c.l "i" + c.l "k" ≤ c.l "rec") ∧
  (c.pc = siteIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteWritevBuf → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteRead → c.l "p" + c.l "n" ≤ T) ∧
  (534 ≤ c.pc ∧ c.pc ≤ 566 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (539 ≤ c.pc ∧ c.pc ≤ 560 → c.l "j" < c.l "c") ∧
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
  (c.pc = sitePathFaccessat2 → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathChdir → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathReadlinkat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathReadlink → c.l "p" + 256 ≤ T) ∧
  (761 ≤ c.pc ∧ c.pc ≤ 774 → c.l "n" ≤ 512) ∧
  (772 ≤ c.pc ∧ c.pc ≤ 774 → c.l "len" ≤ c.l "n") ∧
  (c.pc = siteReadlinkatOut → c.l "q" + c.l "len" ≤ T) ∧
  (794 ≤ c.pc ∧ c.pc ≤ 807 → c.l "n" ≤ 512) ∧
  (805 ≤ c.pc ∧ c.pc ≤ 807 → c.l "len" ≤ c.l "n") ∧
  (c.pc = siteReadlinkOut → c.l "q" + c.l "len" ≤ T) ∧
  (822 ≤ c.pc ∧ c.pc ≤ 828 → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePipe2Out → c.l "q" + 8 ≤ T) ∧
  (835 ≤ c.pc ∧ c.pc ≤ 841 → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePipeOut → c.l "q" + 8 ≤ T) ∧
  (405 ≤ c.pc ∧ c.pc ≤ 420 → c.l "n" ≤ 512) ∧
  (410 ≤ c.pc ∧ c.pc ≤ 420 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteIoctlIn → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteIoctlOut → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = 848 → c.l "n" = c.l "a1" * 8) ∧
  (c.pc = sitePoll → c.l "a1" ≤ 1024 ∧ c.l "n" = c.l "a1" * 8 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (607 ≤ c.pc ∧ c.pc ≤ 613 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteFstatOut → c.l "q" + 144 ≤ T) ∧
  (626 ≤ c.pc ∧ c.pc ≤ 632 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteStatOut → c.l "q" + 144 ≤ T) ∧
  (647 ≤ c.pc ∧ c.pc ≤ 653 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteLstatOut → c.l "q" + 144 ≤ T) ∧
  (668 ≤ c.pc ∧ c.pc ≤ 674 → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteFstatatOut → c.l "q" + 144 ≤ T) ∧
  (729 ≤ c.pc ∧ c.pc ≤ 734 → c.l "q" + c.l "n" ≤ T) ∧
  (731 ≤ c.pc ∧ c.pc ≤ 734 → c.l "len" ≤ c.l "n") ∧
  (c.pc = siteGetcwdOut → c.l "q" + c.l "len" ≤ T) ∧
  (343 ≤ c.pc ∧ c.pc ≤ 354 → c.l "p" + c.l "n" ≤ T) ∧
  (344 ≤ c.pc ∧ c.pc ≤ 354 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 346 → c.l "i" < c.l "n") ∧
  (c.pc = 347 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 348 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (349 ≤ c.pc ∧ c.pc ≤ 352 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteRandom → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (execRange c.pc → c.l "p" + 256 ≤ T ∧ c.l "v" + 4096 ≤ T ∧ c.l "e" + 4096 ≤ T) ∧
  (c.pc = sitePath → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteArgWord → c.l "v" + 8 * c.l "i" + 8 ≤ T) ∧
  (c.pc = siteArg → c.l "w" + 4096 ≤ T) ∧
  (c.pc = siteEnvWord → c.l "e" + 8 * c.l "j" + 8 ≤ T) ∧
  (c.pc = siteEnv → c.l "w" + 4096 ≤ T) ∧
  (waitRange c.pc → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteWaitStatus → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (243 ≤ c.pc ∧ c.pc ≤ 257 → (c.l "p" = 0 ∨ c.l "p" + 32 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 32 ≤ T)) ∧
  (c.pc = siteSigactionIn → c.l "p" ≠ 0 ∧ c.l "p" + 32 ≤ T) ∧
  (c.pc = siteSigactionOut → c.l "q" ≠ 0 ∧ c.l "q" + 32 ≤ T) ∧
  (264 ≤ c.pc ∧ c.pc ≤ 278 → (c.l "p" = 0 ∨ c.l "p" + 8 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 8 ≤ T)) ∧
  (c.pc = siteSigmaskIn → c.l "p" ≠ 0 ∧ c.l "p" + 8 ≤ T) ∧
  (c.pc = siteSigmaskOut → c.l "q" ≠ 0 ∧ c.l "q" + 8 ≤ T) ∧
  (285 ≤ c.pc ∧ c.pc ≤ 299 → (c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 16 ≤ T)) ∧
  (c.pc = siteRlimitIn → c.l "p" ≠ 0 ∧ c.l "p" + 16 ≤ T) ∧
  (c.pc = siteRlimitOut → c.l "q" ≠ 0 ∧ c.l "q" + 16 ≤ T) ∧
  (305 ≤ c.pc ∧ c.pc ≤ 312 → c.l "q" + 16 ≤ T) ∧
  (c.pc = siteClock → c.l "q" + 16 ≤ T) ∧
  (2382 ≤ c.pc ∧ c.pc ≤ 2389 → c.l "q" + 112 ≤ T) ∧
  (2412 ≤ c.pc ∧ c.pc ≤ 2413 → c.l "p" = 0 ∨ c.l "p" + 32 ≤ T) ∧
  (c.pc = siteTimerIn → c.l "p" + 32 ≤ T) ∧
  (c.pc = siteTimerOld → c.l "q" + 32 ≤ T) ∧
  (c.pc = siteTimerGet → c.l "q" + 32 ≤ T) ∧
  (c.pc = siteSysinfo → c.l "q" + 112 ≤ T) ∧
  (329 ≤ c.pc ∧ c.pc ≤ 336 → c.l "q" + 390 ≤ T) ∧
  (c.pc = siteUname → c.l "q" + 390 ≤ T) ∧
  (369 ≤ c.pc ∧ c.pc ≤ 376 → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteGetFs → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSleep → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteClockSleep → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSigsuspendIn → c.l "p" + 8 ≤ T) ∧
  (c.pc = 384 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteTidAddress → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (443 ≤ c.pc ∧ c.pc ≤ 457 → (c.l "p" = 0 ∨ c.l "p" + 24 ≤ T) ∧ (c.l "q" = 0 ∨ c.l "q" + 24 ≤ T)) ∧
  (c.pc = siteAltstackIn → c.l "p" ≠ 0 ∧ c.l "p" + 24 ≤ T) ∧
  (c.pc = siteAltstackOut → c.l "q" ≠ 0 ∧ c.l "q" + 24 ≤ T) ∧
  (c.pc = siteSigreturnUc → c.l "p" + 304 ≤ T) ∧
  (c.pc = siteSigreturnFp → c.l "w" + 512 ≤ T) ∧
  (c.pc = 486 → c.l "a0" + 4 ≤ T) ∧
  (c.pc = 487 → c.l "w" + 4 ≤ T) ∧
  (489 ≤ c.pc ∧ c.pc ≤ 501 → c.l "w" + 4 ≤ T) ∧
  (494 ≤ c.pc ∧ c.pc ≤ 498 → c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧
  (c.pc = siteFutexIn → c.l "p" ≠ 0 ∧ c.l "p" + 16 ≤ T) ∧
  (220 ≤ c.pc ∧ c.pc ≤ 223 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteCloneCtid → c.l "q" = 0 ∨ c.l "q" + 4 ≤ T) ∧
  (c.pc = siteCloneTid → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteFutex → c.l "w" + 4 ≤ T) ∧
  (893 ≤ c.pc ∧ c.pc ≤ 902 → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSelPairA → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSelPairB → c.l "q" + 8 ≤ T) ∧
  (918 ≤ c.pc ∧ c.pc ≤ 927 → c.l "p" + 16 ≤ T) ∧
  (c.pc = siteSelTimeA → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSelTimeB → c.l "q" + 8 ≤ T) ∧
  (c.pc = 947 → c.l "p" + 8 ≤ T) ∧
  (c.pc = siteSelMask → c.l "q" + 8 ≤ T) ∧
  (962 ≤ c.pc ∧ c.pc ≤ 1034 → c.l "n" ≤ 128) ∧
  (c.pc = siteSelIn0 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelIn1 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelIn2 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut0 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut1 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelOut2 → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSelTimeOut → c.l "q" + 16 ≤ T) ∧
  (1046 ≤ c.pc ∧ c.pc ≤ 1055 → c.l "p" + 16 ≤ T) ∧
  (c.pc = sitePpTimeA → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePpTimeB → c.l "q" + 8 ≤ T) ∧
  (c.pc = 1075 → c.l "p" + 8 ≤ T) ∧
  (c.pc = sitePpMask → c.l "q" + 8 ≤ T) ∧
  (c.pc = 1091 → c.l "n" = c.l "a1" * 8) ∧
  (c.pc = sitePpoll → c.l "a1" ≤ 1024 ∧ c.l "n" = c.l "a1" * 8 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePpTimeOut → c.l "q" + 16 ≤ T) ∧
  (1108 ≤ c.pc ∧ c.pc ≤ 1109 → c.l "n" ≤ 32) ∧
  (c.pc = siteAffinity → c.l "n" ≤ 32 ∧ c.l "q" + c.l "n" ≤ T) ∧
  (1130 ≤ c.pc ∧ c.pc ≤ 1134 → c.l "p" = 0 ∨ c.l "p" + 12 ≤ T) ∧
  (c.pc = siteEpCtlIn → c.l "p" ≠ 0 ∧ c.l "p" + 12 ≤ T) ∧
  (c.pc = 1157 → c.l "p" + 8 ≤ T) ∧
  (c.pc = siteEpMask → c.l "q" + 8 ≤ T) ∧
  (1175 ≤ c.pc ∧ c.pc ≤ 1176 → c.l "c" ≤ 64) ∧
  (c.pc = 1177 → c.l "c" * 12 ≤ c.l "n" ∧ c.l "c" ≤ 64) ∧
  (c.pc = 1178 → c.l "c" ≤ 64 ∧ c.l "c" * 12 ≤ c.l "n" ∧ c.l "p" + c.l "n" ≤ T) ∧
  (1187 ≤ c.pc ∧ c.pc ≤ 1188 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteWaitRuStatus → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteWaitRu → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteGetrusage → c.l "q" + 144 ≤ T) ∧
  (c.pc = siteMountType → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteMountSrc → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteMountData → c.l "p" + 512 ≤ T) ∧
  (c.pc = sitePathMount → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathUmount → c.l "p" + 256 ≤ T) ∧
  (1289 ≤ c.pc ∧ c.pc ≤ 1293 → c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧
  (c.pc = siteConnectIn → c.l "p" ≠ 0 ∧ c.l "p" + 16 ≤ T) ∧
  (c.pc = sitePathUnlink → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathUnlinkat → c.l "p" + 256 ≤ T) ∧
  (1325 ≤ c.pc ∧ c.pc ≤ 1327 → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSockpairOut → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteSendtoBuf → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteRecvfromBuf → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSendmsgIn → c.l "p" + 56 ≤ T) ∧
  (1388 ≤ c.pc ∧ c.pc ≤ 1399 → c.l "p" + c.l "n" ≤ T) ∧
  (1389 ≤ c.pc ∧ c.pc ≤ 1399 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 1391 → c.l "i" < c.l "n") ∧
  (c.pc = 1392 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 1393 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (1394 ≤ c.pc ∧ c.pc ≤ 1397 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteSendmsgCtl → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (1419 ≤ c.pc ∧ c.pc ≤ 1510 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (1426 ≤ c.pc ∧ c.pc ≤ 1447 → c.l "j" < c.l "c") ∧
  (1469 ≤ c.pc ∧ c.pc ≤ 1500 → c.l "j" < c.l "c") ∧
  (c.pc = siteSGIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteSGIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (1484 ≤ c.pc ∧ c.pc ≤ 1497 → c.l "p" + c.l "n" ≤ T) ∧
  (1461 ≤ c.pc ∧ c.pc ≤ 1514 → c.l "rec" ≠ 0) ∧
  (1464 ≤ c.pc ∧ c.pc ≤ 1514 → c.l "rec" ≤ 65507) ∧
  (1485 ≤ c.pc ∧ c.pc ≤ 1499 → c.l "tot" + c.l "n" ≤ c.l "rec") ∧
  (1466 ≤ c.pc ∧ c.pc ≤ 1512 → c.l "tot" ≤ c.l "rec") ∧
  (c.pc = 1512 → c.l "ok" = 1 ∧ c.l "tot" ≠ 0 ∧ c.l "tot" ≤ c.l "rec") ∧
  (1486 ≤ c.pc ∧ c.pc ≤ 1497 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 1488 → c.l "i" < c.l "n") ∧
  (c.pc = 1489 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 1490 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (1491 ≤ c.pc ∧ c.pc ≤ 1495 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteSGatherIn → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (c.pc = 1494 → c.l "k" ≤ 256 ∧ c.l "tot" + c.l "i" + c.l "k" ≤ c.l "rec") ∧
  (c.pc = siteSIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteSIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteSendmsgBuf → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteRecvmsgIn → c.l "p" + 56 ≤ T) ∧
  (1535 ≤ c.pc ∧ c.pc ≤ 1567 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (1540 ≤ c.pc ∧ c.pc ≤ 1561 → c.l "j" < c.l "c") ∧
  (c.pc = siteMIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteMIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteRecvmsgBuf → c.l "p" + c.l "n" ≤ T) ∧
  (1593 ≤ c.pc ∧ c.pc ≤ 1604 → c.l "p" + c.l "n" ≤ T) ∧
  (1594 ≤ c.pc ∧ c.pc ≤ 1604 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 1596 → c.l "i" < c.l "n") ∧
  (c.pc = 1597 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 1598 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (1599 ≤ c.pc ∧ c.pc ≤ 1602 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteRecvmsgCtl → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (c.pc = siteRecvmsgOut → c.l "q" + 56 ≤ T) ∧
  (1636 ≤ c.pc ∧ c.pc ≤ 1654 → c.l "q" + 4 ≤ T) ∧
  (c.pc = siteSockoptLenIn → c.l "p" + 4 ≤ T) ∧
  (1644 ≤ c.pc ∧ c.pc ≤ 1648 → c.l "n" ≤ 64) ∧
  (1646 ≤ c.pc ∧ c.pc ≤ 1648 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSockoptOut → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSockoptLenOut → c.l "q" + 4 ≤ T) ∧
  (c.pc = siteSetsockoptIn → c.l "p" + 4 ≤ T) ∧
  (c.pc = sitePathStatfs → c.l "p" + 256 ≤ T) ∧
  (1687 ≤ c.pc ∧ c.pc ≤ 1693 → c.l "q" + 120 ≤ T) ∧
  (c.pc = siteStatfsOut → c.l "q" + 120 ≤ T) ∧
  (1702 ≤ c.pc ∧ c.pc ≤ 1708 → c.l "q" + 120 ≤ T) ∧
  (c.pc = siteFstatfsOut → c.l "q" + 120 ≤ T) ∧
  (c.pc = sitePathChmod → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathFchmodat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathChown → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathLchown → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathFchownat → c.l "p" + 256 ≤ T) ∧
  (1776 ≤ c.pc ∧ c.pc ≤ 1780 → c.l "q" = 0 ∨ c.l "q" + 32 ≤ T) ∧
  (c.pc = siteUtimensIn → c.l "q" ≠ 0 ∧ c.l "q" + 32 ≤ T) ∧
  (c.pc = sitePathUtimensat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathTruncate → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePread → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePwrite → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePathMkdir → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathRmdir → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathMkdirat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePath2Link → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathLink → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePath2Symlink → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathSymlink → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePath2Linkat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathLinkat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePath2Symlinkat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathSymlinkat → c.l "p" + 256 ≤ T) ∧
  (1372 ≤ c.pc ∧ c.pc ≤ 1375 → c.l "n" ≤ 128) ∧
  (c.pc = siteSendmsgName → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (1579 ≤ c.pc ∧ c.pc ≤ 1582 → c.l "n" ≤ 128) ∧
  (c.pc = siteRecvmsgName → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (1951 ≤ c.pc ∧ c.pc ≤ 1956 → c.l "n" ≤ 128) ∧
  (c.pc = siteBindIn → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (1972 ≤ c.pc ∧ c.pc ≤ 1990 → c.l "q" + 4 ≤ T) ∧
  (c.pc = siteSnameLenIn → c.l "p" + 4 ≤ T) ∧
  (1980 ≤ c.pc ∧ c.pc ≤ 1984 → c.l "n" ≤ 128) ∧
  (1982 ≤ c.pc ∧ c.pc ≤ 1984 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSnameOut → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSnameLenOut → c.l "q" + 4 ≤ T) ∧
  (2007 ≤ c.pc ∧ c.pc ≤ 2025 → c.l "q" + 4 ≤ T) ∧
  (c.pc = sitePnameLenIn → c.l "p" + 4 ≤ T) ∧
  (2015 ≤ c.pc ∧ c.pc ≤ 2019 → c.l "n" ≤ 128) ∧
  (2017 ≤ c.pc ∧ c.pc ≤ 2019 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePnameOut → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePnameLenOut → c.l "q" + 4 ≤ T) ∧
  (2042 ≤ c.pc ∧ c.pc ≤ 2047 → c.l "n" ≤ 128) ∧
  (c.pc = siteSendtoName → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSendtoNBuf → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteRecvfromNBuf → c.l "p" + c.l "n" ≤ T) ∧
  (2080 ≤ c.pc ∧ c.pc ≤ 2098 → c.l "q" + 4 ≤ T) ∧
  (c.pc = siteRfromLenIn → c.l "p" + 4 ≤ T) ∧
  (2088 ≤ c.pc ∧ c.pc ≤ 2092 → c.l "n" ≤ 128) ∧
  (2090 ≤ c.pc ∧ c.pc ≤ 2092 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteRfromName → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteRfromLenOut → c.l "q" + 4 ≤ T) ∧
  (2116 ≤ c.pc ∧ c.pc ≤ 2121 → c.l "n" ≤ 16) ∧
  (c.pc = siteDevnameIn → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (2140 ≤ c.pc ∧ c.pc ≤ 2158 → c.l "q" + 4 ≤ T) ∧
  (c.pc = siteAcceptLenIn → c.l "p" + 4 ≤ T) ∧
  (2148 ≤ c.pc ∧ c.pc ≤ 2152 → c.l "n" ≤ 128) ∧
  (2150 ≤ c.pc ∧ c.pc ≤ 2152 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteAcceptOut → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteAcceptLenOut → c.l "q" + 4 ≤ T) ∧
  (2181 ≤ c.pc ∧ c.pc ≤ 2199 → c.l "q" + 4 ≤ T) ∧
  (c.pc = siteAccept4LenIn → c.l "p" + 4 ≤ T) ∧
  (2189 ≤ c.pc ∧ c.pc ≤ 2193 → c.l "n" ≤ 128) ∧
  (2191 ≤ c.pc ∧ c.pc ≤ 2193 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteAccept4Out → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteAccept4LenOut → c.l "q" + 4 ≤ T) ∧
  (2221 ≤ c.pc ∧ c.pc ≤ 2226 → c.l "n" ≤ 128) ∧
  (c.pc = siteConnNameIn → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = sitePath2Rename → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathRename → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePath2Renameat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathRenameat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePath2Renameat2 → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathRenameat2 → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathChroot → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePath2Pivot → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathPivot → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathMknod → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathMknodat → c.l "p" + 256 ≤ T) ∧
  (c.pc = sitePathCreat → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteLockIn → c.l "p" + 32 ≤ T) ∧
  (c.pc = siteTime → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteTimeval → c.l "q" + 16 ≤ T) ∧
  (c.pc = siteTimezone → c.l "q" + 8 ≤ T) ∧
  (c.pc = sitePathStatx → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteStatxOut → c.l "q" + 256 ≤ T) ∧
  (c.pc = siteRangeSrcIn → c.l "p" + 8 ≤ T) ∧
  (c.pc = siteRangeDstIn → c.l "p" + 8 ≤ T) ∧
  (c.pc = siteRangeSrcOut → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteRangeDstOut → c.l "q" + 8 ≤ T) ∧
  (c.pc = siteCloneArgs → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (2623 ≤ c.pc ∧ c.pc ≤ 2626 → c.l "p" = 0 ∨ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteClone3Ctid → c.l "q" = 0 ∨ c.l "q" + 4 ≤ T) ∧
  (c.pc = siteNameIn → c.l "p" + 15 ≤ T) ∧
  (2653 ≤ c.pc ∧ c.pc ≤ 2660 → c.l "q" + 16 ≤ T) ∧
  (c.pc = 2708 → c.l "p" + 4 ≤ T) ∧
  (c.pc = 2709 → c.l "p" + 4 ≤ T) ∧
  (c.pc = 2718 → c.l "p" + 4 ≤ T) ∧
  (c.pc = 2719 → c.l "p" + 4 ≤ T) ∧
  (c.pc = 2728 → c.l "p" + 4 ≤ T) ∧
  (c.pc = 2729 → c.l "p" + 4 ≤ T) ∧
  (c.pc = 2747 → c.l "n" ≤ 256 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = 2765 → c.l "n" ≤ 256 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteNameOut → c.l "q" + 16 ≤ T) ∧
  (c.pc = siteClone3Tid → c.l "p" ≠ 0 ∧ c.l "p" + 4 ≤ T) ∧
  (c.pc = siteLockOut → c.l "q" + 32 ≤ T)

variable {n : Nat}

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

set_option maxRecDepth 100000 in
theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteSysinfo, siteTimerIn, siteTimerOld, siteTimerGet, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteSendmsgName, siteRecvmsgName, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteLockOut, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteStatxOut]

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

set_option maxRecDepth 100000 in
def quiet (p : Nat) : Bool :=
  !decide (p = siteWrite) && (
  !decide (20 ≤ p ∧ p ≤ 111) && (
  !decide (27 ≤ p ∧ p ≤ 48) && (
  !decide (70 ≤ p ∧ p ≤ 101) && (
  !decide (p = siteGIovBase) && (
  !decide (p = siteGIovLen) && (
  !decide (85 ≤ p ∧ p ≤ 98) && (
  !decide (62 ≤ p ∧ p ≤ 115) && (
  !decide (65 ≤ p ∧ p ≤ 115) && (
  !decide (86 ≤ p ∧ p ≤ 100) && (
  !decide (67 ≤ p ∧ p ≤ 113) && (
  !decide (p = 113) && (
  !decide (87 ≤ p ∧ p ≤ 98) && (
  !decide (p = 89) && (
  !decide (p = 90) && (
  !decide (p = 91) && (
  !decide (92 ≤ p ∧ p ≤ 96) && (
  !decide (p = siteGatherIn) && (
  !decide (p = 95) && (
  !decide (p = siteIovBase) && (
  !decide (p = siteIovLen) && (
  !decide (p = siteWritevBuf) && (
  !decide (p = siteRead) && (
  !decide (534 ≤ p ∧ p ≤ 566) && (
  !decide (539 ≤ p ∧ p ≤ 560) && (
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
  !decide (p = sitePathFaccessat2) && (
  !decide (p = sitePathChdir) && (
  !decide (p = sitePathReadlinkat) && (
  !decide (p = sitePathReadlink) && (
  !decide (761 ≤ p ∧ p ≤ 774) && (
  !decide (772 ≤ p ∧ p ≤ 774) && (
  !decide (p = siteReadlinkatOut) && (
  !decide (794 ≤ p ∧ p ≤ 807) && (
  !decide (805 ≤ p ∧ p ≤ 807) && (
  !decide (p = siteReadlinkOut) && (
  !decide (822 ≤ p ∧ p ≤ 828) && (
  !decide (p = sitePipe2Out) && (
  !decide (835 ≤ p ∧ p ≤ 841) && (
  !decide (p = sitePipeOut) && (
  !decide (405 ≤ p ∧ p ≤ 420) && (
  !decide (410 ≤ p ∧ p ≤ 420) && (
  !decide (p = siteIoctlIn) && (
  !decide (p = siteIoctlOut) && (
  !decide (p = 848) && (
  !decide (p = sitePoll) && (
  !decide (607 ≤ p ∧ p ≤ 613) && (
  !decide (p = siteFstatOut) && (
  !decide (626 ≤ p ∧ p ≤ 632) && (
  !decide (p = siteStatOut) && (
  !decide (647 ≤ p ∧ p ≤ 653) && (
  !decide (p = siteLstatOut) && (
  !decide (668 ≤ p ∧ p ≤ 674) && (
  !decide (p = siteFstatatOut) && (
  !decide (729 ≤ p ∧ p ≤ 734) && (
  !decide (731 ≤ p ∧ p ≤ 734) && (
  !decide (p = siteGetcwdOut) && (
  !decide (343 ≤ p ∧ p ≤ 354) && (
  !decide (344 ≤ p ∧ p ≤ 354) && (
  !decide (p = 346) && (
  !decide (p = 347) && (
  !decide (p = 348) && (
  !decide (349 ≤ p ∧ p ≤ 352) && (
  !decide (p = siteRandom) && (
  !decide (124 ≤ p ∧ p ≤ 183) && (
  !decide (p = sitePath) && (
  !decide (p = siteArgWord) && (
  !decide (p = siteArg) && (
  !decide (p = siteEnvWord) && (
  !decide (p = siteEnv) && (
  !decide (189 ≤ p ∧ p ≤ 190) && (
  !decide (p = siteWaitStatus) && (
  !decide (243 ≤ p ∧ p ≤ 257) && (
  !decide (p = siteSigactionIn) && (
  !decide (p = siteSigactionOut) && (
  !decide (264 ≤ p ∧ p ≤ 278) && (
  !decide (p = siteSigmaskIn) && (
  !decide (p = siteSigmaskOut) && (
  !decide (285 ≤ p ∧ p ≤ 299) && (
  !decide (p = siteRlimitIn) && (
  !decide (p = siteRlimitOut) && (
  !decide (305 ≤ p ∧ p ≤ 312) && (
  !decide (p = siteClock) && (
  !decide (2382 ≤ p ∧ p ≤ 2389) && (
  !decide (2412 ≤ p ∧ p ≤ 2413) && (
  !decide (p = siteTimerIn) && (
  !decide (p = siteTimerOld) && (
  !decide (p = siteTimerGet) && (
  !decide (p = siteSysinfo) && (
  !decide (329 ≤ p ∧ p ≤ 336) && (
  !decide (p = siteUname) && (
  !decide (369 ≤ p ∧ p ≤ 376) && (
  !decide (p = siteGetFs) && (
  !decide (p = siteSleep) && (
  !decide (p = siteClockSleep) && (
  !decide (p = siteSigsuspendIn) && (
  !decide (p = 384) && (
  !decide (p = siteTidAddress) && (
  !decide (443 ≤ p ∧ p ≤ 457) && (
  !decide (p = siteAltstackIn) && (
  !decide (p = siteAltstackOut) && (
  !decide (p = siteSigreturnUc) && (
  !decide (p = siteSigreturnFp) && (
  !decide (p = 486) && (
  !decide (p = 487) && (
  !decide (489 ≤ p ∧ p ≤ 501) && (
  !decide (494 ≤ p ∧ p ≤ 498) && (
  !decide (p = siteFutexIn) && (
  !decide (220 ≤ p ∧ p ≤ 223) && (
  !decide (p = siteCloneCtid) && (
  !decide (p = siteCloneTid) && (
  !decide (p = siteFutex) && (
  !decide (893 ≤ p ∧ p ≤ 902) && (
  !decide (p = siteSelPairA) && (
  !decide (p = siteSelPairB) && (
  !decide (918 ≤ p ∧ p ≤ 927) && (
  !decide (p = siteSelTimeA) && (
  !decide (p = siteSelTimeB) && (
  !decide (p = 947) && (
  !decide (p = siteSelMask) && (
  !decide (962 ≤ p ∧ p ≤ 1034) && (
  !decide (p = siteSelIn0) && (
  !decide (p = siteSelIn1) && (
  !decide (p = siteSelIn2) && (
  !decide (p = siteSelOut0) && (
  !decide (p = siteSelOut1) && (
  !decide (p = siteSelOut2) && (
  !decide (p = siteSelTimeOut) && (
  !decide (1046 ≤ p ∧ p ≤ 1055) && (
  !decide (p = sitePpTimeA) && (
  !decide (p = sitePpTimeB) && (
  !decide (p = 1075) && (
  !decide (p = sitePpMask) && (
  !decide (p = 1091) && (
  !decide (p = sitePpoll) && (
  !decide (p = sitePpTimeOut) && (
  !decide (1108 ≤ p ∧ p ≤ 1109) && (
  !decide (p = siteAffinity) && (
  !decide (1130 ≤ p ∧ p ≤ 1134) && (
  !decide (p = siteEpCtlIn) && (
  !decide (p = 1157) && (
  !decide (p = siteEpMask) && (
  !decide (1175 ≤ p ∧ p ≤ 1176) && (
  !decide (p = 1177) && (
  !decide (p = 1178) && (
  !decide (1187 ≤ p ∧ p ≤ 1188) && (
  !decide (p = siteWaitRuStatus) && (
  !decide (p = siteWaitRu) && (
  !decide (p = siteGetrusage) && (
  !decide (p = siteMountType) && (
  !decide (p = siteMountSrc) && (
  !decide (p = siteMountData) && (
  !decide (p = sitePathMount) && (
  !decide (p = sitePathUmount) && (
  !decide (1289 ≤ p ∧ p ≤ 1293) && (
  !decide (p = siteConnectIn) && (
  !decide (p = sitePathUnlink) && (
  !decide (p = sitePathUnlinkat) && (
  !decide (1325 ≤ p ∧ p ≤ 1327) && (
  !decide (p = siteSockpairOut) && (
  !decide (p = siteSendtoBuf) && (
  !decide (p = siteRecvfromBuf) && (
  !decide (p = siteSendmsgIn) && (
  !decide (1388 ≤ p ∧ p ≤ 1399) && (
  !decide (1389 ≤ p ∧ p ≤ 1399) && (
  !decide (p = 1391) && (
  !decide (p = 1392) && (
  !decide (p = 1393) && (
  !decide (1394 ≤ p ∧ p ≤ 1397) && (
  !decide (p = siteSendmsgCtl) && (
  !decide (1419 ≤ p ∧ p ≤ 1510) && (
  !decide (1426 ≤ p ∧ p ≤ 1447) && (
  !decide (1469 ≤ p ∧ p ≤ 1500) && (
  !decide (p = siteSGIovBase) && (
  !decide (p = siteSGIovLen) && (
  !decide (1484 ≤ p ∧ p ≤ 1497) && (
  !decide (1461 ≤ p ∧ p ≤ 1514) && (
  !decide (1464 ≤ p ∧ p ≤ 1514) && (
  !decide (1485 ≤ p ∧ p ≤ 1499) && (
  !decide (1466 ≤ p ∧ p ≤ 1512) && (
  !decide (p = 1512) && (
  !decide (1486 ≤ p ∧ p ≤ 1497) && (
  !decide (p = 1488) && (
  !decide (p = 1489) && (
  !decide (p = 1490) && (
  !decide (1491 ≤ p ∧ p ≤ 1495) && (
  !decide (p = siteSGatherIn) && (
  !decide (p = 1494) && (
  !decide (p = siteSIovBase) && (
  !decide (p = siteSIovLen) && (
  !decide (p = siteSendmsgBuf) && (
  !decide (p = siteRecvmsgIn) && (
  !decide (1535 ≤ p ∧ p ≤ 1567) && (
  !decide (1540 ≤ p ∧ p ≤ 1561) && (
  !decide (p = siteMIovBase) && (
  !decide (p = siteMIovLen) && (
  !decide (p = siteRecvmsgBuf) && (
  !decide (1593 ≤ p ∧ p ≤ 1604) && (
  !decide (1594 ≤ p ∧ p ≤ 1604) && (
  !decide (p = 1596) && (
  !decide (p = 1597) && (
  !decide (p = 1598) && (
  !decide (1599 ≤ p ∧ p ≤ 1602) && (
  !decide (p = siteRecvmsgCtl) && (
  !decide (p = siteRecvmsgOut) && (
  !decide (1636 ≤ p ∧ p ≤ 1654) && (
  !decide (p = siteSockoptLenIn) && (
  !decide (1644 ≤ p ∧ p ≤ 1648) && (
  !decide (1646 ≤ p ∧ p ≤ 1648) && (
  !decide (p = siteSockoptOut) && (
  !decide (p = siteSockoptLenOut) && (
  !decide (p = siteSetsockoptIn) && (
  !decide (p = sitePathStatfs) && (
  !decide (1687 ≤ p ∧ p ≤ 1693) && (
  !decide (p = siteStatfsOut) && (
  !decide (1702 ≤ p ∧ p ≤ 1708) && (
  !decide (p = siteFstatfsOut) && (
  !decide (p = sitePathChmod) && (
  !decide (p = sitePathFchmodat) && (
  !decide (p = sitePathChown) && (
  !decide (p = sitePathLchown) && (
  !decide (p = sitePathFchownat) && (
  !decide (1776 ≤ p ∧ p ≤ 1780) && (
  !decide (p = siteUtimensIn) && (
  !decide (p = sitePathUtimensat) && (
  !decide (p = sitePathTruncate) && (
  !decide (p = sitePread) && (
  !decide (p = sitePwrite) && (
  !decide (p = sitePathMkdir) && (
  !decide (p = sitePathRmdir) && (
  !decide (p = sitePathMkdirat) && (
  !decide (p = sitePath2Link) && (
  !decide (p = sitePathLink) && (
  !decide (p = sitePath2Symlink) && (
  !decide (p = sitePathSymlink) && (
  !decide (p = sitePath2Linkat) && (
  !decide (p = sitePathLinkat) && (
  !decide (p = sitePath2Symlinkat) && (
  !decide (p = sitePathSymlinkat) && (
  !decide (1372 ≤ p ∧ p ≤ 1375) && (
  !decide (p = siteSendmsgName) && (
  !decide (1579 ≤ p ∧ p ≤ 1582) && (
  !decide (p = siteRecvmsgName) && (
  !decide (1951 ≤ p ∧ p ≤ 1956) && (
  !decide (p = siteBindIn) && (
  !decide (1972 ≤ p ∧ p ≤ 1990) && (
  !decide (p = siteSnameLenIn) && (
  !decide (1980 ≤ p ∧ p ≤ 1984) && (
  !decide (1982 ≤ p ∧ p ≤ 1984) && (
  !decide (p = siteSnameOut) && (
  !decide (p = siteSnameLenOut) && (
  !decide (2007 ≤ p ∧ p ≤ 2025) && (
  !decide (p = sitePnameLenIn) && (
  !decide (2015 ≤ p ∧ p ≤ 2019) && (
  !decide (2017 ≤ p ∧ p ≤ 2019) && (
  !decide (p = sitePnameOut) && (
  !decide (p = sitePnameLenOut) && (
  !decide (2042 ≤ p ∧ p ≤ 2047) && (
  !decide (p = siteSendtoName) && (
  !decide (p = siteSendtoNBuf) && (
  !decide (p = siteRecvfromNBuf) && (
  !decide (2080 ≤ p ∧ p ≤ 2098) && (
  !decide (p = siteRfromLenIn) && (
  !decide (2088 ≤ p ∧ p ≤ 2092) && (
  !decide (2090 ≤ p ∧ p ≤ 2092) && (
  !decide (p = siteRfromName) && (
  !decide (p = siteRfromLenOut) && (
  !decide (2116 ≤ p ∧ p ≤ 2121) && (
  !decide (p = siteDevnameIn) && (
  !decide (2140 ≤ p ∧ p ≤ 2158) && (
  !decide (p = siteAcceptLenIn) && (
  !decide (2148 ≤ p ∧ p ≤ 2152) && (
  !decide (2150 ≤ p ∧ p ≤ 2152) && (
  !decide (p = siteAcceptOut) && (
  !decide (p = siteAcceptLenOut) && (
  !decide (2181 ≤ p ∧ p ≤ 2199) && (
  !decide (p = siteAccept4LenIn) && (
  !decide (2189 ≤ p ∧ p ≤ 2193) && (
  !decide (2191 ≤ p ∧ p ≤ 2193) && (
  !decide (p = siteAccept4Out) && (
  !decide (p = siteAccept4LenOut) && (
  !decide (2221 ≤ p ∧ p ≤ 2226) && (
  !decide (p = siteConnNameIn) && (
  !decide (p = sitePath2Rename) && (
  !decide (p = sitePathRename) && (
  !decide (p = sitePath2Renameat) && (
  !decide (p = sitePathRenameat) && (
  !decide (p = sitePath2Renameat2) && (
  !decide (p = sitePathRenameat2) && (
  !decide (p = sitePathChroot) && (
  !decide (p = sitePath2Pivot) && (
  !decide (p = sitePathPivot) && (
  !decide (p = sitePathMknod) && (
  !decide (p = sitePathMknodat) && (
  !decide (p = sitePathCreat) && (
  !decide (p = siteLockIn) && (
  !decide (p = siteTime) && (
  !decide (p = siteTimeval) && (
  !decide (p = siteTimezone) && (
  !decide (p = sitePathStatx) && (
  !decide (p = siteStatxOut) && (
  !decide (p = siteRangeSrcIn) && (
  !decide (p = siteRangeDstIn) && (
  !decide (p = siteRangeSrcOut) && (
  !decide (p = siteRangeDstOut) && (
  !decide (p = siteCloneArgs) && (
  !decide (2623 ≤ p ∧ p ≤ 2626) && (
  !decide (p = siteClone3Ctid) && (
  !decide (p = siteNameIn) && (
  !decide (2653 ≤ p ∧ p ≤ 2660) && (
  !decide (p = 2708) && (
  !decide (p = 2709) && (
  !decide (p = 2718) && (
  !decide (p = 2719) && (
  !decide (p = 2728) && (
  !decide (p = 2729) && (
  !decide (p = 2747) && (
  !decide (p = 2765) && (
  !decide (p = siteNameOut) && (
  !decide (p = siteClone3Tid) && (
  !decide (p = siteLockOut)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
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
        <;> (try simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteSysinfo, siteTimerIn, siteTimerOld, siteTimerGet, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteSendmsgName, siteRecvmsgName, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteLockOut, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteStatxOut,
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text37)

set_option maxRecDepth 100000 in
def text38 : { C : List Instr // (prog.drop 1216).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w38 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1216 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1248) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1216 .. 1248 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text38.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text38)

set_option maxRecDepth 100000 in
def text39 : { C : List Instr // (prog.drop 1248).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w39 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1248 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1280) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1248 .. 1280 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text39.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text39)

set_option maxRecDepth 100000 in
def text40 : { C : List Instr // (prog.drop 1280).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w40 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1280 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1312) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1280 .. 1312 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text40.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text40)

set_option maxRecDepth 100000 in
def text41 : { C : List Instr // (prog.drop 1312).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w41 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1312 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1344) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1312 .. 1344 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text41.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text41)

set_option maxRecDepth 100000 in
def text42 : { C : List Instr // (prog.drop 1344).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w42 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1344 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1376) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1344 .. 1376 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text42.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text42)

/-! The windows from here on, `inv_step` and the theorems are
syscall/dispatch_step.lean's: one module of all of them passed lean's
memory cap (HACKING.md, "Memory"). -/

end Syscall.Dispatch
