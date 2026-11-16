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
with a rusage (a case of its own, at the end) and getrusage; mount
and umount2 (files/mountcall.c); socket and connect
(files/sock_glue.c); unlink and unlinkat (files/calls.c); statfs
and fstatfs (u1e2). Any other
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
so the most a gathered writev carries: FUSE_REPLY_MAX, a reply's
16-byte header and FUSE_IO_MAX (4096) bytes of a READ's or a
READDIR's payload (files/fuse.h). /dev/net0's is NET_FRAME_MAX. -/
def recordMsgMax : Expr := .sym "RECORD_MSG_MAX" 4112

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
def unlinkat : Stmt := withPath (.var "a1") (plain "ret = sys_unlinkat(a0, a2)")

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

/-- `sendto(fd, buf, n, flags, addr, alen)`: the call's flags kept
(`sys_send_begin`, which may refuse), then write's statement on the
same three arguments, then the call's end, which sends the empty
message a send of no bytes is. -/
def sendto : Stmt :=
  .seq (.call "ret = sys_send_begin(a0, a3, a4, a5)" (result "ret"))
  (.ite (.eq (.var "ret") (.lit 0))
     (.seq write (.call "ret = sys_send_end(a0, a2, ret)" (result "ret")))
     .skip)

/-- `recvfrom(fd, buf, n, flags, addr, alen)`: as sendto, around
read's statement. The address is not written. -/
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
           (.seq (.call "n = sock_ctl_len()" (result "n"))
           (.seq (.ite (.ne (.var "n") (.lit 0))
                    (.seq (.call "p = sock_ctl_ptr()" (result "p"))
                    (.ite (inUser "p" "n")
                       (.seq (chunkLoop "left = sock_ctl_in(p + i, k)")
                          (.ite (.eq (.var "ret") (.var "n"))
                             (.call "ret = sys_sendmsg_ctl(a0)" (result "ret"))
                             (.assign "ret" efault)))
                       (.assign "ret" efault)))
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
                          (.assign "ret" (.var "sv")))))))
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

/-- `statfs(path, buf)` and `fstatfs(fd, buf)`: the struct statfs out
of the scratch area, as stat's and fstat's struct stat (u1e2). -/
def statfs : Stmt :=
  withPath (.var "a0") (outOnly (.var "a1") statfsLen "STATFS_LEN" "ret = sys_statfs(AT_FDCWD)")
def fstatfs : Stmt := outOnly (.var "a1") statfsLen "STATFS_LEN" "ret = sys_fstatfs(a0)"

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
   (on sysGetrusage, getrusage),
   (on sysMount, mount),
   (on sysUmount2, umount2),
   (on sysSocket, plain "ret = sys_socket(a0, a1, a2)"),
   (on sysConnect, connect),
   (on sysUnlink, unlink),
   (on sysUnlinkat, unlinkat),
   (on sysSocketpair, socketpair),
   (on sysShutdown, shutdown),
   (on sysSendto, sendto),
   (on sysRecvfrom, recvfrom),
   (on sysSendmsg, sendmsg),
   (on sysRecvmsg, recvmsg),
   (on sysGetsockopt, getsockopt),
   (on sysSetsockopt, setsockopt),
   (on sysStatfs, statfs),
   (on sysFstatfs, fstatfs)]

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
      .br .tt 1690,   -- 0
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
      .jmp 1689,   -- 15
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
      .br (.lt (.sym "RECORD_MSG_MAX" 4112) (.var "rec")) 65,   -- 62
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
      .jmp 1689,   -- 118
      .br (.eq (.var "nr") (.sym "SYS_execve" 59)) 186,   -- 119
      .assign "p" (.var "a0"),   -- 120
      .assign "v" (.var "a1"),   -- 121
      .assign "e" (.var "a2"),   -- 122
      .br (.and (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) (.and (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))) (.lt (.var "e") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_ARGV_BYTES" 256)) (.lit 1))))) 184,   -- 123
      .prim "exec_begin",   -- 124
      .choose "left" (.lit 2),   -- 125
      .br (.ne (.var "left") (.lit 0)) 129,   -- 126
      .assign "ret" (.var "left"),   -- 127
      .jmp 183,   -- 128
      .assign "ret" (.lit 0),   -- 129
      .assign "i" (.lit 0),   -- 130
      .assign "argc" (.sym "EXEC_ARGV_MAX" 32),   -- 131
      .br (.and (.lt (.var "i") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 151,   -- 132
      .choose "left" (.lit 2),   -- 133
      .choose "w" (.lit 18446744073709551616),   -- 134
      .br (.ne (.var "left") (.lit 0)) 138,   -- 135
      .assign "ret" (.var "left"),   -- 136
      .jmp 150,   -- 137
      .br (.eq (.var "w") (.lit 0)) 142,   -- 138
      .assign "argc" (.var "i"),   -- 139
      .assign "i" (.sym "EXEC_ARGV_MAX" 32),   -- 140
      .jmp 150,   -- 141
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 149,   -- 142
      .choose "left" (.lit 2),   -- 143
      .br (.ne (.var "left") (.lit 0)) 147,   -- 144
      .assign "ret" (.var "left"),   -- 145
      .jmp 147,   -- 146
      .assign "i" (.add (.var "i") (.lit 1)),   -- 147
      .jmp 150,   -- 148
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 149
      .jmp 132,   -- 150
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "argc") (.sym "EXEC_ARGV_MAX" 32))) 154,   -- 151
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 152
      .jmp 154,   -- 153
      .br (.eq (.var "ret") (.lit 0)) 180,   -- 154
      .assign "j" (.lit 0),   -- 155
      .assign "envc" (.sym "EXEC_ARGV_MAX" 32),   -- 156
      .br (.and (.lt (.var "j") (.sym "EXEC_ARGV_MAX" 32)) (.eq (.var "ret") (.lit 0))) 176,   -- 157
      .choose "left" (.lit 2),   -- 158
      .choose "w" (.lit 18446744073709551616),   -- 159
      .br (.ne (.var "left") (.lit 0)) 163,   -- 160
      .assign "ret" (.var "left"),   -- 161
      .jmp 175,   -- 162
      .br (.eq (.var "w") (.lit 0)) 167,   -- 163
      .assign "envc" (.var "j"),   -- 164
      .assign "j" (.sym "EXEC_ARGV_MAX" 32),   -- 165
      .jmp 175,   -- 166
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 174,   -- 167
      .choose "left" (.lit 2),   -- 168
      .br (.ne (.var "left") (.lit 0)) 172,   -- 169
      .assign "ret" (.var "left"),   -- 170
      .jmp 172,   -- 171
      .assign "j" (.add (.var "j") (.lit 1)),   -- 172
      .jmp 175,   -- 173
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 174
      .jmp 157,   -- 175
      .br (.and (.eq (.var "ret") (.lit 0)) (.eq (.var "envc") (.sym "EXEC_ARGV_MAX" 32))) 179,   -- 176
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 177
      .jmp 179,   -- 178
      .jmp 180,   -- 179
      .br (.eq (.var "ret") (.lit 0)) 183,   -- 180
      .choose "ret" (.lit 18446744073709551616),   -- 181
      .jmp 183,   -- 182
      .jmp 185,   -- 183
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 184
      .jmp 1689,   -- 185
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
      .jmp 1689,   -- 198
      .br (.eq (.var "nr") (.sym "SYS_exit" 60)) 203,   -- 199
      .prim "sys_exit",   -- 200
      .assign "ret" (.lit 0),   -- 201
      .jmp 1689,   -- 202
      .br (.eq (.var "nr") (.sym "SYS_exit_group" 231)) 207,   -- 203
      .prim "sys_exit_group",   -- 204
      .assign "ret" (.lit 0),   -- 205
      .jmp 1689,   -- 206
      .br (.eq (.var "nr") (.sym "SYS_getpid" 39)) 210,   -- 207
      .choose "ret" (.lit 18446744073709551616),   -- 208
      .jmp 1689,   -- 209
      .br (.eq (.var "nr") (.sym "SYS_gettid" 186)) 213,   -- 210
      .choose "ret" (.lit 18446744073709551616),   -- 211
      .jmp 1689,   -- 212
      .br (.eq (.var "nr") (.sym "SYS_getppid" 110)) 216,   -- 213
      .choose "ret" (.lit 18446744073709551616),   -- 214
      .jmp 1689,   -- 215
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
      .jmp 1689,   -- 229
      .br (.eq (.var "nr") (.sym "SYS_fork" 57)) 233,   -- 230
      .choose "ret" (.lit 18446744073709551616),   -- 231
      .jmp 1689,   -- 232
      .br (.eq (.var "nr") (.sym "SYS_vfork" 58)) 236,   -- 233
      .choose "ret" (.lit 18446744073709551616),   -- 234
      .jmp 1689,   -- 235
      .br (.eq (.var "nr") (.sym "SYS_kill" 62)) 239,   -- 236
      .choose "ret" (.lit 18446744073709551616),   -- 237
      .jmp 1689,   -- 238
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
      .jmp 1689,   -- 259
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
      .jmp 1689,   -- 280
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
      .jmp 1689,   -- 301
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
      .jmp 1689,   -- 314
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
      .jmp 1689,   -- 325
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
      .jmp 1689,   -- 338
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
      .jmp 1689,   -- 364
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
      .jmp 1689,   -- 380
      .br (.eq (.var "nr") (.sym "SYS_set_tid_address" 218)) 388,   -- 381
      .assign "p" (.var "a0"),   -- 382
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1)))) 385,   -- 383
      .jmp 386,   -- 384
      .assign "p" (.lit 0),   -- 385
      .choose "ret" (.lit 18446744073709551616),   -- 386
      .jmp 1689,   -- 387
      .br (.eq (.var "nr") (.sym "SYS_set_robust_list" 273)) 391,   -- 388
      .choose "ret" (.lit 18446744073709551616),   -- 389
      .jmp 1689,   -- 390
      .br (.eq (.var "nr") (.sym "SYS_brk" 12)) 394,   -- 391
      .choose "ret" (.lit 18446744073709551616),   -- 392
      .jmp 1689,   -- 393
      .br (.eq (.var "nr") (.sym "SYS_mmap" 9)) 397,   -- 394
      .choose "ret" (.lit 18446744073709551616),   -- 395
      .jmp 1689,   -- 396
      .br (.eq (.var "nr") (.sym "SYS_munmap" 11)) 400,   -- 397
      .choose "ret" (.lit 18446744073709551616),   -- 398
      .jmp 1689,   -- 399
      .br (.eq (.var "nr") (.sym "SYS_madvise" 28)) 403,   -- 400
      .choose "ret" (.lit 18446744073709551616),   -- 401
      .jmp 1689,   -- 402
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
      .jmp 1689,   -- 423
      .br (.eq (.var "nr") (.sym "SYS_sched_yield" 24)) 427,   -- 424
      .choose "ret" (.lit 18446744073709551616),   -- 425
      .jmp 1689,   -- 426
      .br (.eq (.var "nr") (.sym "SYS_getuid" 102)) 430,   -- 427
      .choose "ret" (.lit 18446744073709551616),   -- 428
      .jmp 1689,   -- 429
      .br (.eq (.var "nr") (.sym "SYS_geteuid" 107)) 433,   -- 430
      .choose "ret" (.lit 18446744073709551616),   -- 431
      .jmp 1689,   -- 432
      .br (.eq (.var "nr") (.sym "SYS_getgid" 104)) 436,   -- 433
      .choose "ret" (.lit 18446744073709551616),   -- 434
      .jmp 1689,   -- 435
      .br (.eq (.var "nr") (.sym "SYS_getegid" 108)) 439,   -- 436
      .choose "ret" (.lit 18446744073709551616),   -- 437
      .jmp 1689,   -- 438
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
      .jmp 1689,   -- 459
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
      .jmp 1689,   -- 480
      .br (.eq (.var "nr") (.sym "SYS_mprotect" 10)) 484,   -- 481
      .choose "ret" (.lit 18446744073709551616),   -- 482
      .jmp 1689,   -- 483
      .br (.eq (.var "nr") (.sym "SYS_futex" 202)) 505,   -- 484
      .assign "w" (.var "a0"),   -- 485
      .br (.lt (.var "w") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 503,   -- 486
      .br (.or (.eq (.var "a1") (.sym "FUTEX_WAIT" 0)) (.eq (.var "a1") (.sym "(FUTEX_WAIT | FUTEX_PRIVATE_FLAG)" 128))) 501,   -- 487
      .assign "p" (.var "a3"),   -- 488
      .br (.or (.eq (.var "p") (.lit 0)) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "TIMESPEC_LEN" 16)) (.lit 1)))) 499,   -- 489
      .assign "left" (.lit 0),   -- 490
      .br (.ne (.var "p") (.lit 0)) 494,   -- 491
      .choose "left" (.lit 2),   -- 492
      .jmp 494,   -- 493
      .br (.ne (.var "left") (.lit 0)) 497,   -- 494
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 495
      .jmp 498,   -- 496
      .choose "ret" (.lit 18446744073709551616),   -- 497
      .jmp 500,   -- 498
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 499
      .jmp 502,   -- 500
      .choose "ret" (.lit 18446744073709551616),   -- 501
      .jmp 504,   -- 502
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 503
      .jmp 1689,   -- 504
      .br (.eq (.var "nr") (.sym "SYS_tkill" 200)) 508,   -- 505
      .choose "ret" (.lit 18446744073709551616),   -- 506
      .jmp 1689,   -- 507
      .br (.eq (.var "nr") (.sym "SYS_tgkill" 234)) 511,   -- 508
      .choose "ret" (.lit 18446744073709551616),   -- 509
      .jmp 1689,   -- 510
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
      .jmp 1689,   -- 521
      .br (.eq (.var "nr") (.sym "SYS_read" 0)) 530,   -- 522
      .assign "p" (.var "a1"),   -- 523
      .assign "n" (.var "a2"),   -- 524
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 528,   -- 525
      .choose "ret" (.lit 18446744073709551616),   -- 526
      .jmp 529,   -- 527
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 528
      .jmp 1689,   -- 529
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
      .jmp 1689,   -- 575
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
      .jmp 1689,   -- 586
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
      .jmp 1689,   -- 597
      .br (.eq (.var "nr") (.sym "SYS_close" 3)) 601,   -- 598
      .choose "ret" (.lit 18446744073709551616),   -- 599
      .jmp 1689,   -- 600
      .br (.eq (.var "nr") (.sym "SYS_lseek" 8)) 604,   -- 601
      .choose "ret" (.lit 18446744073709551616),   -- 602
      .jmp 1689,   -- 603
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
      .jmp 1689,   -- 616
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
      .jmp 1689,   -- 637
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
      .jmp 1689,   -- 658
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
      .jmp 1689,   -- 679
      .br (.eq (.var "nr") (.sym "SYS_getdents64" 217)) 688,   -- 680
      .assign "p" (.var "a1"),   -- 681
      .assign "n" (.var "a2"),   -- 682
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 686,   -- 683
      .choose "ret" (.lit 18446744073709551616),   -- 684
      .jmp 687,   -- 685
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 686
      .jmp 1689,   -- 687
      .br (.eq (.var "nr") (.sym "SYS_dup" 32)) 691,   -- 688
      .choose "ret" (.lit 18446744073709551616),   -- 689
      .jmp 1689,   -- 690
      .br (.eq (.var "nr") (.sym "SYS_dup2" 33)) 694,   -- 691
      .choose "ret" (.lit 18446744073709551616),   -- 692
      .jmp 1689,   -- 693
      .br (.eq (.var "nr") (.sym "SYS_dup3" 292)) 697,   -- 694
      .choose "ret" (.lit 18446744073709551616),   -- 695
      .jmp 1689,   -- 696
      .br (.eq (.var "nr") (.sym "SYS_fcntl" 72)) 700,   -- 697
      .choose "ret" (.lit 18446744073709551616),   -- 698
      .jmp 1689,   -- 699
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
      .jmp 1689,   -- 710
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
      .jmp 1689,   -- 721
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
      .jmp 1689,   -- 741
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
      .jmp 1689,   -- 752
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
      .jmp 1689,   -- 785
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
      .jmp 1689,   -- 818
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
      .jmp 1689,   -- 831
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
      .jmp 1689,   -- 844
      .br (.eq (.var "nr") (.sym "SYS_poll" 7)) 853,   -- 845
      .assign "p" (.var "a0"),   -- 846
      .assign "n" (.mul (.var "a1") (.lit 8)),   -- 847
      .br (.and (.lt (.var "a1") (.add (.sym "POLL_MAX_FDS" 1024) (.lit 1))) (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1))))) 851,   -- 848
      .choose "ret" (.lit 18446744073709551616),   -- 849
      .jmp 852,   -- 850
      .choose "ret" (.lit 18446744073709551616),   -- 851
      .jmp 1689,   -- 852
      .br (.eq (.var "nr") (.sym "SYS_setpgid" 109)) 856,   -- 853
      .choose "ret" (.lit 18446744073709551616),   -- 854
      .jmp 1689,   -- 855
      .br (.eq (.var "nr") (.sym "SYS_getpgid" 121)) 859,   -- 856
      .choose "ret" (.lit 18446744073709551616),   -- 857
      .jmp 1689,   -- 858
      .br (.eq (.var "nr") (.sym "SYS_getpgrp" 111)) 862,   -- 859
      .choose "ret" (.lit 18446744073709551616),   -- 860
      .jmp 1689,   -- 861
      .br (.eq (.var "nr") (.sym "SYS_setsid" 112)) 865,   -- 862
      .choose "ret" (.lit 18446744073709551616),   -- 863
      .jmp 1689,   -- 864
      .br (.eq (.var "nr") (.sym "SYS_getsid" 124)) 868,   -- 865
      .choose "ret" (.lit 18446744073709551616),   -- 866
      .jmp 1689,   -- 867
      .br (.eq (.var "nr") (.sym "SYS_pause" 34)) 871,   -- 868
      .choose "ret" (.lit 18446744073709551616),   -- 869
      .jmp 1689,   -- 870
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
      .jmp 1689,   -- 881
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
      .jmp 1689,   -- 1035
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
      .jmp 1689,   -- 1100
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
      .jmp 1689,   -- 1117
      .br (.eq (.var "nr") (.sym "SYS_getrandom" 318)) 1121,   -- 1118
      .assign "ret" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1119
      .jmp 1689,   -- 1120
      .br (.eq (.var "nr") (.sym "SYS_eventfd2" 290)) 1124,   -- 1121
      .choose "ret" (.lit 18446744073709551616),   -- 1122
      .jmp 1689,   -- 1123
      .br (.eq (.var "nr") (.sym "SYS_epoll_create1" 291)) 1127,   -- 1124
      .choose "ret" (.lit 18446744073709551616),   -- 1125
      .jmp 1689,   -- 1126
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
      .jmp 1689,   -- 1140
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
      .jmp 1689,   -- 1182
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
      .jmp 1689,   -- 1205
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
      .jmp 1689,   -- 1218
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
      .jmp 1689,   -- 1268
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
      .jmp 1689,   -- 1282
      .br (.eq (.var "nr") (.sym "SYS_socket" 41)) 1286,   -- 1283
      .choose "ret" (.lit 18446744073709551616),   -- 1284
      .jmp 1689,   -- 1285
      .br (.eq (.var "nr") (.sym "SYS_connect" 42)) 1300,   -- 1286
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
      .jmp 1689,   -- 1299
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
      .jmp 1689,   -- 1310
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
      .jmp 1689,   -- 1321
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
      .jmp 1689,   -- 1334
      .br (.eq (.var "nr") (.sym "SYS_shutdown" 48)) 1338,   -- 1335
      .choose "ret" (.lit 18446744073709551616),   -- 1336
      .jmp 1689,   -- 1337
      .br (.eq (.var "nr") (.sym "SYS_sendto" 44)) 1350,   -- 1338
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
      .jmp 1689,   -- 1349
      .br (.eq (.var "nr") (.sym "SYS_recvfrom" 45)) 1362,   -- 1350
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
      .jmp 1689,   -- 1361
      .br (.eq (.var "nr") (.sym "SYS_sendmsg" 46)) 1509,   -- 1362
      .assign "p" (.var "a1"),   -- 1363
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "MSGHDR_LEN" 56)) (.lit 1))) 1507,   -- 1364
      .choose "left" (.lit 2),   -- 1365
      .br (.ne (.var "left") (.lit 0)) 1369,   -- 1366
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1367
      .jmp 1506,   -- 1368
      .choose "ret" (.lit 18446744073709551616),   -- 1369
      .br (.eq (.var "ret") (.lit 0)) 1506,   -- 1370
      .choose "n" (.lit 18446744073709551616),   -- 1371
      .br (.ne (.var "n") (.lit 0)) 1401,   -- 1372
      .choose "p" (.lit 18446744073709551616),   -- 1373
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1399,   -- 1374
      .assign "i" (.lit 0),   -- 1375
      .assign "left" (.lit 0),   -- 1376
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 1387,   -- 1377
      .assign "k" (.sub (.var "n") (.var "i")),   -- 1378
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 1382,   -- 1379
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 1380
      .jmp 1382,   -- 1381
      .choose "left" (.lit 2),   -- 1382
      .br (.eq (.var "left") (.lit 0)) 1386,   -- 1383
      .assign "i" (.add (.var "i") (.var "k")),   -- 1384
      .jmp 1386,   -- 1385
      .jmp 1377,   -- 1386
      .br (.eq (.var "left") (.lit 0)) 1390,   -- 1387
      .assign "ret" (.var "n"),   -- 1388
      .jmp 1394,   -- 1389
      .br (.eq (.var "i") (.lit 0)) 1393,   -- 1390
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1391
      .jmp 1394,   -- 1392
      .assign "ret" (.var "i"),   -- 1393
      .br (.eq (.var "ret") (.var "n")) 1397,   -- 1394
      .choose "ret" (.lit 18446744073709551616),   -- 1395
      .jmp 1398,   -- 1396
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1397
      .jmp 1400,   -- 1398
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1399
      .jmp 1401,   -- 1400
      .br (.eq (.var "ret") (.lit 0)) 1504,   -- 1401
      .choose "v" (.lit 18446744073709551616),   -- 1402
      .choose "c" (.lit 18446744073709551616),   -- 1403
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 1502,   -- 1404
      .choose "rec" (.lit 18446744073709551616),   -- 1405
      .br (.eq (.var "rec") (.lit 0)) 1447,   -- 1406
      .assign "j" (.lit 0),   -- 1407
      .assign "tot" (.lit 0),   -- 1408
      .assign "ok" (.lit 1),   -- 1409
      .assign "ret" (.lit 0),   -- 1410
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 1440,   -- 1411
      .choose "left" (.lit 2),   -- 1412
      .choose "w" (.lit 18446744073709551616),   -- 1413
      .br (.ne (.var "left") (.lit 0)) 1418,   -- 1414
      .assign "ok" (.lit 0),   -- 1415
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1416
      .jmp 1439,   -- 1417
      .assign "p" (.var "w"),   -- 1418
      .choose "left" (.lit 2),   -- 1419
      .choose "w" (.lit 18446744073709551616),   -- 1420
      .br (.ne (.var "left") (.lit 0)) 1425,   -- 1421
      .assign "ok" (.lit 0),   -- 1422
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1423
      .jmp 1439,   -- 1424
      .assign "n" (.var "w"),   -- 1425
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1437,   -- 1426
      .choose "ret" (.lit 18446744073709551616),   -- 1427
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1435,   -- 1428
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 1429
      .br (.ne (.var "ret") (.var "n")) 1433,   -- 1430
      .assign "ok" (.lit 0),   -- 1431
      .jmp 1433,   -- 1432
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1433
      .jmp 1436,   -- 1434
      .assign "ok" (.lit 0),   -- 1435
      .jmp 1439,   -- 1436
      .assign "ok" (.lit 0),   -- 1437
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1438
      .jmp 1411,   -- 1439
      .br (.ne (.var "tot") (.lit 0)) 1443,   -- 1440
      .assign "ret" (.var "tot"),   -- 1441
      .jmp 1446,   -- 1442
      .br (.eq (.var "ok") (.lit 1)) 1446,   -- 1443
      .assign "ret" (.lit 0),   -- 1444
      .jmp 1446,   -- 1445
      .jmp 1501,   -- 1446
      .br (.lt (.sym "RECORD_MSG_MAX" 4112) (.var "rec")) 1450,   -- 1447
      .assign "ret" (.var "rec"),   -- 1448
      .jmp 1501,   -- 1449
      .assign "j" (.lit 0),   -- 1450
      .assign "tot" (.lit 0),   -- 1451
      .assign "ok" (.lit 1),   -- 1452
      .assign "ret" (.lit 0),   -- 1453
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 1497,   -- 1454
      .choose "left" (.lit 2),   -- 1455
      .choose "w" (.lit 18446744073709551616),   -- 1456
      .br (.ne (.var "left") (.lit 0)) 1461,   -- 1457
      .assign "ok" (.lit 0),   -- 1458
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1459
      .jmp 1496,   -- 1460
      .assign "p" (.var "w"),   -- 1461
      .choose "left" (.lit 2),   -- 1462
      .choose "w" (.lit 18446744073709551616),   -- 1463
      .br (.ne (.var "left") (.lit 0)) 1468,   -- 1464
      .assign "ok" (.lit 0),   -- 1465
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1466
      .jmp 1496,   -- 1467
      .assign "n" (.var "w"),   -- 1468
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1494,   -- 1469
      .br (.and (.lt (.var "n") (.add (.var "rec") (.lit 1))) (.lt (.var "tot") (.add (.sub (.var "rec") (.var "n")) (.lit 1)))) 1491,   -- 1470
      .assign "i" (.lit 0),   -- 1471
      .assign "left" (.lit 0),   -- 1472
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 1484,   -- 1473
      .assign "k" (.sub (.var "n") (.var "i")),   -- 1474
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 1478,   -- 1475
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 1476
      .jmp 1478,   -- 1477
      .choose "left" (.lit 2),   -- 1478
      .br (.eq (.var "left") (.lit 0)) 1483,   -- 1479
      .prim "record_put",   -- 1480
      .assign "i" (.add (.var "i") (.var "k")),   -- 1481
      .jmp 1483,   -- 1482
      .jmp 1473,   -- 1483
      .br (.eq (.var "left") (.lit 0)) 1488,   -- 1484
      .assign "tot" (.add (.var "tot") (.var "n")),   -- 1485
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1486
      .jmp 1490,   -- 1487
      .assign "ok" (.lit 0),   -- 1488
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1489
      .jmp 1493,   -- 1490
      .assign "ok" (.lit 0),   -- 1491
      .choose "ret" (.lit 18446744073709551616),   -- 1492
      .jmp 1496,   -- 1493
      .assign "ok" (.lit 0),   -- 1494
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1495
      .jmp 1454,   -- 1496
      .br (.and (.eq (.var "ok") (.lit 1)) (.ne (.var "tot") (.lit 0))) 1500,   -- 1497
      .choose "ret" (.lit 18446744073709551616),   -- 1498
      .jmp 1500,   -- 1499
      .prim "record_done",   -- 1500
      .jmp 1503,   -- 1501
      .choose "ret" (.lit 18446744073709551616),   -- 1502
      .jmp 1504,   -- 1503
      .choose "ret" (.lit 18446744073709551616),   -- 1504
      .jmp 1506,   -- 1505
      .jmp 1508,   -- 1506
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1507
      .jmp 1689,   -- 1508
      .br (.eq (.var "nr") (.sym "SYS_recvmsg" 47)) 1608,   -- 1509
      .assign "p" (.var "a1"),   -- 1510
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "MSGHDR_LEN" 56)) (.lit 1))) 1606,   -- 1511
      .choose "left" (.lit 2),   -- 1512
      .br (.ne (.var "left") (.lit 0)) 1516,   -- 1513
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1514
      .jmp 1605,   -- 1515
      .choose "ret" (.lit 18446744073709551616),   -- 1516
      .br (.eq (.var "ret") (.lit 0)) 1605,   -- 1517
      .choose "v" (.lit 18446744073709551616),   -- 1518
      .choose "c" (.lit 18446744073709551616),   -- 1519
      .br (.and (.lt (.var "c") (.add (.sym "WRITEV_IOV_MAX" 16) (.lit 1))) (.lt (.var "v") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "WRITEV_IOV_BYTES" 256)) (.lit 1)))) 1561,   -- 1520
      .assign "j" (.lit 0),   -- 1521
      .assign "tot" (.lit 0),   -- 1522
      .assign "ok" (.lit 1),   -- 1523
      .assign "ret" (.lit 0),   -- 1524
      .br (.and (.lt (.var "j") (.var "c")) (.eq (.var "ok") (.lit 1))) 1554,   -- 1525
      .choose "left" (.lit 2),   -- 1526
      .choose "w" (.lit 18446744073709551616),   -- 1527
      .br (.ne (.var "left") (.lit 0)) 1532,   -- 1528
      .assign "ok" (.lit 0),   -- 1529
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1530
      .jmp 1553,   -- 1531
      .assign "p" (.var "w"),   -- 1532
      .choose "left" (.lit 2),   -- 1533
      .choose "w" (.lit 18446744073709551616),   -- 1534
      .br (.ne (.var "left") (.lit 0)) 1539,   -- 1535
      .assign "ok" (.lit 0),   -- 1536
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1537
      .jmp 1553,   -- 1538
      .assign "n" (.var "w"),   -- 1539
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1551,   -- 1540
      .choose "ret" (.lit 18446744073709551616),   -- 1541
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1549,   -- 1542
      .assign "tot" (.add (.var "tot") (.var "ret")),   -- 1543
      .br (.ne (.var "ret") (.var "n")) 1547,   -- 1544
      .assign "ok" (.lit 0),   -- 1545
      .jmp 1547,   -- 1546
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1547
      .jmp 1550,   -- 1548
      .assign "ok" (.lit 0),   -- 1549
      .jmp 1553,   -- 1550
      .assign "ok" (.lit 0),   -- 1551
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1552
      .jmp 1525,   -- 1553
      .br (.ne (.var "tot") (.lit 0)) 1557,   -- 1554
      .assign "ret" (.var "tot"),   -- 1555
      .jmp 1560,   -- 1556
      .br (.eq (.var "ok") (.lit 1)) 1560,   -- 1557
      .assign "ret" (.lit 0),   -- 1558
      .jmp 1560,   -- 1559
      .jmp 1562,   -- 1560
      .choose "ret" (.lit 18446744073709551616),   -- 1561
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1603,   -- 1562
      .assign "sv" (.var "ret"),   -- 1563
      .choose "n" (.lit 18446744073709551616),   -- 1564
      .br (.ne (.var "n") (.lit 0)) 1593,   -- 1565
      .choose "p" (.lit 18446744073709551616),   -- 1566
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1591,   -- 1567
      .assign "i" (.lit 0),   -- 1568
      .assign "left" (.lit 0),   -- 1569
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "left") (.lit 0))) 1580,   -- 1570
      .assign "k" (.sub (.var "n") (.var "i")),   -- 1571
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 1575,   -- 1572
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 1573
      .jmp 1575,   -- 1574
      .choose "left" (.lit 2),   -- 1575
      .br (.eq (.var "left") (.lit 0)) 1579,   -- 1576
      .assign "i" (.add (.var "i") (.var "k")),   -- 1577
      .jmp 1579,   -- 1578
      .jmp 1570,   -- 1579
      .br (.eq (.var "left") (.lit 0)) 1583,   -- 1580
      .assign "ret" (.var "n"),   -- 1581
      .jmp 1587,   -- 1582
      .br (.eq (.var "i") (.lit 0)) 1586,   -- 1583
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1584
      .jmp 1587,   -- 1585
      .assign "ret" (.var "i"),   -- 1586
      .br (.eq (.var "ret") (.var "n")) 1589,   -- 1587
      .jmp 1590,   -- 1588
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1589
      .jmp 1592,   -- 1590
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1591
      .jmp 1593,   -- 1592
      .assign "q" (.var "a1"),   -- 1593
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "MSGHDR_LEN" 56)) (.lit 1))) 1600,   -- 1594
      .choose "left" (.lit 2),   -- 1595
      .br (.ne (.var "left") (.lit 0)) 1599,   -- 1596
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1597
      .jmp 1599,   -- 1598
      .jmp 1601,   -- 1599
      .assign "sv" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1600
      .assign "ret" (.var "sv"),   -- 1601
      .jmp 1603,   -- 1602
      .choose "ret" (.lit 18446744073709551616),   -- 1603
      .jmp 1605,   -- 1604
      .jmp 1607,   -- 1605
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1606
      .jmp 1689,   -- 1607
      .br (.eq (.var "nr") (.sym "SYS_getsockopt" 55)) 1639,   -- 1608
      .assign "q" (.var "a4"),   -- 1609
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 1637,   -- 1610
      .assign "p" (.var "q"),   -- 1611
      .choose "left" (.lit 2),   -- 1612
      .br (.ne (.var "left") (.lit 0)) 1616,   -- 1613
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1614
      .jmp 1636,   -- 1615
      .choose "ret" (.lit 18446744073709551616),   -- 1616
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1636,   -- 1617
      .choose "n" (.add (.sym "SOCK_OPT_MAX" 64) (.lit 1)),   -- 1618
      .assign "p" (.var "a3"),   -- 1619
      .br (.and (.lt (.var "n") (.add (.sym "USER_TOP" 140737488355328) (.lit 1))) (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.var "n")) (.lit 1)))) 1634,   -- 1620
      .assign "left" (.lit 0),   -- 1621
      .br (.ne (.var "n") (.lit 0)) 1625,   -- 1622
      .choose "left" (.lit 2),   -- 1623
      .jmp 1625,   -- 1624
      .br (.ne (.var "left") (.lit 0)) 1628,   -- 1625
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1626
      .jmp 1633,   -- 1627
      .prim "sys_getsockopt_put",   -- 1628
      .choose "left" (.lit 2),   -- 1629
      .br (.ne (.var "left") (.lit 0)) 1633,   -- 1630
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1631
      .jmp 1633,   -- 1632
      .jmp 1635,   -- 1633
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1634
      .jmp 1636,   -- 1635
      .jmp 1638,   -- 1636
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1637
      .jmp 1689,   -- 1638
      .br (.eq (.var "nr") (.sym "SYS_setsockopt" 54)) 1653,   -- 1639
      .br (.lt (.var "a4") (.lit 4)) 1643,   -- 1640
      .choose "ret" (.lit 18446744073709551616),   -- 1641
      .jmp 1652,   -- 1642
      .assign "p" (.var "a3"),   -- 1643
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.lit 4)) (.lit 1))) 1651,   -- 1644
      .choose "left" (.lit 2),   -- 1645
      .br (.ne (.var "left") (.lit 0)) 1649,   -- 1646
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1647
      .jmp 1650,   -- 1648
      .choose "ret" (.lit 18446744073709551616),   -- 1649
      .jmp 1652,   -- 1650
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1651
      .jmp 1689,   -- 1652
      .br (.eq (.var "nr") (.sym "SYS_statfs" 137)) 1674,   -- 1653
      .assign "p" (.var "a0"),   -- 1654
      .br (.lt (.var "p") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "EXEC_STR_MAX" 256)) (.lit 1))) 1672,   -- 1655
      .choose "left" (.lit 2),   -- 1656
      .br (.ne (.var "left") (.lit 0)) 1660,   -- 1657
      .assign "ret" (.var "left"),   -- 1658
      .jmp 1671,   -- 1659
      .assign "q" (.var "a1"),   -- 1660
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STATFS_LEN" 120)) (.lit 1))) 1670,   -- 1661
      .choose "ret" (.lit 18446744073709551616),   -- 1662
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1669,   -- 1663
      .choose "left" (.lit 2),   -- 1664
      .br (.ne (.var "left") (.lit 0)) 1668,   -- 1665
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1666
      .jmp 1668,   -- 1667
      .jmp 1669,   -- 1668
      .jmp 1671,   -- 1669
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1670
      .jmp 1673,   -- 1671
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1672
      .jmp 1689,   -- 1673
      .br (.eq (.var "nr") (.sym "SYS_fstatfs" 138)) 1687,   -- 1674
      .assign "q" (.var "a1"),   -- 1675
      .br (.lt (.var "q") (.add (.sub (.sym "USER_TOP" 140737488355328) (.sym "STATFS_LEN" 120)) (.lit 1))) 1685,   -- 1676
      .choose "ret" (.lit 18446744073709551616),   -- 1677
      .br (.lt (.var "ret") (.sym "ERR_FIRST" 18446744073709547521)) 1684,   -- 1678
      .choose "left" (.lit 2),   -- 1679
      .br (.ne (.var "left") (.lit 0)) 1683,   -- 1680
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1681
      .jmp 1683,   -- 1682
      .jmp 1684,   -- 1683
      .jmp 1686,   -- 1684
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1685
      .jmp 1689,   -- 1686
      .prim "sys_enosys",   -- 1687
      .assign "ret" (.sym "ERR(ENOSYS)" 18446744073709551578),   -- 1688
      .jmp 0   -- 1689
    ] := by
  decide

/-! ## The sites

The pcs of the calls that touch user memory, or hand a checked range
to the file layer: each the `choose` its call body compiles to, and
the calls that keep a pointer for a later use (set_tid_address,
clone's ctid, futex's word). -/

def sitePath : Nat := 125          -- left = exec_path(p)
def siteArgWord : Nat := 133       -- left = copy_in_word(v + 8 * i, &w); its word is 113
def siteArg : Nat := 143           -- left = exec_arg(i, w)
def siteEnvWord : Nat := 158      -- left = copy_in_word(e + 8 * j, &w); its word is 138
def siteEnv : Nat := 168          -- left = exec_env(j, w)
def siteWaitStatus : Nat := 191   -- left = copy_out_word(p, st)
def siteSigactionIn : Nat := 245  -- left = copy_in_scratch(p, SIGACTION_LEN)
def siteSigactionOut : Nat := 252 -- left = copy_out_scratch(q, SIGACTION_LEN)
def siteSigmaskIn : Nat := 266    -- left = copy_in_scratch(p, SIGSET_LEN)
def siteSigmaskOut : Nat := 273   -- left = copy_out_scratch(q, SIGSET_LEN)
def siteRlimitIn : Nat := 287     -- left = copy_in_scratch(p, RLIMIT_LEN)
def siteRlimitOut : Nat := 294    -- left = copy_out_scratch(q, RLIMIT_LEN)
def siteClock : Nat := 307        -- left = copy_out_scratch(q, TIMESPEC_LEN)
def siteSleep : Nat := 318        -- left = copy_in_scratch(p, TIMESPEC_LEN)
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
def siteFutexIn : Nat := 492      -- left = copy_in_scratch(p, TIMESPEC_LEN), the timeout
def siteFutex : Nat := 497        -- ret = sys_futex(w, ...): the word read under the sleepq lock
def siteWrite : Nat := 12         -- ret = sys_write(a0, p, n): the range handed to the file layer
def siteIovBase : Nat := 27       -- left = copy_in_word(v + 16 * j, &w), writev's; its word is 28
def siteIovLen : Nat := 34        -- left = copy_in_word(v + 16 * j + 8, &w); its word is 35
def siteWritevBuf : Nat := 42     -- ret = sys_write(a0, p, n), one iovec's range
def siteGIovBase : Nat := 70      -- left = copy_in_word(v + 16 * j, &w), a record file's writev; its word is 68
def siteGIovLen : Nat := 77       -- left = copy_in_word(v + 16 * j + 8, &w); its word is 75
def siteGatherIn : Nat := 93      -- left = vfs_copy_in_chunk(p + i, k), one chunk of an iovec gathered
def siteRead : Nat := 526         -- ret = sys_read(a0, p, n)
def siteRIovBase : Nat := 539     -- left = copy_in_word(v + 16 * j, &w), readv's; its word is 465
def siteRIovLen : Nat := 546      -- left = copy_in_word(v + 16 * j + 8, &w); its word is 472
def siteReadvBuf : Nat := 554     -- ret = sys_read(a0, p, n), one iovec's range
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
def siteRecvfromBuf : Nat := 1356  -- ret = sys_read(a0, p, n), recvfrom's
def siteSendmsgIn : Nat := 1365  -- left = copy_in_scratch(p, MSGHDR_LEN), sendmsg's
def siteSendmsgCtl : Nat := 1382  -- left = sock_ctl_in(p + i, k), a chunk of sendmsg's control
def siteSIovBase : Nat := 1412  -- left = copy_in_word(v + 16 * j, &w), sendmsg's
def siteSIovLen : Nat := 1419  -- left = copy_in_word(v + 16 * j + 8, &w)
def siteSendmsgBuf : Nat := 1427  -- ret = sys_write(a0, p, n), one iovec of sendmsg's
def siteSGIovBase : Nat := 1455  -- left = copy_in_word(v + 16 * j, &w), sendmsg on a record file
def siteSGIovLen : Nat := 1462  -- left = copy_in_word(v + 16 * j + 8, &w)
def siteSGatherIn : Nat := 1478  -- left = vfs_copy_in_chunk(p + i, k), sendmsg's gather
def siteRecvmsgIn : Nat := 1512  -- left = copy_in_scratch(p, MSGHDR_LEN), recvmsg's
def siteMIovBase : Nat := 1526  -- left = copy_in_word(v + 16 * j, &w), recvmsg's
def siteMIovLen : Nat := 1533  -- left = copy_in_word(v + 16 * j + 8, &w)
def siteRecvmsgBuf : Nat := 1541  -- ret = sys_read(a0, p, n), one iovec of recvmsg's
def siteRecvmsgCtl : Nat := 1575  -- left = sock_ctl_out(p + i, k), a chunk of recvmsg's control
def siteRecvmsgOut : Nat := 1595  -- left = copy_out_scratch(q, MSGHDR_LEN), recvmsg's msghdr
def siteSockoptLenIn : Nat := 1612  -- left = copy_in_scratch(p, 4), getsockopt's length
def siteSockoptOut : Nat := 1623  -- left = copy_out_scratch(p, n), getsockopt's value
def siteSockoptLenOut : Nat := 1629  -- left = copy_out_scratch(q, 4), getsockopt's length
def siteSetsockoptIn : Nat := 1645  -- left = copy_in_scratch(p, 4), setsockopt's value
def sitePathStatfs : Nat := 1656  -- left = vfs_path_in(p), statfs's
def siteStatfsOut : Nat := 1664   -- left = copy_out_scratch(q, STATFS_LEN), statfs's
def siteFstatfsOut : Nat := 1679  -- left = copy_out_scratch(q, STATFS_LEN), fstatfs's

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
    prog[siteFstatfsOut]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

local notation "T" => (140737488355328 : Nat)

/-- Inside execve after its three pointers passed the check (the
pointers are not written again there). -/
def execRange (pc : Nat) : Prop := 124 ≤ pc ∧ pc ≤ 183
/-- Inside wait4 after the status pointer passed the check. -/
def waitRange (pc : Nat) : Prop := 189 ≤ pc ∧ pc ≤ 190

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
  (65 ≤ c.pc ∧ c.pc ≤ 115 → c.l "rec" ≤ 4112) ∧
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
  (execRange c.pc → c.l "p" + 256 ≤ T ∧ c.l "v" + 256 ≤ T ∧ c.l "e" + 256 ≤ T) ∧
  (c.pc = sitePath → c.l "p" + 256 ≤ T) ∧
  (c.pc = siteArgWord → c.l "v" + 8 * c.l "i" + 8 ≤ T) ∧
  (c.pc = siteArg → c.l "w" + 256 ≤ T) ∧
  (c.pc = siteEnvWord → c.l "e" + 8 * c.l "j" + 8 ≤ T) ∧
  (c.pc = siteEnv → c.l "w" + 256 ≤ T) ∧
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
  (487 ≤ c.pc ∧ c.pc ≤ 501 → c.l "w" + 4 ≤ T) ∧
  (490 ≤ c.pc ∧ c.pc ≤ 494 → c.l "p" = 0 ∨ c.l "p" + 16 ≤ T) ∧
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
  (1375 ≤ c.pc ∧ c.pc ≤ 1386 → c.l "p" + c.l "n" ≤ T) ∧
  (1376 ≤ c.pc ∧ c.pc ≤ 1386 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 1378 → c.l "i" < c.l "n") ∧
  (c.pc = 1379 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 1380 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (1381 ≤ c.pc ∧ c.pc ≤ 1384 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteSendmsgCtl → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (1405 ≤ c.pc ∧ c.pc ≤ 1496 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (1412 ≤ c.pc ∧ c.pc ≤ 1433 → c.l "j" < c.l "c") ∧
  (1455 ≤ c.pc ∧ c.pc ≤ 1486 → c.l "j" < c.l "c") ∧
  (c.pc = siteSGIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteSGIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (1470 ≤ c.pc ∧ c.pc ≤ 1483 → c.l "p" + c.l "n" ≤ T) ∧
  (1447 ≤ c.pc ∧ c.pc ≤ 1500 → c.l "rec" ≠ 0) ∧
  (1450 ≤ c.pc ∧ c.pc ≤ 1500 → c.l "rec" ≤ 4112) ∧
  (1471 ≤ c.pc ∧ c.pc ≤ 1485 → c.l "tot" + c.l "n" ≤ c.l "rec") ∧
  (1452 ≤ c.pc ∧ c.pc ≤ 1498 → c.l "tot" ≤ c.l "rec") ∧
  (c.pc = 1498 → c.l "ok" = 1 ∧ c.l "tot" ≠ 0 ∧ c.l "tot" ≤ c.l "rec") ∧
  (1472 ≤ c.pc ∧ c.pc ≤ 1483 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 1474 → c.l "i" < c.l "n") ∧
  (c.pc = 1475 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 1476 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (1477 ≤ c.pc ∧ c.pc ≤ 1481 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteSGatherIn → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (c.pc = 1480 → c.l "k" ≤ 256 ∧ c.l "tot" + c.l "i" + c.l "k" ≤ c.l "rec") ∧
  (c.pc = siteSIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteSIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteSendmsgBuf → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteRecvmsgIn → c.l "p" + 56 ≤ T) ∧
  (1521 ≤ c.pc ∧ c.pc ≤ 1553 → c.l "v" + 256 ≤ T ∧ c.l "c" ≤ 16) ∧
  (1526 ≤ c.pc ∧ c.pc ≤ 1547 → c.l "j" < c.l "c") ∧
  (c.pc = siteMIovBase → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteMIovLen → c.l "v" + 16 * c.l "j" + 16 ≤ T) ∧
  (c.pc = siteRecvmsgBuf → c.l "p" + c.l "n" ≤ T) ∧
  (1568 ≤ c.pc ∧ c.pc ≤ 1579 → c.l "p" + c.l "n" ≤ T) ∧
  (1569 ≤ c.pc ∧ c.pc ≤ 1579 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 1571 → c.l "i" < c.l "n") ∧
  (c.pc = 1572 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 1573 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (1574 ≤ c.pc ∧ c.pc ≤ 1577 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = siteRecvmsgCtl → c.l "k" ≤ 256 ∧ c.l "p" + c.l "i" + c.l "k" ≤ T) ∧
  (c.pc = siteRecvmsgOut → c.l "q" + 56 ≤ T) ∧
  (1611 ≤ c.pc ∧ c.pc ≤ 1629 → c.l "q" + 4 ≤ T) ∧
  (c.pc = siteSockoptLenIn → c.l "p" + 4 ≤ T) ∧
  (1619 ≤ c.pc ∧ c.pc ≤ 1623 → c.l "n" ≤ 64) ∧
  (1621 ≤ c.pc ∧ c.pc ≤ 1623 → c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSockoptOut → c.l "n" ≤ 512 ∧ c.l "p" + c.l "n" ≤ T) ∧
  (c.pc = siteSockoptLenOut → c.l "q" + 4 ≤ T) ∧
  (c.pc = siteSetsockoptIn → c.l "p" + 4 ≤ T) ∧
  (c.pc = sitePathStatfs → c.l "p" + 256 ≤ T) ∧
  (1662 ≤ c.pc ∧ c.pc ≤ 1668 → c.l "q" + 120 ≤ T) ∧
  (c.pc = siteStatfsOut → c.l "q" + 120 ≤ T) ∧
  (1677 ≤ c.pc ∧ c.pc ≤ 1683 → c.l "q" + 120 ≤ T) ∧
  (c.pc = siteFstatfsOut → c.l "q" + 120 ≤ T)

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut]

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
  !decide (487 ≤ p ∧ p ≤ 501) && (
  !decide (490 ≤ p ∧ p ≤ 494) && (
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
  !decide (1375 ≤ p ∧ p ≤ 1386) && (
  !decide (1376 ≤ p ∧ p ≤ 1386) && (
  !decide (p = 1378) && (
  !decide (p = 1379) && (
  !decide (p = 1380) && (
  !decide (1381 ≤ p ∧ p ≤ 1384) && (
  !decide (p = siteSendmsgCtl) && (
  !decide (1405 ≤ p ∧ p ≤ 1496) && (
  !decide (1412 ≤ p ∧ p ≤ 1433) && (
  !decide (1455 ≤ p ∧ p ≤ 1486) && (
  !decide (p = siteSGIovBase) && (
  !decide (p = siteSGIovLen) && (
  !decide (1470 ≤ p ∧ p ≤ 1483) && (
  !decide (1447 ≤ p ∧ p ≤ 1500) && (
  !decide (1450 ≤ p ∧ p ≤ 1500) && (
  !decide (1471 ≤ p ∧ p ≤ 1485) && (
  !decide (1452 ≤ p ∧ p ≤ 1498) && (
  !decide (p = 1498) && (
  !decide (1472 ≤ p ∧ p ≤ 1483) && (
  !decide (p = 1474) && (
  !decide (p = 1475) && (
  !decide (p = 1476) && (
  !decide (1477 ≤ p ∧ p ≤ 1481) && (
  !decide (p = siteSGatherIn) && (
  !decide (p = 1480) && (
  !decide (p = siteSIovBase) && (
  !decide (p = siteSIovLen) && (
  !decide (p = siteSendmsgBuf) && (
  !decide (p = siteRecvmsgIn) && (
  !decide (1521 ≤ p ∧ p ≤ 1553) && (
  !decide (1526 ≤ p ∧ p ≤ 1547) && (
  !decide (p = siteMIovBase) && (
  !decide (p = siteMIovLen) && (
  !decide (p = siteRecvmsgBuf) && (
  !decide (1568 ≤ p ∧ p ≤ 1579) && (
  !decide (1569 ≤ p ∧ p ≤ 1579) && (
  !decide (p = 1571) && (
  !decide (p = 1572) && (
  !decide (p = 1573) && (
  !decide (1574 ≤ p ∧ p ≤ 1577) && (
  !decide (p = siteRecvmsgCtl) && (
  !decide (p = siteRecvmsgOut) && (
  !decide (1611 ≤ p ∧ p ≤ 1629) && (
  !decide (p = siteSockoptLenIn) && (
  !decide (1619 ≤ p ∧ p ≤ 1623) && (
  !decide (1621 ≤ p ∧ p ≤ 1623) && (
  !decide (p = siteSockoptOut) && (
  !decide (p = siteSockoptLenOut) && (
  !decide (p = siteSetsockoptIn) && (
  !decide (p = sitePathStatfs) && (
  !decide (1662 ≤ p ∧ p ≤ 1668) && (
  !decide (p = siteStatfsOut) && (
  !decide (1677 ≤ p ∧ p ≤ 1683) && (
  !decide (p = siteFstatfsOut))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
        <;> (try simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut,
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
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
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text42)

set_option maxRecDepth 100000 in
def text43 : { C : List Instr // (prog.drop 1376).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w43 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1376 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1408) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1376 .. 1408 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text43.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text43)

set_option maxRecDepth 100000 in
def text44 : { C : List Instr // (prog.drop 1408).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w44 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1408 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1440) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1408 .. 1440 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text44.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text44)

set_option maxRecDepth 100000 in
def text45 : { C : List Instr // (prog.drop 1440).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w45 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1440 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1472) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1440 .. 1472 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text45.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text45)

set_option maxRecDepth 100000 in
def text46 : { C : List Instr // (prog.drop 1472).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w46 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1472 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1504) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1472 .. 1504 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text46.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text46)

set_option maxRecDepth 100000 in
def text47 : { C : List Instr // (prog.drop 1504).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w47 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1504 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1536) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1504 .. 1536 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text47.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text47)

set_option maxRecDepth 100000 in
def text48 : { C : List Instr // (prog.drop 1536).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w48 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1536 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1568) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1536 .. 1568 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text48.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text48)

set_option maxRecDepth 100000 in
def text49 : { C : List Instr // (prog.drop 1568).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w49 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1568 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1600) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1568 .. 1600 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text49.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text49)

set_option maxRecDepth 100000 in
def text50 : { C : List Instr // (prog.drop 1600).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w50 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1600 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1632) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1600 .. 1632 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text50.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text50)

set_option maxRecDepth 100000 in
def text51 : { C : List Instr // (prog.drop 1632).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w51 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1632 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1664) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1632 .. 1664 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text51.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text51)

set_option maxRecDepth 100000 in
def text52 : { C : List Instr // (prog.drop 1664).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w52 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1664 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1664 .. 1690 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text52.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at hi
       site_closer hp hi text52)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 32 ∨ (32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 64) ∨ (64 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 96) ∨ (96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 128) ∨ (128 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 160) ∨ (160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 192) ∨ (192 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 224) ∨ (224 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 256) ∨ (256 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 288) ∨ (288 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 320) ∨ (320 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 352) ∨ (352 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 384) ∨ (384 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 416) ∨ (416 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 448) ∨ (448 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 480) ∨ (480 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 512) ∨ (512 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 544) ∨ (544 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 576) ∨ (576 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 608) ∨ (608 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 640) ∨ (640 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 672) ∨ (672 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 704) ∨ (704 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 736) ∨ (736 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 768) ∨ (768 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 800) ∨ (800 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 832) ∨ (832 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 864) ∨ (864 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 896) ∨ (896 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 928) ∨ (928 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 960) ∨ (960 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 992) ∨ (992 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1024) ∨ (1024 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1056) ∨ (1056 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1088) ∨ (1088 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1120) ∨ (1120 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1152) ∨ (1152 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1184) ∨ (1184 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1216) ∨ (1216 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1248) ∨ (1248 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1280) ∨ (1280 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1312) ∨ (1312 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1344) ∨ (1344 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1376) ∨ (1376 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1408) ∨ (1408 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1440) ∨ (1440 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1472) ∨ (1472 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1504) ∨ (1504 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1536) ∨ (1536 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1568) ∨ (1568 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1600) ∨ (1600 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1632) ∨ (1632 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1664) ∨ 1664 ≤ (s.cpu c).pc) with hw | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw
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
    · exact inv_step_w38 s c v h h1 h2
    · exact inv_step_w39 s c v h h1 h2
    · exact inv_step_w40 s c v h h1 h2
    · exact inv_step_w41 s c v h h1 h2
    · exact inv_step_w42 s c v h h1 h2
    · exact inv_step_w43 s c v h h1 h2
    · exact inv_step_w44 s c v h h1 h2
    · exact inv_step_w45 s c v h h1 h2
    · exact inv_step_w46 s c v h h1 h2
    · exact inv_step_w47 s c v h h1 h2
    · exact inv_step_w48 s c v h h1 h2
    · exact inv_step_w49 s c v h h1 h2
    · exact inv_step_w50 s c v h h1 h2
    · exact inv_step_w51 s c v h h1 h2
    · exact inv_step_w52 s c v h hw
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
      simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut] at $hc:ident $hs:ident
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
within the stage's room `rec`, which is at most RECORD_MSG_MAX, with
`k ≤ SYS_WRITE_MAX` (record_put's check, which the trusted glue makes
again against the room, never fails). -/
theorem record_put_inside (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 95) :
    (s.cpu c).l "k" ≤ 256 ∧ (s.cpu c).l "tot" + (s.cpu c).l "i" + (s.cpu c).l "k" ≤ (s.cpu c).l "rec" ∧
      (s.cpu c).l "rec" ≤ 4112 := by
  have hc := sites_checked n h c
  at_site hc hs

/-- The gather's one hand-over (`sys_write_record`, pc 113) is reached
only with `ok = 1`, which every failure of the gather (a vector word
or a chunk not copied, a range outside the user half, a total over
the room) clears: so a fault part-way hands nothing over, and what is
handed over is `tot` bytes, 1 to the room `rec`, at most
RECORD_MSG_MAX. -/
theorem record_write_whole (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 113) :
    (s.cpu c).l "ok" = 1 ∧ (s.cpu c).l "tot" ≠ 0 ∧ (s.cpu c).l "tot" ≤ (s.cpu c).l "rec" ∧
      (s.cpu c).l "rec" ≤ 4112 := by
  have hc := sites_checked n h c
  at_site hc hs

/-- The gather's shape, one pass over a listing from pc `p`: an
instruction in 65..114 goes only to 65..115; the one at 115 is
`record_done` and goes only to 116; any other goes into 65..115 only
from 62 to 65. -/
def gatherShape : List Instr → Nat → Bool
  | [], _ => true
  | ins :: rest, p =>
    (if 65 ≤ p ∧ p < 115 then (ins.nextPcs p).all fun q => decide (65 ≤ q ∧ q ≤ 115)
     else if p = 115 then decide (ins = .prim "record_done") && decide (ins.nextPcs p = [116])
     else (ins.nextPcs p).all fun q => !decide (65 ≤ q ∧ q ≤ 115) || decide (p = 62 ∧ q = 65))
    && gatherShape rest (p + 1)

/-- The record stage is given back exactly once on every path out of
the gather, a fact of the program's text (`gatherShape`).
`sys_fd_record`'s answer (pc 20) of a room, `1 ≤ rec ≤
RECORD_MSG_MAX`, is the one way into the gather's pcs 65..115 (from
the test at 62, `rec ≠ 0` there by the test at 21, `rec ≤
RECORD_MSG_MAX` by its own: the invariant's two clauses); no
instruction of 65..114 goes outside 65..115; pc 115 is
`record_done`, and it goes to 116, outside. So every run that takes
a stage and leaves the gather passes `record_done` once and once only
before it can take another; the answers 0 (no record file) and an
error (no stage held: ENOMEM) go to 22 and 63, never into the
gather. That each loop of the gather ends (at most WRITEV_IOV_MAX
iovecs of at most RECORD_MSG_MAX bytes) is not proved here. -/
theorem record_done_once :
    gatherShape prog 0 = true ∧
    prog[20]? = some (.choose "rec" (.lit 18446744073709551616)) ∧
    prog[62]? = some (.br (.lt (.sym "RECORD_MSG_MAX" 4112) (.var "rec")) 65) := by
  rw [prog_eq]; decide +kernel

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
    "ret = record_too_long()", "ret = sys_write_record(a0, tot)", "record_done()", "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)", "left = exec_path(p)",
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
    "ret = sys_getrusage(a0)", "left = copy_out_scratch(q, RUSAGE_LEN)",
    "left = mount_type_in(p)", "left = vfs_path_in(p)", "left = mount_data_in(p)", "left = vfs_path_in(p)",
    "ret = sys_mount(a0 != 0, a2 != 0, a3, a4 != 0)",
    "ret = sys_umount2_flags(a1)", "left = vfs_path_in(p)", "ret = sys_umount2(a1)",
    "ret = sys_socket(a0, a1, a2)", "left = copy_in_scratch(p, SOCKADDR_IN_LEN)",
    "ret = sys_connect(a0, p != 0, a2)",
    "left = vfs_path_in(p)", "ret = sys_unlink()", "left = vfs_path_in(p)", "ret = sys_unlinkat(a0, a2)",
   "ret = sys_socketpair(a0, a1, a2)",
    "left = copy_out_scratch(q, 8)", "ret = sys_pipe2_abort()", "sys_pipe2_commit()", "ret = sys_shutdown(a0, a1)",
    "ret = sys_send_begin(a0, a3, a4, a5)", "ret = sys_write(a0, p, n)", "ret = sys_send_end(a0, a2, ret)",
    "ret = sys_recv_begin(a0, a3)", "ret = sys_read(a0, p, n)", "ret = sys_recv_end(ret)",
    "left = copy_in_scratch(p, MSGHDR_LEN)", "ret = sys_sendmsg_begin(a0, a2)", "n = sock_ctl_len()", "p = sock_ctl_ptr()",
    "left = sock_ctl_in(p + i, k)", "ret = sys_sendmsg_ctl(a0)", "v = sock_iov()", "c = sock_iovlen()",
    "rec = sys_fd_record(a0)", "left = copy_in_word(v + 16 * j, &w)", "left = copy_in_word(v + 16 * j + 8, &w)",
    "ret = sys_write(a0, p, n)", "left = copy_in_word(v + 16 * j, &w)", "left = copy_in_word(v + 16 * j + 8, &w)",
    "left = vfs_copy_in_chunk(p + i, k)", "record_put(tot + i, k)", "ret = record_too_long()",
    "ret = sys_write_record(a0, tot)", "record_done()", "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)",
    "ret = sys_sendmsg_end(a0, ret)", "left = copy_in_scratch(p, MSGHDR_LEN)", "ret = sys_recvmsg_begin(a0, a2)",
    "v = sock_iov()", "c = sock_iovlen()", "left = copy_in_word(v + 16 * j, &w)",
    "left = copy_in_word(v + 16 * j + 8, &w)", "ret = sys_read(a0, p, n)",
    "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)", "n = sys_recvmsg_ctl(a0)", "p = sock_ctl_ptr()",
    "left = sock_ctl_out(p + i, k)", "left = copy_out_scratch(q, MSGHDR_LEN)", "ret = sys_recvmsg_end(ret)",
    "left = copy_in_scratch(p, 4)", "ret = sys_getsockopt(a0, a1, a2)", "n = sys_getsockopt_len()",
    "left = copy_out_scratch(p, n)", "sys_getsockopt_put()", "left = copy_out_scratch(q, 4)",
    "ret = sys_setsockopt(a0, a1, a2, 0)", "left = copy_in_scratch(p, 4)", "ret = sys_setsockopt(a0, a1, a2, 1)",
    "left = vfs_path_in(p)", "ret = sys_statfs(AT_FDCWD)", "left = copy_out_scratch(q, STATFS_LEN)",
    "ret = sys_fstatfs(a0)", "left = copy_out_scratch(q, STATFS_LEN)"] := by
  decide
theorem prims_eq : primNames dispatch = ["record_put", "record_done", "exec_begin", "sys_exit", "sys_exit_group", "record_put", "record_done",
     "sys_getsockopt_put", "sys_enosys"] := by decide

end Syscall.Dispatch
