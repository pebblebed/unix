The ABI target.

This file names the Linux the kernel is compatible with and records
what of its system-call interface is implemented, call by call, as
syscall/INVARIANTS.md's "ABI target" definition requires. Behaviour a
conforming static binary cannot observe is unconstrained.

Target (PLAN.md, decision 11, 2026-11-06): the Linux x86_64 system
call interface as of Linux 6.12, with the numbers of
arch/x86/entry/syscalls/syscall_64.tbl, the register convention
(rax, rdi, rsi, rdx, r10, r8, r9; the result in rax; rcx and r11
clobbered), the errno values and the structure layouts of the
x86_64 user ABI. The reference kernel the differential harness runs
is Alpine Linux 3.21's linux-virt, 6.12.115, under QEMU
(tools/fetch-linux.sh; test/diff). The first libc is musl 1.2.5,
linked statically (tools/musl-build.sh); a static musl binary that
runs on the reference kernel is the working definition of a
conforming binary.

Implemented (syscall/syscall.h holds the numbers; syscall/dispatch.c,
emitted from dispatch.lean, is the table; proc/sys.c most of the
bodies):

    poll           7   at most POLL_MAX_FDS descriptors; POLLIN when a
                       read would not wait (a pipe with bytes, a line
                       or the bytes of the terminal, a regular file
                       always), POLLOUT when a write would not (a pipe
                       with room, the terminal, a file), POLLHUP on a
                       pipe's read end with no writer, POLLERR on its
                       write end with no reader, POLLNVAL for a
                       descriptor not open; with nothing ready the
                       thread re-checks every tick until the timeout
                       (in ms, negative for ever) or a signal (EINTR):
                       a periodic re-check, not a wait queue per file,
                       which is owed; ppoll and select are ENOSYS
    read           0   any open descriptor with the read mode; the
                       whole range checked, then moved in chunks
                       by the file layer (files/rw.lean); a short
                       count at the end of a file; a fault after
                       some bytes returns the count; on the
                       console, a line of the discipline (canonical)
                       or the bytes there (raw), blocking until
                       one is, EINTR on a signal, EAGAIN
                       non-blocking
    write          1   any open descriptor with the write mode, the
                       same way; EBADF otherwise
    open           2   see openat
    close          3
    stat           4   struct stat as Linux fills it (files/vfs.h,
                       struct kstat): the mount's st_dev, the
                       filesystem's inode, nlink (2 plus the
                       subdirectories for a directory), mode, uid
                       and gid 0, rdev for a device, size,
                       blksize 4096, blocks by 512, zero times
    fstat          5
    lstat          6   as stat: no filesystem has a link
    lseek          8   SEEK_SET, SEEK_CUR, SEEK_END on a regular
                       file (EINVAL on a negative result), SET and
                       CUR on a directory's entry index, 0 on the
                       memory devices, ESPIPE on the console
    readv         19   as read over at most WRITEV_IOV_MAX iovecs
    access        21   see faccessat
    pipe          22   see pipe2
    dup           32   the lowest free descriptor
    dup2          33
    fcntl         72   F_DUPFD, F_DUPFD_CLOEXEC, F_GETFD, F_SETFD,
                       F_GETFL, F_SETFL (O_APPEND, O_NONBLOCK);
                       others EINVAL
    getcwd        79   the length with the NUL, ERANGE when the
                       buffer is too small; at most SCRATCH_LEN
                       bytes of path
    chdir         80   a directory, by path; ENOTDIR otherwise
    readlink      89   EINVAL: no filesystem has a link
    getdents64   217   linux_dirent64 records, "." and ".." first,
                       in the filesystem's order; EINVAL when the
                       first does not fit
    openat       257   O_RDONLY, O_WRONLY, O_RDWR and the fourth
                       access mode (neither), O_PATH, O_CLOEXEC,
                       O_DIRECTORY, O_NONBLOCK and O_APPEND kept;
                       O_CREAT on a missing file, O_TRUNC with the
                       write mode, and the write mode on a regular
                       file are EROFS, where Linux's initramfs is
                       writable (the one deliberate divergence of
                       the file calls: every filesystem here is
                       read-only); O_EXCL on an existing file
                       EEXIST; a path through a file ENOTDIR, a
                       missing one ENOENT, a component over
                       NAME_MAX or a path over EXEC_STR_MAX
                       ENAMETOOLONG (Linux allows 4096)
    newfstatat   262   stat relative to a directory descriptor or
                       AT_FDCWD; AT_EMPTY_PATH names the descriptor
    readlinkat   267   EINVAL: no filesystem has a link
    faccessat    269   F_OK, R_OK (every file), W_OK (EROFS but on a
                       device), X_OK (some execute bit); the flags
                       are not read (faccessat2 is ENOSYS)
    dup3         292   O_CLOEXEC; the same descriptor EINVAL
    pipe2        293   O_CLOEXEC and O_NONBLOCK, others EINVAL; the
                       ring holds PIPE_SIZE (4096) bytes where
                       Linux's holds 65536; a read returns what is
                       there, the end of the file once no write end
                       is open, EAGAIN non-blocking; a write takes
                       every byte, sleeping for room, atomic per
                       chunk of SYS_WRITE_MAX where Linux keeps a
                       write of up to PIPE_BUF whole (observable by
                       concurrent writers alone); with no read end
                       open SIGPIPE to the caller's group and EPIPE
                       (the count so far when some bytes went);
                       fstat says a fifo, lseek ESPIPE
    mmap           9   anonymous and private only (a file is EBADF
                       until a memory object exists, item 9); the
                       hint is ignored
                       and MAP_FIXED is EINVAL; W+X is EPERM (W^X is
                       kept at the ABI); PROT_NONE reserves addresses
                       without frames (a reservation, at most
                       USER_RESERVE_MAX per group); addresses are
                       never reused
    mprotect      10   every page of the range mapped or reserved
                       (ENOMEM otherwise, nothing changed); a
                       reserved page given a permission gets a
                       zeroed frame and leaves its reservation,
                       the rest staying reserved; a mapped page's
                       permission changes with a flush when a
                       right goes; W+X is EPERM where Linux allows
                       it (W^X is kept at the ABI, the one
                       deliberate divergence of this call);
                       PROT_NONE on a mapped page keeps the frame
                       and its contents behind a not-present word,
                       a fault on it SEGV_ACCERR, and a later change
                       gives them back (PLAN.md, decision 14)
    munmap        11   whatever is mapped in the range, and the
                       reservations trimmed
    brk           12   a heap of at most USER_BRK_MAX bytes above the
                       image; the unchanged break on any refusal
    rt_sigaction  13   handler, flags, restorer and mask; SA_SIGINFO
                       (the handler always gets all three arguments),
                       SA_ONSTACK, SA_NODEFER and SA_RESETHAND act as
                       on Linux; SA_RESTART is accepted and restarts
                       nothing; SIGKILL and SIGSTOP are EINVAL;
                       sigsetsize must be 8
    rt_sigreturn  15   the frame at the stack pointer: every register,
                       the mask and the floating-point image as the
                       ucontext says; a frame that cannot be read, or
                       whose rip is not a user address, is SIGSEGV
    rt_sigprocmask 14  per thread; a blocked fatal signal waits for a
                       thread that does not block it; SIGKILL and
                       SIGSTOP cannot be blocked; sigsetsize 8
    ioctl         16   the console's requests: TCGETS, TCSETS, TCSETSW
                       and TCSETSF (the 36-byte kernel termios;
                       TCSETSF flushes the input), TIOCGWINSZ and
                       TIOCSWINSZ (zero rows and columns, as the
                       reference kernel's serial console answers),
                       TIOCGPGRP and TIOCSPGRP (a stored pid; no
                       process groups yet), FIONREAD, TCFLSH;
                       any other request ENOTTY; ENOTTY on a file
                       that is not a terminal, EBADF otherwise. A
                       request's structure is copied in and back
                       out whole whichever way it moves
    writev        20   descriptors as write; at most WRITEV_IOV_MAX
                       iovecs, else EINVAL;
                       the count written so far on a fault
    sched_yield   24
    madvise       28   MADV_NORMAL, DONTNEED and FREE accepted and
                       not acted on (ENOMEM if a page of the range
                       has no frame, which also refuses a PROT_NONE
                       mapping); EINVAL otherwise
    nanosleep     35   rounded up to ticks of TICK_MS; EINTR when a
                       signal is to be taken, noticed within two
                       ticks; rem is not written
    getpid        39
    clone         56   CLONE_THREAD | CLONE_VM a thread; CLONE_VM a
                       group sharing the space; neither, a copy; with
                       CLONE_VFORK the parent waits; CLONE_SETTLS
                       sets the child's FS base; CLONE_PARENT_SETTID
                       writes the child's id to ptid before the call
                       returns; CLONE_CHILD_CLEARTID makes ctid the
                       word zeroed and futex-woken at the child's
                       exit; CLONE_CHILD_SETTID is not honoured (musl
                       does not ask); the other flags are accepted
                       and mean nothing yet
    fork          57
    vfork         58
    execve        59   a regular file with an execute bit, by path
                       (ENOENT, EACCES for a directory or a file
                       without one); at most EXEC_ARGV_MAX pointers
                       per vector,
                       EXEC_STR_MAX bytes per string, else E2BIG;
                       static ET_EXEC only, ENOEXEC otherwise; resets
                       the dispositions (SIG_IGN kept), the FS base
                       and the tid word, keeps the mask
    exit          60
    wait4         61   pid > 0 or -1; WNOHANG; rusage ignored; the
                       status word is Linux's (exit code << 8, or the
                       signal number); EINTR when a signal is to be
                       taken
    kill          62   pid > 0 only; the signal is pending for the
                       group unless ignored as it is sent (SIG_IGN,
                       or SIG_DFL for SIGCHLD, SIGURG, SIGWINCH);
                       SIGKILL is fatal at once; 0 is a probe; si_pid
                       and si_uid read 0 in the handler
    uname         63   Punix, punix, 6.12.0-punix, x86_64 (the
                       differential programs print only whether
                       sysname is Linux or Punix)
    getuid       102   0: there is one user
    getgid       104   0
    geteuid      107   0
    getegid      108   0
    getppid      110   0 for init and for an orphan
    sigaltstack  131   per thread; SS_DISABLE, or a stack of at least
                       MINSIGSTKSZ inside the user half (ENOMEM,
                       EFAULT); other flags EINVAL; EPERM while on it;
                       a fork keeps it, a thread or an exec does not
    arch_prctl   158   ARCH_SET_FS (below USER_TOP, else EPERM) and
                       ARCH_GET_FS; the GS codes are EINVAL
    gettid       186   the pid for a group's first thread; a thread
                       made by clone gets the next number from the
                       pids' counter
    tkill         200  a signal to one thread, by its id, which
                       takes it before the group's and is woken out
                       of a wait; 0 probes; SIGKILL is the group's
    futex         202  FUTEX_WAIT with a relative timeout (EAGAIN,
                       ETIMEDOUT, EINTR, EFAULT as on Linux),
                       FUTEX_WAKE, FUTEX_REQUEUE, each with or
                       without FUTEX_PRIVATE_FLAG, which names the
                       same key (no mapping is shared); the word is
                       read under the sleep queue's lock, so no wake
                       after a store is lost (PLAN.md, decision 12);
                       wakes and moves are in batches of
                       FUTEX_BATCH; CMP_REQUEUE, WAKE_OP, the bitset
                       forms, the PI forms and FUTEX_CLOCK_REALTIME
                       on a wait are ENOSYS (musl reports no
                       PTHREAD_PRIO_INHERIT)
    set_tid_address 218  the word is zeroed and futex-woken when the
                       thread leaves its group; a pointer that fails
                       the check is kept as NULL
    clock_nanosleep 230  REALTIME and MONOTONIC, relative or
                       TIMER_ABSTIME, as nanosleep; rem is not
                       written
    tgkill        234  tkill with the group checked
    clock_gettime 228  REALTIME, MONOTONIC and BOOTTIME all read the
                       boot CPU's tick count (TICK_MS resolution, no
                       epoch); others EINVAL
    exit_group   231
    set_robust_list 273  accepted and kept nowhere (no futexes)
    prlimit64    302   pid 0 or the caller's; RLIMIT_STACK is the
                       exec stack, RLIMIT_NOFILE 1024, the rest
                       infinite; a new limit is accepted and not
                       enforced
    getrandom    318   any length, in chunks; a xorshift stream
                       seeded from the time stamp counter, not a
                       cryptographic source

Everything else is ENOSYS. Files: the root is the initramfs the
boot loader placed in memory, the same archive the reference kernel
boots (user/initramfs.manifest), read-only here; init starts with
argv {its path} and the environment the reference kernel gives its
init, HOME=/ and TERM=linux; init's descriptors
0, 1 and 2 are /dev/console, the console's terminal
(devices/tty/tty.c: the serial port's input through the line
discipline with the reference kernel's default termios, ICANON,
ECHO, ICRNL, OPOST and ONLCR among them; ^C and ^\ signal the group
TIOCSPGRP named, none by default; VTIME is not kept); the device
nodes carry
Linux's numbers (/dev/null 1:3, /dev/zero 1:5, /dev/console 5:1,
/dev/tty 5:0). clone shares the descriptor table with CLONE_FILES
and the filesystem context with CLONE_FS and copies them otherwise;
exec closes the close-on-exec descriptors. Addresses: mmap hands out
addresses
downward and never reuses one, where Linux fills holes, so a
program that compares addresses across a munmap sees a difference;
a fault on a reserved page is SEGV_ACCERR as on Linux, on a hole
SEGV_MAPERR.

The user floating-point state (x87, SSE, MXCSR) is a process's own,
as on Linux: kept across every crossing and switch
(arch/x86_64/hal/fpu.h). XSAVE is not enabled, so the AVX state does
not exist to a program: CPUID reports OSXSAVE clear and an AVX
instruction is SIGILL. A binary built for the x86-64 baseline (SSE2)
runs; musl's own code is baseline.

Signals. A signal sent to a process is taken by a thread of it that
does not block it, when that thread next returns to user mode:
dropped if ignored, fatal to the process by default (ignored by
default for SIGCHLD, SIGURG and SIGWINCH), or delivered to its
handler on a frame laid out as Linux's rt_sigframe, with the
handler's mask and the signal itself blocked meanwhile and the old
mask restored by rt_sigreturn. A fault in user mode (SIGSEGV with
si_addr and SEGV_MAPERR or SEGV_ACCERR, SIGILL, SIGFPE, SIGBUS) goes
to the faulting thread's handler at once when there is one and it is
not blocked, and is fatal otherwise. A child's exit sends SIGCHLD to
a parent that handles it. A signal sent to one thread (tkill,
tgkill) is taken by that thread, before any of the group's. A
thread in wait4, nanosleep, clock_nanosleep or FUTEX_WAIT that does
not block the signal is woken and returns EINTR (vfork's and exec's
waits are not interruptible, as on Linux). Not yet: stop and
continue signals (every default that would stop is fatal), the
sender's si_pid and si_uid, queued real-time signals, syscall
restart.
