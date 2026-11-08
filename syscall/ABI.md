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

    write          1   descriptors 0 to 2 are the console (until
                       item 13), any other is EBADF; any length,
                       in chunks; a fault after some bytes returns
                       the count
    mmap           9   anonymous and private only (a file is EBADF,
                       no file being open yet); the hint is ignored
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
    ioctl         16   ENOTTY on descriptors 0 to 2 (the console is
                       not a tty yet), EBADF on any other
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
    execve        59   paths name images embedded in the kernel (the
                       directory is dropped; ENOENT otherwise); at
                       most EXEC_ARGV_MAX pointers per vector,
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
    uname         63   Linux, pebblebed, 6.12.0-pebblebed, x86_64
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

Everything else is ENOSYS. Addresses: mmap hands out addresses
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
