/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The system-call surface: numbers, bounds and the error convention,
 * as the dispatcher emitted from syscall/dispatch.lean spells them
 * (syscall/INVARIANTS.md). Numbers and errno values are Linux x86_64's,
 * since the binaries are Linux's. */
#pragma once
#include <stdint.h>

/* Numbers (Linux x86_64, syscall/ABI.md). */
#define SYS_read            0
#define SYS_poll            7
#define SYS_select          23
#define SYS_pselect6        270
#define SYS_ppoll           271
#define SYS_write           1
#define SYS_open            2
#define SYS_close           3
#define SYS_stat            4
#define SYS_fstat           5
#define SYS_lstat           6
#define SYS_lseek           8
#define SYS_readv           19
#define SYS_access          21
#define SYS_pipe            22
#define SYS_dup             32
#define SYS_dup2            33
#define SYS_fcntl           72
#define SYS_flock           73
#define SYS_getcwd          79
#define SYS_readlink        89
#define SYS_fchdir          81
#define SYS_chroot          161
#define SYS_pivot_root      155
#define SYS_mknod           133
#define SYS_mknodat         259
#define SYS_chdir           80
#define SYS_getdents64      217
#define SYS_openat          257
#define SYS_newfstatat      262
#define SYS_statx           332
#define SYS_fadvise64       221
#define SYS_sync_file_range 277
#define SYS_copy_file_range 326
#define SYS_clone3          435
#define SYS_readlinkat      267
#define SYS_faccessat       269
#define SYS_faccessat2      439
#define SYS_dup3            292
#define SYS_epoll_wait      232
#define SYS_epoll_ctl       233
#define SYS_epoll_pwait     281
#define SYS_eventfd2        290
#define SYS_epoll_create1   291
#define SYS_pipe2           293
#define SYS_mmap            9
#define SYS_mprotect        10
#define SYS_futex           202
#define SYS_tkill           200
#define SYS_tgkill          234
#define SYS_clock_nanosleep 230
#define TIMER_ABSTIME       1
#define SYS_munmap          11
#define SYS_brk             12
#define SYS_rt_sigaction    13
#define SYS_rt_sigprocmask  14
#define SYS_rt_sigreturn    15
#define SYS_ioctl           16
#define SYS_sched_getaffinity 204
#define SYS_writev          20
#define SYS_sched_yield     24
#define SYS_mremap          25
#define SYS_msync           26
#define SYS_madvise         28
#define SYS_getitimer       36
#define SYS_setitimer       38
#define SYS_nanosleep       35
#define SYS_getpid          39
#define SYS_socket          41
#define SYS_connect         42
#define SYS_clone           56
#define SYS_fork            57
#define SYS_vfork           58
#define SYS_execve          59
#define SYS_exit            60
#define SYS_wait4           61
#define SYS_kill            62
#define SYS_getrusage       98
#define SYS_sysinfo         99
#define SYS_uname           63
#define SYS_setuid          105
#define SYS_setgid          106
#define SYS_setreuid        113
#define SYS_setregid        114
#define SYS_setresuid       117
#define SYS_setresgid       119
#define SYS_getresuid       118
#define SYS_getresgid       120
#define SYS_getgroups       115
#define SYS_setgroups       116
#define SYS_getuid          102
#define SYS_getgid          104
#define SYS_geteuid         107
#define SYS_getegid         108
#define SYS_getppid         110
#define SYS_pause           34
#define SYS_setpgid         109
#define SYS_getpgrp         111
#define SYS_setsid          112
#define SYS_getpgid         121
#define SYS_getsid          124
#define SYS_rt_sigsuspend   130
#define SYS_sigaltstack     131
#define SYS_prctl           157
#define SYS_arch_prctl      158
#define SYS_gettid          186
#define SYS_set_tid_address 218
#define SYS_gettimeofday    96
#define SYS_time            201
#define SYS_clock_gettime   228
#define SYS_exit_group      231
#define SYS_set_robust_list 273
#define SYS_prlimit64       302
#define SYS_getrandom       318
#define SYS_statfs          137
#define SYS_fstatfs         138
#define SYS_mount           165
#define SYS_umount2         166
#define SYS_unlink          87
#define SYS_mkdir           83
#define SYS_rmdir           84
#define SYS_creat           85
#define SYS_mkdirat         258
#define SYS_rename          82
#define SYS_renameat        264
#define SYS_renameat2       316
#define SYS_link            86       /* the links (files/calls.c, PLAN.md w2f) */
#define SYS_symlink         88
#define SYS_linkat          265
#define SYS_symlinkat       266
#define SYS_unlinkat        263
#define SYS_sendto          44       /* the socket calls (files/sock.h, files/sockcall.c) */
#define SYS_recvfrom        45
#define SYS_sendmsg         46
#define SYS_recvmsg         47
#define SYS_shutdown        48
#define SYS_accept          43       /* the listeners (n2f.2) */
#define SYS_listen          50
#define SYS_accept4         288
#define SYS_bind            49       /* the names (n2c) */
#define SYS_getsockname     51
#define SYS_getpeername     52
#define SYS_socketpair      53
#define SYS_setsockopt      54
#define SYS_getsockopt      55
#define SYS_pread64         17
#define SYS_pwrite64        18
#define SYS_fsync           74
#define SYS_fdatasync       75
#define SYS_truncate        76
#define SYS_ftruncate       77
#define SYS_chmod           90
#define SYS_fchmod          91
#define SYS_chown           92
#define SYS_fchown          93
#define SYS_lchown          94
#define SYS_umask           95
#define SYS_fchownat        260
#define SYS_fchmodat        268
#define SYS_utimensat       280

/* mount(2)'s flags (files/mountcall.c): MS_MGC_VAL, the old magic in
 * the top 16 bits, is taken off. MS_REMOUNT asks for a remount: taken
 * for a tmpfs's (files/tmpfs.c's tmpfs_remount, PEB-1109), EINVAL for
 * any other mount's; a bind, a move, a change of propagation and
 * MS_NOUSER, with no remount beside them, are refused here (EINVAL)
 * (files/mountcall.c). The rest are taken; those below them are kept
 * as statfs's f_flags of the mount (files/mountcall.c,
 * mount_stflags), the others ignored. umount2(2)'s flags: any other
 * bit is EINVAL. */
#define MS_RDONLY        1
#define MS_NOSUID        2
#define MS_NODEV         4
#define MS_NOEXEC        8
#define MS_SYNCHRONOUS   16
#define MS_MANDLOCK      64
#define MS_NOSYMFOLLOW   256
#define MS_NOATIME       1024
#define MS_NODIRATIME    2048
#define MS_STRICTATIME   (1u << 24)
#define MS_MGC_MSK       0xffff0000u
#define MS_MGC_VAL       0xc0ed0000u
#define MS_REMOUNT       32
#define MS_BIND          4096
#define MS_MOVE          8192
#define MS_UNBINDABLE    (1u << 17)
#define MS_PRIVATE       (1u << 18)
#define MS_SLAVE         (1u << 19)
#define MS_SHARED        (1u << 20)
#define MS_NOUSER        (1u << 31)
#define MNT_FORCE        1
#define MNT_DETACH       2
#define MNT_EXPIRE       4
#define UMOUNT_NOFOLLOW  8

/* The most bytes one copy of a write or a getrandom moves: a longer
 * range goes in chunks of this size through the same site. */
#define SYS_WRITE_MAX 256

/* getrandom's flags (an unsigned int: the register's low 32 bits):
 * GRND_NONBLOCK 1, GRND_RANDOM 2, GRND_INSECURE 4; those taken are
 * below GRND_FLAGS_END, RANDOM with INSECURE (6) being EINVAL as on
 * the reference kernel (syscall/dispatch.lean, grndOk). */
#define GRND_FLAGS_WORD (1ull << 32)
#define GRND_FLAGS_END  6

/* Files (files/vfs.h, files/calls.c): open's flags, fcntl's
 * commands, lseek's whence, access's modes, the at-calls' sentinel
 * and flags, and struct stat's size, all Linux x86_64's. */
#define O_ACCMODE    03
#define O_RDONLY     00
#define O_WRONLY     01
#define O_RDWR       02
#define O_CREAT      0100
#define O_EXCL       0200
#define O_NOCTTY     0400
#define O_TRUNC      01000
#define O_APPEND     02000
#define O_NONBLOCK   04000
#define O_DIRECTORY  0200000
#define O_NOFOLLOW   0400000
#define O_NOATIME    01000000
#define O_CLOEXEC    02000000
#define O_PATH       010000000
#define FIONBIO      0x5421
#define F_DUPFD         0
#define F_GETFD         1
#define F_SETFD         2
#define F_GETFL         3
#define F_SETFL         4
#define F_GETLK         5
#define F_SETLK         6
#define F_SETLKW        7
#define F_RDLCK         0
#define F_WRLCK         1
#define F_UNLCK         2
#define FLOCK_LEN       32
#define LOCK_SH         1
#define LOCK_EX         2
#define LOCK_NB         4
#define LOCK_UN         8
#define F_DUPFD_CLOEXEC 1030
#define FD_CLOEXEC      1
#define SEEK_SET  0
#define SEEK_CUR  1
#define SEEK_END  2
#define F_OK  0
#define X_OK  1
#define W_OK  2
#define R_OK  4
#define STAT_LEN  144                     /* struct stat (files/vfs.h, struct kstat) */
#define STATFS_LEN 120                    /* struct statfs (files/vfs.h, struct kstatfs) */
#define POLLIN   0x001                    /* poll's events (files/calls.c) */
#define POLLPRI  0x002
#define POLLOUT  0x004
#define POLLERR  0x008
#define POLLHUP  0x010
#define POLLNVAL 0x020
#define EPOLLIN      0x001                /* epoll's events: poll's, and */
#define EPOLLOUT     0x004
#define EPOLLERR     0x008
#define EPOLLHUP     0x010
#define EPOLLRDHUP   0x2000               /* POLLRDHUP: a local socket whose peer wrote its last */
#define EPOLLEXCLUSIVE (1u << 28)         /* refused: EINVAL */
#define EPOLLWAKEUP  (1u << 29)           /* taken and ignored, as Linux does without the capability */
#define EPOLLONESHOT (1u << 30)           /* refused: EINVAL */
#define EPOLLET      (1u << 31)
#define EPOLL_CTL_ADD 1
#define EPOLL_CTL_DEL 2
#define EPOLL_CTL_MOD 3
#define EPOLL_CLOEXEC O_CLOEXEC
#define SOCKADDR_IN_LEN 16                /* struct sockaddr_in: connect's address (files/sock_glue.c) */
#define SOCK_NAME_MAX 128                 /* the most bytes of an address bind, sendto and sendmsg copy in and
                                             recvfrom, recvmsg, getsockname and getpeername copy out: a
                                             struct sockaddr_storage (files/sock.h, files/sockcall.c) */
#define SOCK_DEVNAME_MAX 15               /* the most bytes of SO_BINDTODEVICE's name copied in: IFNAMSIZ - 1 */
#define SOL_SOCKET    1                   /* setsockopt's level and SO_BINDTODEVICE, the option whose value */
#define SO_BINDTODEVICE 25                /* is a name (syscall/dispatch.lean, setsockoptDev) */
#define EPOLL_EVENT_LEN 12                /* struct epoll_event, packed: uint32 events, uint64 data */
#define EPOLL_WATCH_MAX 64                /* an epoll's registrations: one frame of slots (files/epoll_prims.h) */
#define EPOLL_MAXEVENTS (0x7fffffff / 16) /* Linux's EP_MAX_EVENTS: INT_MAX over its unpacked event */
#define POLL_MAX_FDS 1024                 /* a poll's pollfds: RLIMIT_NOFILE, FD_MAX (files/fd.h) */
#define RENAME_NOREPLACE    1u
#define AT_FDCWD            ((uint64_t)-100)   /* the at-calls' "relative to the cwd" */
#define AT_SYMLINK_NOFOLLOW 0x100
#define AT_EACCESS          0x200
#define AT_REMOVEDIR        0x200
#define AT_SYMLINK_FOLLOW   0x400
#define AT_NO_AUTOMOUNT     0x800
#define AT_EMPTY_PATH       0x1000

/* writev's bound: at most WRITEV_IOV_MAX iovecs of 16 bytes, read
 * from WRITEV_IOV_BYTES of user memory at most; more is EINVAL. */
#define WRITEV_IOV_MAX   16
#define WRITEV_IOV_BYTES (16 * WRITEV_IOV_MAX)
/* A gathered writev (a record file's, syscall/dispatch.lean's
 * `gather`): its iovecs together carry at most the device's message
 * size (file_ops.msg_max, files/vfs.h), which is at most
 * RECORD_MSG_MAX: an IPv4 UDP payload. /dev/fuse's limit is
 * FUSE_REPLY_MAX and /dev/net0's NET_FRAME_MAX. More is the device's own
 * refusal (file_ops.msg_toolong). */
#define RECORD_MSG_MAX   65507

/* The structures copied whole through the thread's scratch area
 * (proc/sys.c): struct utsname (six fields of 65), struct timespec,
 * the kernel's sigset_t, struct kernel_sigaction, struct rlimit64. */
#define UTS_FIELD     65
#define UTS_LEN       (6 * UTS_FIELD)
#define ITIMER_LEN    32
#define SYSINFO_LEN   112
#define TIMESPEC_LEN  16
#define UTIMENS_LEN   32                  /* utimensat's two timespecs, atime then mtime */
#define SIGSET_LEN    8
#define SIGACTION_LEN 32
#define RLIMIT_LEN    16
#define STACK_T_LEN   24                  /* a stack_t (sigaltstack) */
#define SIGFRAME_UC_LEN 304               /* the struct ucontext of a signal frame (rt_sigreturn) */
#define FPSTATE_LEN   512                 /* the FXSAVE image a signal frame points to */
#define CPUMASK_LEN   32                  /* a CPU mask: the reference kernel's cpumask_size(), NR_CPUS 256 */
#define MSGHDR_LEN    56                  /* a struct msghdr (sendmsg, recvmsg) */
#define RUSAGE_LEN    144                 /* a struct rusage: two timevals, fourteen longs (wait4, getrusage) */
#define SCRATCH_LEN   512                 /* holds any of them */

/* getrusage's who (proc/proc.c, sys_getrusage). */
#define RUSAGE_SELF     0
#define RUSAGE_CHILDREN ((uint64_t)-1)
#define RUSAGE_THREAD   1

/* arch_prctl codes. */
#define ARCH_SET_GS 0x1001
#define ARCH_SET_FS 0x1002
#define ARCH_GET_FS 0x1003
#define ARCH_GET_GS 0x1004

/* mmap and mprotect: the protections, the flags the kernel accepts. */
#define PROT_NONE      0
#define PROT_READ      1
#define PROT_WRITE     2
#define PROT_EXEC      4
#define MAP_SHARED     0x01
#define MAP_PRIVATE    0x02
#define MAP_FIXED      0x10
#define MAP_NORESERVE  0x4000   /* no refusal for size: sys_mmap's overcommit rule (syscall/ABI.md) */
#define MAP_ANONYMOUS  0x20
#define MAP_FAILED_ERR ERR(ENOMEM)

/* mremap flags (Linux x86_64). */
#define MREMAP_MAYMOVE   1
#define MREMAP_FIXED     2
#define MREMAP_DONTUNMAP 4

/* madvise: advice taken as a no-op. */
#define MADV_NORMAL     0
#define MADV_DONTNEED   4
#define MADV_FREE       8

/* Futex keys and clocks are described in syscall/ABI.md. */
#define FUTEX_WAIT            0
#define FUTEX_WAKE            1
#define FUTEX_REQUEUE         3
#define FUTEX_CMP_REQUEUE     4
#define FUTEX_WAIT_BITSET     9
#define FUTEX_WAKE_BITSET     10
#define FUTEX_BITSET_MATCH_ANY 0xffffffffu
#define FUTEX_PRIVATE_FLAG    128
#define FUTEX_CLOCK_REALTIME  256
#define FUTEX_CMD_MASK        (~(FUTEX_PRIVATE_FLAG | FUTEX_CLOCK_REALTIME))
#define FUTEX_BATCH           64        /* wakes or moves under one hold of the lock */

/* clock_gettime's clocks. */
#define CLOCK_REALTIME  0
#define CLOCK_MONOTONIC 1
#define CLOCK_BOOTTIME  7

/* prlimit64's resources and the infinite limit. */
#define RLIMIT_STACK    3
#define RLIMIT_NOFILE   7
#define RLIMIT_AS       9
#define RLIM_NLIMITS    16
#define RLIM_INFINITY   (~(uint64_t)0)

/* Signals: the numbers, the two special dispositions, rt_sigaction's
 * flags the kernel reads, and the set size. */
#define NSIG     64
#define SIG_DFL  0
#define SIG_IGN  1
#define SIG_BLOCK   0
#define SIG_UNBLOCK 1
#define SIG_SETMASK 2
#define SA_SIGINFO   0x00000004
#define SA_RESTORER  0x04000000
#define SA_ONSTACK   0x08000000
#define SA_RESTART   0x10000000
#define SA_NODEFER   0x40000000
#define SA_RESETHAND 0x80000000
#define SS_ONSTACK   1
#define SS_DISABLE   2
#define MINSIGSTKSZ  2048
#define SI_USER      0
#define SEGV_MAPERR  1
#define SEGV_ACCERR  2
#define BUS_ADRERR   2

/* execve's bounds: path and argument limits include the NUL.
 * EXEC_ARG_MAX counts both sets of strings together. argv and envp hold at most
 * EXEC_ARGV_MAX pointers each, the NUL pointer among them, so each
 * vector is read from EXEC_ARGV_BYTES of user memory at most. */
#define EXEC_STR_MAX    256
#define EXEC_ARG_STR_MAX 4096
#define EXEC_ARG_MAX     131072
#define EXEC_ARGV_MAX    512
#define EXEC_ARGV_BYTES (8 * EXEC_ARGV_MAX)

/* clone flags (Linux). */
#define CLONE_VM        0x00000100
#define CLONE_FS        0x00000200
#define CLONE_FILES     0x00000400
#define CLONE_SIGHAND   0x00000800
#define CLONE_VFORK     0x00004000
#define CLONE_THREAD    0x00010000
#define CLONE_SETTLS    0x00080000
#define CLONE_PARENT_SETTID  0x00100000
#define CLONE_CHILD_CLEARTID 0x00200000
#define CLONE_CHILD_SETTID   0x01000000
#define CLONE_SYSVSEM       0x00040000
#define CLONE_CLEAR_SIGHAND 0x100000000ULL
#define CLONE_CSIGNAL   0x000000ff      /* the exit signal, SIGCHLD for fork */

/* wait4 options and the status word: exited, killed by a signal,
 * stopped by one (WUNTRACED reports it), continued (WCONTINUED). The
 * three top bits are Linux's thread-selection flags, accepted and
 * ignored (every child is a thread group here). */
#define WNOHANG         1
#define WUNTRACED       2
#define WCONTINUED      8
#define WAIT_IGNORED    0xe0000000      /* __WNOTHREAD | __WALL | __WCLONE */
#define W_EXITCODE(code) (((code) & 0xff) << 8)
#define W_SIGNALED(sig)  ((sig) & 0x7f)
#define W_STOPPED(sig)   ((((sig) & 0xff) << 8) | 0x7f)
#define W_CONTINUED      0xffff

/* Signals the kernel delivers today: a fatal default and SIG_IGN,
 * handlers stored and not yet called (PLAN.md, item 12). */
#define SIGHUP  1
#define SIGINT  2
#define SIGQUIT 3
#define SIGILL  4
#define SIGABRT 6
#define SIGBUS  7
#define SIGFPE  8
#define SIGKILL 9
#define SIGUSR1 10
#define SIGSEGV 11
#define SIGPIPE 13
#define SIGALRM 14
#define SIGTERM 15
#define SIGCHLD 17
#define SIGCONT 18
#define SIGSTOP 19
#define SIGTSTP 20
#define SIGTTIN 21
#define SIGTTOU 22
#define SIGURG  23
#define SIGWINCH 28

/* errno values (Linux), and the return convention: an error is the
 * negated errno as an unsigned word, the top 4095 values. */
#define EPERM   1
#define ENOENT  2
#define ESRCH   3
#define EIO     5
#define EINTR   4
#define E2BIG   7
#define ENOEXEC 8
#define ENXIO   6
#define EBADF   9
#define ECHILD  10
#define EAGAIN  11
#define ENOMEM  12
#define EACCES  13
#define EFAULT  14
#define EBUSY   16
#define EEXIST  17
#define EXDEV   18                        /* a link across two mounts (files/calls.c, PLAN.md w2f) */
#define ENODEV  19
#define ENFILE  23                        /* a FUSE mount with FUSE_NODES_MAX vnodes held (files/fuse_fs.h) */
#define ENOTDIR 20
#define EISDIR  21
#define EINVAL  22
#define EMFILE  24
#define ENOTTY  25
#define ETXTBSY 26
#define ESPIPE  29
#define EROFS   30
#define EPIPE   32
#define ERANGE  34
#define EDEADLK 35
#define ENAMETOOLONG 36
#define ENOLCK  37
#define ENOSYS  38
#define ENOTEMPTY 39
#define ENOSPC  28
#define EFBIG   27
#define ELOOP   40
#define EMSGSIZE 90
#define ECONNREFUSED 111                  /* a FUSE mount whose daemon answered INIT wrongly (files/fuse_mount.c) */
#define EPROTO  71
#define EOVERFLOW 75
#define ENOTSOCK 88
#define ENOPROTOOPT 92
#define EPROTOTYPE 91
#define EPROTONOSUPPORT 93
#define ESOCKTNOSUPPORT 94
#define EOPNOTSUPP 95
#define EAFNOSUPPORT 97
#define EADDRINUSE 98                     /* a local socket's name is another's (files/unixname.c) */
#define EALREADY 114
#define ECONNRESET 104
#define ENOBUFS 105
#define EISCONN 106
#define EINPROGRESS 115
#define ENOTCONN 107                      /* a FUSE mount whose connection has ended (files/fuse.h) */
#define ETOOMANYREFS 109                  /* a local socket as SCM_RIGHTS payload (syscall/ABI.md) */
#define ETIMEDOUT 110
/* Two results a primitive may return that never reach ring 3: the
 * call was interrupted by a signal and is restarted, or returns
 * EINTR, as the handler's SA_RESTART says (ERESTARTSYS), or is
 * restarted unless a handler runs (ERESTARTNOHAND: pause,
 * rt_sigsuspend, poll). proc/signal.c converts them at the return
 * to ring 3 (syscall/ABI.md, "Signals"). */
#define ERESTARTSYS    512
#define ERESTARTNOHAND 514
#define ERR(e)    ((uint64_t)-(e))
#define ERR_FIRST ((uint64_t)-4095)
#define IS_ERR(v) ((v) >= ERR_FIRST)

/* An int argument is its register's low 32 bits, as Linux's
 * SYSCALL_DEFINE casts it: the dispatcher takes it modulo
 * INT_ARG_SPAN, and it is 0 or less when that is 0 or above
 * INT_ARG_MAX (readlinkat's size). */
#define INT_ARG_SPAN 0x100000000ULL
#define INT_ARG_MAX  0x7fffffffULL

/* faccessat2 checks both int arguments before copying the path. */
uint64_t faccessat2_args_ok(uint64_t mode, uint64_t flags);

/* Advisory locks. Record commands use thread scratch. */
uint64_t sys_flock(uint32_t fd, uint64_t op);
uint64_t sys_fcntl_lock(uint32_t fd, uint64_t cmd);

/* The dispatcher (syscall/dispatch.c, emitted). Called by the HAL's
 * syscall entry in the calling thread's context, interrupts enabled,
 * with the user's rax, rdi, rsi, rdx, r10, r8, r9; its result goes
 * back in rax. */
uint64_t syscall_dispatch(uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4,
                          uint64_t a5);
