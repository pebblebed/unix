/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The system-call surface: numbers, bounds and the error convention,
 * as the dispatcher emitted from syscall/dispatch.lean spells them
 * (syscall/INVARIANTS.md). Numbers and errno values are Linux x86_64's,
 * since the binaries are Linux's. */
#pragma once
#include <stdint.h>

/* Numbers (Linux x86_64). */
#define SYS_write       1
#define SYS_getpid      39
#define SYS_clone       56
#define SYS_fork        57
#define SYS_vfork       58
#define SYS_execve      59
#define SYS_exit        60
#define SYS_wait4       61
#define SYS_kill        62
#define SYS_gettid      186
#define SYS_exit_group  231

/* The most bytes one write takes; the dispatcher refuses longer
 * requests with EFAULT rather than copying in pieces, until files
 * (item 13) give write a real sink. */
#define SYS_WRITE_MAX 256

/* execve's bounds: a path or an argument string is at most
 * EXEC_STR_MAX bytes with its NUL; argv and envp hold at most
 * EXEC_ARGV_MAX pointers each, the NUL pointer among them, so each
 * vector is read from EXEC_ARGV_BYTES of user memory at most. */
#define EXEC_STR_MAX    256
#define EXEC_ARGV_MAX   32
#define EXEC_ARGV_BYTES (8 * EXEC_ARGV_MAX)

/* clone flags (Linux). */
#define CLONE_VM        0x00000100
#define CLONE_FS        0x00000200
#define CLONE_FILES     0x00000400
#define CLONE_SIGHAND   0x00000800
#define CLONE_VFORK     0x00004000
#define CLONE_THREAD    0x00010000
#define CLONE_CSIGNAL   0x000000ff      /* the exit signal, SIGCHLD for fork */

/* wait4 options and the status word. */
#define WNOHANG         1
#define W_EXITCODE(code) (((code) & 0xff) << 8)
#define W_SIGNALED(sig)  ((sig) & 0x7f)

/* Signals the kernel delivers today: a fatal default and nothing
 * else (PLAN.md, item 11). */
#define SIGKILL 9
#define SIGTERM 15
#define SIGCHLD 17

/* errno values (Linux), and the return convention: an error is the
 * negated errno as an unsigned word, the top 4095 values. */
#define EPERM   1
#define ENOENT  2
#define ESRCH   3
#define EINTR   4
#define E2BIG   7
#define ENOEXEC 8
#define ECHILD  10
#define EAGAIN  11
#define ENOMEM  12
#define EFAULT  14
#define EINVAL  22
#define ENOSYS  38
#define ERR(e)    ((uint64_t)-(e))
#define ERR_FIRST ((uint64_t)-4095)
#define IS_ERR(v) ((v) >= ERR_FIRST)

/* The dispatcher (syscall/dispatch.c, emitted). Called by the HAL's
 * syscall entry in the calling thread's context, interrupts enabled,
 * with the user's rax, rdi, rsi, rdx, r10, r8; its result goes back in
 * rax. */
uint64_t syscall_dispatch(uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4);
