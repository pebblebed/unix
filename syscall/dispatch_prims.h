/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted syscall/dispatch.c
 * (syscall/dispatch.lean names each by the text of its call). The
 * seven that touch user memory do so through the HAL's user-access
 * sites (arch/x86_64/hal/user.c, user_entry.S), each under the
 * precondition the dispatcher proves at its call (dispatch.lean,
 * sites_checked): the range is inside the user half and bounded. Each
 * returns the bytes it could not copy, 0 when the range was mapped
 * and accessible. All run in thread context with no core lock held
 * (arch/INVARIANTS.md, "User memory access"). The others take no
 * pointer: proc/proc.c and proc/exec.c. */
#pragma once
#include <stdint.h>

/* write's sink: copy n bytes from [p, p + n) and print them.
 * Precondition: n <= SYS_WRITE_MAX and p + n <= USER_TOP. */
uint64_t sys_write_user(uint64_t p, uint64_t n);

/* execve: reset the thread's exec buffer; copy the path (at most
 * EXEC_STR_MAX bytes to its NUL; precondition p + EXEC_STR_MAX <=
 * USER_TOP); read one pointer of a vector (precondition: the word is
 * inside the user half); copy argument or environment string i (at
 * most EXEC_STR_MAX bytes; precondition w + EXEC_STR_MAX <= USER_TOP).
 * copy_in_word and the string copies report a fault as nonzero; a
 * string longer than EXEC_STR_MAX counts as a fault too. */
void exec_begin(void);
uint64_t exec_path(uint64_t p);
uint64_t copy_in_word(uint64_t q, uint64_t *w);
uint64_t exec_arg(uint64_t i, uint64_t w);
uint64_t exec_env(uint64_t i, uint64_t w);
/* Build the image named by the buffer's path with its argc arguments
 * and envc environment strings, replace the calling thread's space
 * and rewrite its frame to enter it; 0, or an error, with nothing
 * changed. exec_image_kernel is the kernel's own exec of init: the
 * buffer filled with the name alone, then the same. */
uint64_t sys_exec_image(uint64_t argc, uint64_t envc);
struct trap_frame;
uint64_t exec_image_kernel(const char *name, struct trap_frame *f);

/* wait4: wait for a child (pid, or -1 for any; WNOHANG in options),
 * returning its pid with its status in *st, or an error. The status is
 * copied out by copy_out_word (precondition: p != 0 and p + 4 <=
 * USER_TOP, four bytes written). */
uint64_t sys_wait4(uint64_t pid, uint64_t options, uint64_t rusage, uint64_t *st);
uint64_t copy_out_word(uint64_t p, uint64_t st);

/* The process primitives (proc/proc.c). exit and exit_group do not
 * return. */
void sys_exit(uint64_t status) __attribute__((noreturn));
void sys_exit_group(uint64_t status) __attribute__((noreturn));
uint64_t sys_getpid(void);
uint64_t sys_gettid(void);
uint64_t sys_clone(uint64_t flags, uint64_t stack, uint64_t ptid, uint64_t ctid, uint64_t tls);
uint64_t sys_fork(void);
uint64_t sys_vfork(void);
uint64_t sys_kill(uint64_t pid, uint64_t sig);
