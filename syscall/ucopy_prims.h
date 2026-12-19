/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted syscall/ucopy.c
 * (syscall/ucopy.lean names each by the text of its call): the
 * kernel side of each copy. The three buffers are the calling
 * thread's own, in its exec buffer (threads/thread.h, struct
 * exec_buf: one frame, allocated with the thread's group and mapped
 * while the thread lives), each at least the size ucopy.lean's
 * `cap` gives its site: the static asserts below. A thread with no
 * exec buffer (a kernel thread) calling a body that names one is a
 * panic, not a copy. random_fill_chunk writes n <= SYS_WRITE_MAX
 * bytes of the chunk buffer and is given no user address
 * (proc/sys.c). The copies themselves are the HAL's
 * (arch/x86_64/hal/user.h, uaccess_copy_in and uaccess_copy_out):
 * the range a body passes them is what ucopy.lean proves. */
#pragma once
#include <stdint.h>
#include <stddef.h>
#include "syscall/syscall.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "lib/panic.h"

_Static_assert(EXEC_BUF_SCRATCH >= SCRATCH_LEN, "the scratch area holds SCRATCH_LEN bytes");
_Static_assert(EXEC_BUF_CHUNK >= SYS_WRITE_MAX, "the chunk buffer holds SYS_WRITE_MAX bytes");
_Static_assert(EXEC_BUF_STR_MAX >= EXEC_STR_MAX, "the path buffer holds EXEC_STR_MAX bytes");

static inline struct exec_buf *ucopy_buf(void)
{
    struct exec_buf *b = thread_self()->exec;
    if (b == NULL)
        panic("ucopy: thread %lu has no exec buffer", thread_tid(thread_self()));
    return b;
}

static inline uint8_t *ucopy_scratch(void) { return ucopy_buf()->scratch; }
static inline uint8_t *ucopy_chunk(void) { return ucopy_buf()->chunk; }
static inline char *ucopy_path(void) { return ucopy_buf()->path; }

/* Only execve treats a null vector as an empty one. */
uint64_t ucopy_word_in(uint64_t *w, const void *src, uint64_t len);

void random_fill_chunk(uint64_t n);

/* The emitted bodies (ucopy.c). Each is called with a range inside
 * the user half: [p, p + n); eight bytes at p (copy_in_word) or four
 * (copy_out_word); max bytes at src (copy_in_str, dst a kernel buffer
 * of max bytes); EXEC_STR_MAX bytes at p (exec_path); FPSTATE_LEN
 * bytes at p (fpu_image_in, img a kernel buffer of that many). The
 * scratch and chunk copies, copy_out_word and fpu_image_in return
 * the bytes not copied; copy_in_word 0 or ERR(EFAULT); the string
 * copies 0, ERR(EFAULT), or ERR(E2BIG) with no NUL within the
 * bound. */
uint64_t copy_in_scratch(uint64_t p, uint64_t n);
uint64_t copy_out_scratch(uint64_t p, uint64_t n);
uint64_t vfs_copy_in_chunk(uint64_t p, uint64_t n);
uint64_t vfs_copy_out_chunk(uint64_t p, uint64_t n);
uint64_t copy_out_random(uint64_t p, uint64_t n);
uint64_t copy_in_word(uint64_t p, uint64_t *w);
uint64_t copy_out_word(uint64_t p, uint64_t st);
uint64_t copy_in_str(char *dst, uint64_t src, uint64_t max);
uint64_t exec_path(uint64_t p);
uint64_t fpu_image_in(uint8_t *img, uint64_t p);
