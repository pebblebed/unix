/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted proc/exec_stack.c
 * (proc/exec_stack.lean names each by the text of its call), and the
 * constants the model holds as numbers, each checked here against
 * the C's. Every address, size and index these are given is the
 * emitted code's, proved inside its range:
 *
 *   exec_stack_frame    skip pages below the initial layout. Make
 *                       each other page writable and keep it as the
 *                       stack's i-th; 0 if it cannot be had. Called
 *                       with i below EXEC_STACK_PAGES and the page
 *                       that index names (frame_site).
 *   exec_str_size       the size of the string in a slot of the exec
 *                       buffer's pack, its terminator counted.
 *   exec_stack_put      copy the n bytes of that string to user
 *                       address sp of the stack. Called with the
 *                       bytes inside the stack and n at most
 *                       EXEC_STR_MAX (put_within).
 *   exec_stack_note, exec_stack_noted
 *                       keep, and give back, the address a slot's
 *                       string was put at. Called with a slot below
 *                       2 * EXEC_ARGV_MAX (arg_slot, env_slot).
 *   exec_stack_random   AT_RANDOM's sixteen bytes at sp
 *                       (random_within).
 *   exec_stack_word     one word of the vectors at `at`
 *                       (word_within).
 *   exec_stack_auxv     the auxiliary vector's seven pairs at `at`,
 *                       AT_RANDOM's value rnd (auxv_within).
 *   exec_stack_done     record rsp (done_rsp).
 */
#pragma once
#include <stdint.h>
#include "proc/exec_load_prims.h"
#include "threads/thread.h"

/* The stack being built: the load it belongs to, its frames, where
 * each string went, and rsp at the end. */
struct stack_build {
    struct load *L;
    struct frame *frames[EXEC_STACK_PAGES];
    uint64_t noted[2 * EXEC_ARGV_MAX];
    uint64_t lowest;  /* first byte of the initial vectors */
    uint64_t rsp;
};

#define EXEC_STACK_BASE (USER_STACK_TOP - EXEC_STACK_PAGES * PAGE_SIZE)
#define EXEC_AUXV_PAIRS        7
#define EXEC_AUXV_BYTES        (EXEC_AUXV_PAIRS * 16)
#define EXEC_STACK_FIXED_WORDS (3 + 2 * EXEC_AUXV_PAIRS)   /* argc, two terminators, the pairs */

/* The model's numbers are the C's. */
_Static_assert(EXEC_STACK_BASE >= USER_STACK_BASE, "layout fits stack VMA");
_Static_assert(USER_STACK_TOP == 140737488351232 && EXEC_STACK_BASE == 140737488285696,
               "exec_stack.lean: the stack's range");
_Static_assert(EXEC_STACK_PAGES == 16 && EXEC_ARGV_MAX == 32 && EXEC_STR_MAX == 256,
               "exec_stack.lean: the stack's pages and the limits");
_Static_assert(EXEC_STACK_FIXED_WORDS == 17 && EXEC_AUXV_BYTES == 112, "exec_stack.lean: the vectors");
_Static_assert(ERR(E2BIG) == 18446744073709551609u, "exec_stack.lean: the error");
_Static_assert(EXEC_BUF_SLOTS >= 2 * EXEC_ARGV_MAX, "exec_stack.lean: the pack's slots");

uint64_t exec_stack_frame(struct stack_build *sb, uint64_t i, uint64_t page);
uint64_t exec_str_size(struct exec_buf *b, uint64_t slot);
void exec_stack_put(struct stack_build *sb, uint64_t sp, struct exec_buf *b, uint64_t slot, uint64_t n);
void exec_stack_note(struct stack_build *sb, uint64_t slot, uint64_t sp);
uint64_t exec_stack_noted(struct stack_build *sb, uint64_t slot);
void exec_stack_random(struct stack_build *sb, uint64_t sp);
void exec_stack_word(struct stack_build *sb, uint64_t at, uint64_t w);
void exec_stack_auxv(struct stack_build *sb, uint64_t at, uint64_t rnd);
void exec_stack_done(struct stack_build *sb, uint64_t sp);

/* The emitted layout (exec_stack.c): 0 with sb->rsp recorded,
 * ERR(E2BIG) for a count or a string over its limit, checked before
 * any copy, or ERR(ENOMEM). */
uint64_t exec_stack_build(struct stack_build *sb, struct exec_buf *b, uint64_t argc, uint64_t envc);
