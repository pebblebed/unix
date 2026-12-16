/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/exec_stack.lean by `lake build exec_stack_gen`.
 * Do not edit. The Lean file holds the initial stack's layout, the
 * proofs that the counts and sizes are checked before any copy, that
 * no arithmetic wraps (no_wrap) and that every write lies inside the
 * stack's mapping with the vectors below the strings (put_within,
 * random_within, word_within, auxv_within, done_rsp), and the printer
 * that produced this text. The primitives are
 * proc/exec_stack_prims.h (proc/exec.c).
 */
#include <stdint.h>
#include "proc/exec_stack_prims.h"

uint64_t exec_stack_build(struct stack_build *sb, struct exec_buf *b, uint64_t argc, uint64_t envc);

uint64_t exec_stack_build(struct stack_build *sb, struct exec_buf *b, uint64_t argc, uint64_t envc)
{
    uint64_t ok;
    uint64_t n;
    uint64_t w;
    uint64_t r;
    uint64_t i;
    uint64_t page;
    uint64_t sp;
    uint64_t j;
    uint64_t slot;
    uint64_t rnd;
    uint64_t words;
    uint64_t at;
    r = 0;
    if (EXEC_ARGV_MAX < argc || EXEC_ARGV_MAX < envc) {
        r = ERR(E2BIG);
    } else {
        i = 0;
        ok = 1;
        while (i < EXEC_STACK_PAGES && ok == 1) {
            page = EXEC_STACK_BASE + i * PAGE_SIZE;
            ok = exec_stack_frame(sb, i, page);
            if (ok == 1) {
                i = i + 1;
            }
        }
        if (ok == 0) {
            r = ERR(ENOMEM);
        } else {
            sp = USER_STACK_TOP;
            i = 0;
            while (i < argc && r == 0) {
                n = exec_str_size(b, i);
                if (n == 0 || EXEC_ARG_STR_MAX < n || sp + EXEC_ARG_MAX - USER_STACK_TOP < n) {
                    r = ERR(E2BIG);
                } else {
                    sp = sp - n;
                    exec_stack_put(sb, sp, b, i, n);
                    exec_stack_note(sb, i, sp);
                }
                i = i + 1;
            }
            j = 0;
            while (j < envc && r == 0) {
                slot = EXEC_ARGV_MAX + j;
                n = exec_str_size(b, slot);
                if (n == 0 || EXEC_ARG_STR_MAX < n || sp + EXEC_ARG_MAX - USER_STACK_TOP < n) {
                    r = ERR(E2BIG);
                } else {
                    sp = sp - n;
                    exec_stack_put(sb, sp, b, slot, n);
                    exec_stack_note(sb, slot, sp);
                }
                j = j + 1;
            }
            if (r == 0) {
                sp = sp - 16;
                exec_stack_random(sb, sp);
                rnd = sp;
                words = argc + envc + EXEC_STACK_FIXED_WORDS;
                sp = sp - (sp) % (16);
                if ((words) % (2) != 0) {
                    sp = sp - 8;
                }
                sp = sp - words * 8;
                at = sp;
                exec_stack_word(sb, at, argc);
                at = at + 8;
                i = 0;
                while (i < argc) {
                    w = exec_stack_noted(sb, i);
                    exec_stack_word(sb, at, w);
                    at = at + 8;
                    i = i + 1;
                }
                exec_stack_word(sb, at, 0);
                at = at + 8;
                j = 0;
                while (j < envc) {
                    slot = EXEC_ARGV_MAX + j;
                    w = exec_stack_noted(sb, slot);
                    exec_stack_word(sb, at, w);
                    at = at + 8;
                    j = j + 1;
                }
                exec_stack_word(sb, at, 0);
                at = at + 8;
                exec_stack_auxv(sb, at, rnd);
                exec_stack_done(sb, sp);
            }
        }
    }
    return r;
}
