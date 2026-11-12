/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from syscall/ucopy.lean by `lake build ucopy_gen`. Do not
 * edit. The Lean file holds the bodies between a primitive's call
 * and the HAL's user copy, the proof that every copy they ask for
 * lies inside the range their arguments name and fits the kernel
 * buffer (copies_within), and the printer that produced this text.
 * Each copy is asked for in one shape: u and len assigned, then the
 * call with them. The buffers and the chunk's fill are
 * syscall/ucopy_prims.h, and a pipe write's stage frame
 * (files/rw.lean); the callers are the dispatcher
 * (syscall/dispatch.lean), the file layer's chunk loops
 * (files/rw.lean) and the glue syscall/INVARIANTS.md lists.
 */
#include <stdint.h>
#include "syscall/syscall.h"
#include "syscall/ucopy_prims.h"
#include "arch/x86_64/hal/user.h"
#include "lib/panic.h"
#include "memory_management/page_alloc/frame.h"
#include "files/pipe_prims.h"   /* PIPE_BUF */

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
uint64_t vfs_copy_in_stage(struct frame *fr, uint64_t p, uint64_t n);

uint64_t copy_in_scratch(uint64_t p, uint64_t n)
{
    uint64_t left;
    uint64_t u;
    uint64_t len;
    if (SCRATCH_LEN < n) {
        panic("copy_in_scratch: %lu bytes", n);
        left = n;
    } else {
        u = p;
        len = n;
        left = uaccess_copy_in(ucopy_scratch(), (const void *)u, len);
    }
    return left;
}

uint64_t copy_out_scratch(uint64_t p, uint64_t n)
{
    uint64_t left;
    uint64_t u;
    uint64_t len;
    if (SCRATCH_LEN < n) {
        panic("copy_out_scratch: %lu bytes", n);
        left = n;
    } else {
        u = p;
        len = n;
        left = uaccess_copy_out((void *)u, ucopy_scratch(), len);
    }
    return left;
}

uint64_t vfs_copy_in_chunk(uint64_t p, uint64_t n)
{
    uint64_t left;
    uint64_t u;
    uint64_t len;
    if (SYS_WRITE_MAX < n) {
        panic("vfs_copy_in_chunk: %lu bytes", n);
        left = n;
    } else {
        u = p;
        len = n;
        left = uaccess_copy_in(ucopy_chunk(), (const void *)u, len);
    }
    return left;
}

uint64_t vfs_copy_out_chunk(uint64_t p, uint64_t n)
{
    uint64_t left;
    uint64_t u;
    uint64_t len;
    if (SYS_WRITE_MAX < n) {
        panic("vfs_copy_out_chunk: %lu bytes", n);
        left = n;
    } else {
        u = p;
        len = n;
        left = uaccess_copy_out((void *)u, ucopy_chunk(), len);
    }
    return left;
}

uint64_t copy_out_random(uint64_t p, uint64_t n)
{
    uint64_t left;
    uint64_t u;
    uint64_t len;
    if (SYS_WRITE_MAX < n) {
        panic("copy_out_random: %lu bytes", n);
        left = n;
    } else {
        random_fill_chunk(n);
        u = p;
        len = n;
        left = uaccess_copy_out((void *)u, ucopy_chunk(), len);
    }
    return left;
}

uint64_t copy_in_word(uint64_t p, uint64_t *w)
{
    uint64_t left;
    uint64_t u;
    uint64_t len;
    uint64_t ret;
    u = p;
    len = 8;
    left = uaccess_copy_in(w, (const void *)u, len);
    ret = 0;
    if (left != 0) {
        ret = ERR(EFAULT);
    }
    return ret;
}

uint64_t copy_out_word(uint64_t p, uint64_t st)
{
    uint32_t word;
    uint64_t left;
    uint64_t u;
    uint64_t len;
    word = (uint32_t)st;
    u = p;
    len = 4;
    left = uaccess_copy_out((void *)u, &word, len);
    return left;
}

uint64_t copy_in_str(char *dst, uint64_t src, uint64_t max)
{
    uint64_t left;
    uint64_t c;
    uint64_t i;
    uint64_t more;
    uint64_t ret;
    uint64_t u;
    uint64_t len;
    i = 0;
    more = 1;
    ret = ERR(E2BIG);
    while (i < max && more == 1) {
        u = src + i;
        len = 1;
        left = uaccess_copy_in(&dst[i], (const void *)u, len);
        if (left != 0) {
            ret = ERR(EFAULT);
            more = 0;
        } else {
            c = (uint8_t)dst[i];
            if (c == 0) {
                ret = 0;
                more = 0;
            } else {
                i = i + 1;
            }
        }
    }
    return ret;
}

uint64_t exec_path(uint64_t p)
{
    uint64_t left;
    uint64_t c;
    uint64_t src;
    uint64_t max;
    uint64_t i;
    uint64_t more;
    uint64_t ret;
    uint64_t u;
    uint64_t len;
    src = p;
    max = EXEC_STR_MAX;
    i = 0;
    more = 1;
    ret = ERR(E2BIG);
    while (i < max && more == 1) {
        u = src + i;
        len = 1;
        left = uaccess_copy_in(&ucopy_path()[i], (const void *)u, len);
        if (left != 0) {
            ret = ERR(EFAULT);
            more = 0;
        } else {
            c = (uint8_t)ucopy_path()[i];
            if (c == 0) {
                ret = 0;
                more = 0;
            } else {
                i = i + 1;
            }
        }
    }
    return ret;
}

uint64_t fpu_image_in(uint8_t *img, uint64_t p)
{
    uint64_t left;
    uint64_t u;
    uint64_t len;
    u = p;
    len = FPSTATE_LEN;
    left = uaccess_copy_in(img, (const void *)u, len);
    return left;
}

uint64_t vfs_copy_in_stage(struct frame *fr, uint64_t p, uint64_t n)
{
    uint64_t left;
    uint64_t u;
    uint64_t len;
    if (PIPE_BUF < n) {
        panic("vfs_copy_in_stage: %lu bytes", n);
        left = n;
    } else {
        u = p;
        len = n;
        left = uaccess_copy_in(frame_virt(fr), (const void *)u, len);
    }
    return left;
}
