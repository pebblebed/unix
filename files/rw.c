/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/rw.lean by `lake build rw_gen`. Do not edit.
 * The Lean file holds the chunk loops, the proof that every copy
 * lies inside the range the dispatcher checked (copy_within), and
 * the printer that produced this text. A read whose copy out
 * faults asks the file what of the chunk it keeps
 * (file_read_keep) and ends there. The primitives are
 * files/rw_prims.h (files/vfs.c) and, for a pipe write's stage,
 * files/vfs.h and the frame allocator; the dispatcher calls these
 * three with a checked range (syscall/dispatch.lean).
 */
#include <stdint.h>
#include "files/vfs.h"
#include "files/rw_prims.h"
#include "syscall/syscall.h"
#include "memory_management/page_alloc/frame.h"
#include "files/pipe_prims.h"   /* PIPE_BUF */

uint64_t vfs_read_user(struct file *f, uint64_t p, uint64_t n);
uint64_t vfs_getdents_user(struct file *f, uint64_t p, uint64_t n);
uint64_t vfs_write_user(struct file *f, uint64_t p, uint64_t n);

uint64_t vfs_read_user(struct file *f, uint64_t p, uint64_t n)
{
    uint64_t got;
    uint64_t err;
    uint64_t left;
    uint64_t kept;
    uint64_t i;
    uint64_t more;
    uint64_t ret;
    uint64_t k;
    i = 0;
    more = 1;
    ret = 0;
    while (i < n && more == 1) {
        k = n - i;
        if (SYS_WRITE_MAX < k) {
            k = SYS_WRITE_MAX;
        }
        got = file_read_chunk(f, k, &err);
        if (err != 0) {
            more = 0;
            ret = err;
        } else {
            if (got == 0) {
                more = 0;
            } else {
                left = vfs_copy_out_chunk(p + i, got);
                if (left != 0) {
                    kept = file_read_keep(f, got, left);
                    i = i + kept;
                    more = 0;
                    ret = ERR(EFAULT);
                } else {
                    i = i + got;
                    if (got < k) {
                        more = 0;
                    }
                }
            }
        }
    }
    if (ret == 0 || i != 0) {
        ret = i;
    }
    return ret;
}

uint64_t vfs_getdents_user(struct file *f, uint64_t p, uint64_t n)
{
    uint64_t got;
    uint64_t err;
    uint64_t left;
    uint64_t kept;
    uint64_t i;
    uint64_t more;
    uint64_t ret;
    uint64_t k;
    i = 0;
    more = 1;
    ret = 0;
    while (i < n && more == 1) {
        k = n - i;
        if (SYS_WRITE_MAX < k) {
            k = SYS_WRITE_MAX;
        }
        got = file_getdents_chunk(f, k, &err);
        if (err != 0) {
            more = 0;
            ret = err;
        } else {
            if (got == 0) {
                more = 0;
            } else {
                left = vfs_copy_out_chunk(p + i, got);
                if (left != 0) {
                    kept = file_getdents_keep(f, got, left);
                    i = i + kept;
                    more = 0;
                    ret = ERR(EFAULT);
                } else {
                    i = i + got;
                    if (got < k) {
                        more = 0;
                    }
                }
            }
        }
    }
    if (ret == 0 || i != 0) {
        ret = i;
    }
    return ret;
}

uint64_t vfs_write_user(struct file *f, uint64_t p, uint64_t n)
{
    uint64_t got;
    uint64_t err;
    uint64_t left;
    uint64_t i;
    uint64_t more;
    uint64_t ret;
    struct frame *fr;
    uint64_t st;
    uint64_t k;
    i = 0;
    more = 1;
    ret = 0;
    fr = FRAME_NONE;
    st = 0;
    if (SYS_WRITE_MAX < n) {
        st = file_is_pipe(f);
    }
    if (st != 0) {
        fr = frame_alloc(FRAME_OWNER_STAGE);
        if (fr == FRAME_NONE) {
            more = 0;
            ret = ERR(ENOMEM);
        }
    }
    while (i < n && more == 1) {
        if (st != 0) {
            k = n - i;
            if (PIPE_BUF < k) {
                k = PIPE_BUF;
            }
            left = vfs_copy_in_stage(fr, p + i, k);
            if (left != 0) {
                more = 0;
                ret = ERR(EFAULT);
            } else {
                got = file_write_stage(f, fr, k, &err);
                if (err != 0) {
                    more = 0;
                    ret = err;
                } else {
                    i = i + got;
                    if (got < k) {
                        more = 0;
                    }
                }
            }
        } else {
            k = n - i;
            if (SYS_WRITE_MAX < k) {
                k = SYS_WRITE_MAX;
            }
            left = vfs_copy_in_chunk(p + i, k);
            if (left != 0) {
                more = 0;
                ret = ERR(EFAULT);
            } else {
                got = file_write_chunk(f, k, &err);
                if (err != 0) {
                    more = 0;
                    ret = err;
                } else {
                    i = i + got;
                    if (got < k) {
                        more = 0;
                    }
                }
            }
        }
    }
    if (fr != FRAME_NONE) {
        frame_free(fr);
    }
    if (ret == 0 || i != 0) {
        ret = i;
    }
    return ret;
}
