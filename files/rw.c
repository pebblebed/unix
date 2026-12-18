/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/rw.lean by `lake build rw_gen`. Do not edit.
 * The Lean file holds the chunk loops, the proof that every copy
 * lies inside the range the dispatcher checked (copy_within), and
 * the printer that produced this text. A read peeks the next chunk
 * of a piece, copies it out and commits the piece when it ends
 * (file_read_peek, file_read_commit; PLAN.md, p3); a read whose copy
 * out faults asks the file what of the open piece it keeps
 * (file_read_keep) and ends there. The primitives are
 * files/rw_prims.h (files/vfs.c) and, for staged writes,
 * files/vfs.h and the frame allocator; the dispatcher calls these
 * three with a checked range (syscall/dispatch.lean).
 */
#include <stdint.h>
#include "arch/x86_64/hal/uaccess_wrap_prims.h"
#include "files/vfs.h"
#include "files/rw_prims.h"
#include "syscall/syscall.h"
#include "memory_management/page_alloc/frame.h"
#include "files/pipe_prims.h"   /* PIPE_BUF */

uint64_t vfs_read_user(struct file *f, uint64_t p, uint64_t n);
uint64_t vfs_getdents_user(struct file *f, uint64_t p, uint64_t n);
uint64_t vfs_write_user(struct file *f, uint64_t p, uint64_t n);
uint64_t file_retry(uint64_t used, uint64_t progress, uint64_t miss);
uint64_t file_growth(uint64_t size, uint64_t off, uint64_t len, uint64_t append);

uint64_t vfs_read_user(struct file *f, uint64_t p, uint64_t n)
{
    uint64_t got;
    uint64_t end;
    uint64_t fin;
    uint64_t err;
    uint64_t left;
    uint64_t kept;
    uint64_t i;
    uint64_t done;
    uint64_t more;
    uint64_t ret;
    uint64_t k;
    file_read_begin(f);
    i = 0;
    done = 0;
    more = 1;
    ret = 0;
    while (i < n && more == 1) {
        k = n - i;
        if (SYS_WRITE_MAX < k) {
            k = SYS_WRITE_MAX;
        }
        got = file_read_peek(f, i - done, k, n - done, i == 0, &end, &fin, &err);
        if (err != 0) {
            more = 0;
            ret = err;
        } else {
            if (got != 0) {
                left = vfs_copy_out_chunk(p + i, got);
                if (left != 0) {
                    kept = file_read_keep(f, i - done, got, left);
                    done = done + kept;
                    more = 0;
                    ret = ERR(EFAULT);
                } else {
                    i = i + got;
                }
            }
            if (more == 1) {
                if (end != 0) {
                    file_read_commit(f, i - done);
                    done = i;
                }
                if (fin != 0 || got + end == 0) {
                    more = 0;
                }
            }
        }
    }
    if (ret == 0 || done != 0) {
        ret = done;
    }
    file_read_end(f);
    return ret;
}

uint64_t vfs_getdents_user(struct file *f, uint64_t p, uint64_t n)
{
    uint64_t got;
    uint64_t end;
    uint64_t fin;
    uint64_t err;
    uint64_t left;
    uint64_t kept;
    uint64_t i;
    uint64_t done;
    uint64_t more;
    uint64_t ret;
    uint64_t k;
    i = 0;
    done = 0;
    more = 1;
    ret = 0;
    while (i < n && more == 1) {
        k = n - i;
        if (SYS_WRITE_MAX < k) {
            k = SYS_WRITE_MAX;
        }
        got = file_getdents_chunk(f, k, &end, &fin, &err);
        if (err != 0) {
            more = 0;
            ret = err;
        } else {
            if (got != 0) {
                left = vfs_copy_out_chunk(p + i, got);
                if (left != 0) {
                    kept = file_getdents_keep(f, i - done, got, left);
                    done = done + kept;
                    more = 0;
                    ret = ERR(EFAULT);
                } else {
                    i = i + got;
                }
            }
            if (more == 1) {
                if (end != 0) {
                    done = i;
                }
                if (fin != 0 || got + end == 0) {
                    more = 0;
                }
            }
        }
    }
    if (ret == 0 || done != 0) {
        ret = done;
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
    file_write_begin(f, n);
    i = 0;
    more = 1;
    ret = 0;
    fr = FRAME_NONE;
    st = 0;
    if (SYS_WRITE_MAX < n) {
        st = file_stages_write(f);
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
                ret = file_write_fault(f, n - i, i, fr, k - left);
            } else {
                got = file_write_stage(f, fr, k, n, &err);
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
                ret = file_write_fault(f, n - i, i, fr, k - left);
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
    ret = file_write_end(f, n, ret);
    return ret;
}

uint64_t file_retry(uint64_t used, uint64_t progress, uint64_t miss)
{
    uint64_t retry;
    if (used < UACCESS_PREFAULT_RETRIES && progress == 0 && miss != 0) {
        retry = 1;
    } else {
        retry = 0;
    }
    return retry;
}

uint64_t file_growth(uint64_t size, uint64_t off, uint64_t len, uint64_t append)
{
    uint64_t r;
    if (len != 0 && (append != 0 || size < off || size - off < len)) {
        r = 1;
    } else {
        r = 0;
    }
    return r;
}
