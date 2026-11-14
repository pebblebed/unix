/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pipe2call.lean by `lake build pipe2call_gen`. Do
 * not edit. The Lean file holds sys_pipe2 (the table, the flags, the
 * two files made, two descriptors reserved) and the two ends of it
 * the dispatcher calls after copying the two numbers out,
 * sys_pipe2_commit (each file committed to its reserved slot) and
 * sys_pipe2_abort (the copy faulted: the slots given back, the files
 * put, EFAULT); the proof of the result on each way out, that each
 * slot reserved is committed or given back and each file made
 * committed or put, exactly once, and that nothing is committed
 * unless the copy succeeded; and the printer that produced this
 * text. The primitives are files/fdtab_prims.h and
 * files/pipe2call_prims.h (files/calls.c), files/pipe.h's
 * pipe_create (files/pipe_alloc.c), files/fd.h's fd_reserve,
 * fd_commit and fd_unreserve (the emitted files/fd.c) and
 * files/vfs.h's file_put (the emitted files/vnode.c); the dispatcher
 * calls the three by name (syscall/dispatch_prims.h).
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fd.h"
#include "files/pipe.h"
#include "files/fdtab_prims.h"
#include "files/pipe2call_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

uint64_t sys_pipe2(uint64_t flags);
void sys_pipe2_commit(void);
uint64_t sys_pipe2_abort(void);

uint64_t sys_pipe2(uint64_t flags)
{
    struct fdtable *t;
    uint64_t ok;
    struct file *rd;
    struct file *wr;
    uint64_t a;
    uint64_t b;
    uint64_t r;
    t = fd_table();
    if (t == NULL) {
        r = ERR(EPERM);
    } else {
        ok = pipe2_flags_ok(flags);
        if (ok == 0) {
            r = ERR(EINVAL);
        } else {
            r = pipe_create(flags & O_NONBLOCK, &rd, &wr);
            if (r < ERR_FIRST) {
                a = fd_reserve(t, 0);
                if (a < ERR_FIRST) {
                    b = fd_reserve(t, 0);
                    if (b < ERR_FIRST) {
                        pipe2_keep(t, a, b, rd, wr, (flags & O_CLOEXEC) != 0);
                        r = 0;
                    } else {
                        fd_unreserve(t, a);
                        file_put(rd);
                        file_put(wr);
                        r = b;
                    }
                } else {
                    file_put(rd);
                    file_put(wr);
                    r = a;
                }
            }
        }
    }
    return r;
}

void sys_pipe2_commit(void)
{
    struct fdtable *t;
    uint64_t a;
    uint64_t b;
    struct file *rd;
    struct file *wr;
    uint64_t cx;
    pipe2_kept(&t, &a, &b, &rd, &wr, &cx);
    fd_commit(t, a, rd, cx != 0);
    fd_commit(t, b, wr, cx != 0);
}

uint64_t sys_pipe2_abort(void)
{
    struct fdtable *t;
    uint64_t a;
    uint64_t b;
    struct file *rd;
    struct file *wr;
    uint64_t cx;
    uint64_t r;
    pipe2_kept(&t, &a, &b, &rd, &wr, &cx);
    fd_unreserve(t, a);
    fd_unreserve(t, b);
    file_put(rd);
    file_put(wr);
    r = ERR(EFAULT);
    return r;
}
