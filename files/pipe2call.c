/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pipe2call.lean by `lake build pipe2call_gen`. Do
 * not edit. The Lean file holds sys_pipe2 (the table, the flags, the
 * two files made, each installed or put, the first slot closed again
 * when the second install fails), the proof of its result on each way
 * out and that each file made is a slot's or put, exactly once, and
 * the printer that produced this text. The primitives are
 * files/fdtab_prims.h and files/pipe2call_prims.h (files/calls.c),
 * files/pipe.h's pipe_create
 * (files/pipe_alloc.c), files/fd.h's fd_install and fd_close (the
 * emitted files/fd.c) and files/vfs.h's file_put (the emitted
 * files/vnode.c); the dispatcher calls sys_pipe2 by name
 * (syscall/dispatch_prims.h).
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
                a = fd_install(t, rd, (flags & O_CLOEXEC) != 0, 0);
                if (a < ERR_FIRST) {
                    b = fd_install(t, wr, (flags & O_CLOEXEC) != 0, 0);
                    if (b < ERR_FIRST) {
                        pipe2_store_fds(a, b);
                        r = 0;
                    } else {
                        fd_close(t, a);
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
