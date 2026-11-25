/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/pipe2call.c
 * (files/pipe2call.lean names each by the text of its call;
 * files/calls.c defines them). The proof reads each one's answer as
 * anything (a word of its own the program never writes), so what it
 * relies on is this list:
 *
 * pipe2_flags_ok(flags): flags has no bit but O_CLOEXEC and
 *   O_NONBLOCK. Reads its argument only.
 * pipe2_keep(t, a, b, rd, wr, cloexec): the two descriptors, as
 *   Linux's two ints, the read end first, at the start of the
 *   thread's scratch area (the dispatcher copies those eight bytes
 *   out and no more), and after them the six arguments, for the
 *   call's second half. Touches no count and no table.
 * pipe2_kept(&t, &a, &b, &rd, &wr, &cx): the six values the same
 *   thread's last pipe2_keep stored. The dispatcher calls
 *   sys_pipe2_commit or sys_pipe2_abort only after a sys_pipe2 that
 *   answered 0, with nothing between but its copy out of the scratch
 *   area (syscall/dispatch.lean, outThen), which reads the area and
 *   writes none of it; the area is the thread's own. Touches no
 *   count and no table.
 *
 * The table is fdtab_prims.h's fd_table (calls.c's files(), grain
 * c3's): the calling thread's table or NULL, touching no count. The
 * others are pipe.h's pipe_create (files/pipe_alloc.c, trusted:
 * with no error, two distinct files, each with one reference, the
 * caller's; with an error, nothing made), fd.h's fd_reserve (a slot
 * that is the caller's until it commits or gives it back, naming no
 * file), fd_commit (the file's reference handed to the reserved slot)
 * and fd_unreserve (the slot given back, empty), all emitted from
 * files/fdg.lean, and vfs.h's file_put (emitted, files/vnode.c). */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct fdtable;
struct file;

bool pipe2_flags_ok(uint64_t flags);
void pipe2_keep(struct fdtable *t, uint64_t a, uint64_t b, struct file *rd, struct file *wr, bool cloexec);
void pipe2_kept(struct fdtable **t, uint64_t *a, uint64_t *b, struct file **rd, struct file **wr, uint64_t *cloexec);
