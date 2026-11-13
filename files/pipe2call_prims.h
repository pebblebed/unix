/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/pipe2call.c
 * (files/pipe2call.lean names each by the text of its call;
 * files/calls.c defines them). The proof reads each one's answer as
 * anything (a word of its own the program never writes), so what it
 * relies on is this list:
 *
 * pipe2_flags_ok(flags): flags has no bit but O_CLOEXEC and
 *   O_NONBLOCK. Reads its argument only.
 * pipe2_store_fds(a, b): the two descriptors, as Linux's two ints, the
 *   read end first, into the thread's scratch area (the dispatcher
 *   copies the eight bytes out). Touches no count.
 *
 * The table is fdtab_prims.h's fd_table (calls.c's files(), grain
 * c3's): the calling thread's table or NULL, touching no count. The
 * others are pipe.h's pipe_create (files/pipe_alloc.c, trusted:
 * with no error, two distinct files, each with one reference, the
 * caller's; with an error, nothing made), fd.h's fd_install (the file's
 * reference handed to the slot answered) and fd_close (the slot
 * emptied and its reference dropped), both emitted from files/fd.lean,
 * and vfs.h's file_put (emitted, files/vnode.c). */
#pragma once
#include <stdbool.h>
#include <stdint.h>

bool pipe2_flags_ok(uint64_t flags);
void pipe2_store_fds(uint64_t a, uint64_t b);
