/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitive of the emitted files/fdtab.c (files/fdtab.lean
 * names it by the text of its call; files/calls.c defines it). The
 * proof reads its answer as anything (a word of its own the program
 * never writes), so what it relies on is this:
 *
 * fd_table(): the calling thread's descriptor table, its group's or,
 *   for the kernel's bare threads, theirs (calls.c's files()); NULL
 *   for none. A thread's table is cleared only by its own exit
 *   (proc/proc.c), so two reads in one call agree. Touches no count.
 *
 * The rest of fdtab.c's calls are emitted and proved: fd.h's
 * fd_lookup (a reference for the caller, or NULL), fd_install (the
 * descriptor, the table having taken over the caller's reference, or
 * ERR(EMFILE) with the reference still the caller's), fd_close and
 * fd_dup2 (each takes and drops its references inside the table's
 * operation, files/fdg.lean), and files/vfs.h's file_put
 * (files/vnode.c), the one drop of a reference got. */
#pragma once

struct fdtable;

struct fdtable *fd_table(void);
