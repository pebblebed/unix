/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitive of the emitted files/pollscan.c
 * (files/pollscan.lean names it by the text of its call; files/calls.c
 * defines it), the scan's layout constants, and the scan itself. The
 * proof reads the primitive's answer as zero or one, so what it relies
 * on is this:
 *
 * poll_one(): the pollfd copy_in_scratch left in the calling thread's
 *   scratch area examined (a negative fd: no events; a descriptor not
 *   open: POLLNVAL; else the file's poll operation, or POLLIN|POLLOUT
 *   for a file with none, masked by events, POLLERR and POLLHUP), its
 *   revents written to the scratch area's first POLLFD_REVENTS_LEN
 *   bytes for copy_out_scratch; 1 when they are not zero, else 0.
 *   Takes the descriptor and puts it; holds no lock at its return.
 *
 * The copies are syscall/ucopy.c's copy_in_scratch and
 * copy_out_scratch (emitted; syscall/dispatch_prims.h). */
#pragma once
#include <stdint.h>

#define POLLFD_LEN         8   /* struct pollfd: int fd, short events, short revents */
#define POLLFD_REVENTS     6   /* revents' offset in it */
#define POLLFD_REVENTS_LEN 2

uint64_t poll_one(void);
uint64_t poll_scan_user(uint64_t p, uint64_t nfds);
