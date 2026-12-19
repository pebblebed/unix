/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The memory devices' operations over a kernel buffer, emitted from
 * files/mem.lean (mem.c): /dev/zero's read fills the buffer with
 * zeros and returns n (zero_in_bounds: it writes inside the buffer),
 * /dev/null's read returns 0, and both devices' write accepts n.
 * files/memdev.c wraps them as the file_ops of major 1. */
#pragma once
#include <stdint.h>

uint64_t mem_zero_read(uint8_t *buf, uint64_t n);
uint64_t mem_null_read(uint8_t *buf, uint64_t n);
uint64_t mem_write(const uint8_t *buf, uint64_t n);

/* The minor numbers of major 1 (Linux's). */
#define MEM_MAJOR      1
#define MEM_MINOR_NULL 3
#define MEM_MINOR_ZERO 5
#define MEM_MINOR_RANDOM 8
#define MEM_MINOR_URANDOM 9

/* This kernel's own request on /dev/null, in the private range its
 * other devices' requests use (files/netdev.h; Linux gives /dev/null
 * none, ENOTTY): the frames, MEM_FRAMES_WORDS words of 8 bytes at
 * arg. Word 0 is frame_nfree; word t, for an owner tag t from 1 to
 * 15, the frames whose owner word reads t (frame.h), counted by one
 * pass over the frame table that takes no lock, so exact only while
 * nothing allocates or frees; 16 the stacks in the stack cache, 17
 * the units in the thread cache, 18 the live threads. Read-only.
 * PLAN.md, m2. */
#define MEM_GETFRAMES    0x89f8
#define MEM_FRAMES_WORDS 19
/* A second, beside it: first touches and cross-calls, MEM_TOUCH_WORDS
 * words at arg. Word 0 is the untouched pages a first write has
 * given a frame since boot and word 1 those a first read has given
 * the zero frame (vm/space.h); word 2 the runs of the cross-call's
 * flush handler for a user half since boot, every CPU's together
 * (concurrency/xcall.h, xcall_user_flushes: a shootdown of a space
 * loaded on n CPUs adds n). A test reads them before and after a
 * stretch of its own. Read-only. PLAN.md, m5b. */
#define MEM_GETTOUCH     0x89f9
#define MEM_TOUCH_WORDS  3
/* A third: what the tick has seen of the run queues, MEM_SCHED_WORDS
 * words at arg. Word 0 is the ticks since boot, every CPU's
 * together; word 1 those of them that found a thread of a better
 * level queued on the CPU than the level of the thread running
 * there, and word 2 those that found the running thread's slice
 * spent, nothing of its level or better queued and a worse level
 * queued, so that it ran on (scheduler/sched.c, sched_tick); word 3
 * the passes of the scheduler that switched from a thread that
 * stays runnable to a thread of a worse level (sched_enqueue_home;
 * PEB-726). A test reads them before and after a stretch of its
 * own. Read-only. PEB-1137. */
#define MEM_GETSCHED     0x89fa
#define MEM_SCHED_WORDS  4
uint64_t mem_ioctl_len(uint64_t req);
