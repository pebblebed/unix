/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The page frame allocator. memory_management/INVARIANTS.md. frame.c
 * is generated from frame.lean, which proves that a frame has one
 * owner and is freed once; this header is the table's layout and the
 * conversions, and frame_table.c the storage. A frame is a
 * `struct frame *` everywhere; its number is arithmetic for the
 * physical address only. */
#pragma once
#include <stdint.h>
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/page.h"

/* A frame is one base page of the architecture (arch/INVARIANTS.md,
 * "Pages"); the size is the architecture's, never written here. */
#define FRAME_SHIFT PAGE_SHIFT
#define FRAME_SIZE  PAGE_SIZE

/* The table entry of one page frame. fnext and owner are the words
 * the proofs see; aux is the slab allocator's (the size class of the
 * objects carved from the frame). */
struct frame {
    struct frame *fnext;   /* next free frame; valid while on the free list */
    uint64_t owner;        /* 0 free or unmanaged; else the owner's tag */
    uint64_t aux;
    struct frame *vnext;   /* next frame of the run kva_unmap_run returned; valid while the vm layer holds the frame */
    uint64_t shared;       /* the share count's two words (share.c): references taken beyond the owner's, */
    uint64_t dropped;      /* and references given up; equal while the frame is free or has one holder */
};

/* No frame: the end of the free list, a failed allocation. Emitted C
 * spells it `.sym "FRAME_NONE" 0`. */
#define FRAME_NONE ((struct frame *)0)

/* Owner tags until memory objects exist (PLAN.md, "Frame ownership"). */
#define FRAME_OWNER_BOOT 1
#define FRAME_OWNER_SLAB 2
#define FRAME_OWNER_TEST 3
#define FRAME_OWNER_PT   4     /* a page table of the kernel virtual area (arch/x86_64/hal/mmu.c) */
#define FRAME_OWNER_KSTACK 5   /* a page of a kernel stack (vm/kstack.c) */
#define FRAME_OWNER_USER   6   /* a page of a user half: an image's, a stack's, a fork's copy (proc/) */
#define FRAME_OWNER_EXEC   7   /* a thread's exec buffer (threads/thread_alloc.c) */
#define FRAME_OWNER_FPU    8   /* a thread's floating-point save area (threads/thread_alloc.c) */
#define FRAME_OWNER_PIPE   9   /* a pipe's ring (files/pipe.c) */
#define FRAME_OWNER_STAGE 10   /* a pipe write's stage, held for one write (files/rw.c) */
#define FRAME_OWNER_EPOLL 12   /* an epoll's slots (files/epoll_alloc.c) */
#define FRAME_OWNER_FDT   11   /* a page of a descriptor table (files/fd_alloc.c) */
#define FRAME_OWNER_VIRTIO 12  /* a virtqueue's area or buffer, read and written by the device (devices/virtio) */
#define FRAME_OWNER_ZERO  13   /* the zero frame: one, the kernel's, mapped by every zero page (vm/space.c) */
#define FRAME_OWNER_TMPFS 14   /* a page of a tmpfs file's bytes (files/tmpfs_pages.c) */
#define FRAME_OWNER_TMPFS_INDEX 15   /* a frame of a tmpfs file's index of its pages (files/tmpfs_pages.c) */

#define FRAME_OWNER_FUSE 16    /* canonical FUSE file bytes */

struct adaptive;
extern struct adaptive frame_lock;   /* guards the list and the counters */
extern struct frame *frame_table;    /* entry pfn for every pfn below frame_count */
extern uint64_t frame_count;         /* table length, including holes */
extern uint64_t frame_total;         /* RAM pages including boot reservations */
extern struct frame *frame_head;     /* the free list */
extern uint64_t frame_nfree;

static inline uint64_t frame_index(const struct frame *f) { return (uint64_t)(f - frame_table); }
static inline struct frame *frame_at(uint64_t pfn) { return &frame_table[pfn]; }
static inline uintptr_t frame_phys(const struct frame *f) { return frame_index(f) << FRAME_SHIFT; }
static inline void *frame_virt(const struct frame *f) { return (void *)phys_to_virt(frame_phys(f)); }
static inline struct frame *frame_of_virt(const void *p)
{
    return frame_at(virt_to_phys((uintptr_t)p) >> FRAME_SHIFT);
}

/* The table, zeroed by the boot allocator: every frame unmanaged until
 * boot_mem_release frees it. Before any frame_alloc or frame_free. */
void frame_init(struct frame *table, uint64_t count);

/* Generated (frame.c). frame_alloc returns FRAME_NONE when the list is
 * empty; frame_free of an unowned frame panics. Both take frame_lock,
 * so neither runs before the scheduler is up or in a stub. */
struct frame *frame_alloc(uint64_t owner);
void frame_free(struct frame *f);

/* Generated (share.c, from share.lean): the share count of a frame
 * held by more than one reference, which is what copy-on-write's
 * mappings are (vm/space.h, space_fork). The holder of a frame from
 * frame_alloc holds one reference. frame_share takes another, and
 * only a holder may call it. frame_drop gives one up, and the last
 * one frees the frame (frame_free); a frame that was ever shared, or
 * may have been, is given up by frame_drop and never by frame_free.
 * frame_sole says whether the caller's reference is the only one: a
 * yes is true and stays true until the caller shares. Lock-free
 * (atomic adds), so callable under any lock. */
void frame_share(struct frame *f);
void frame_drop(struct frame *f);
_Bool frame_sole(struct frame *f);

/* Checked implementation of the model's unbounded fetch-and-add.
 * Counters are cumulative across reuse of the frame. */
uint64_t frame_count_inc(uint64_t *p);

struct fuse_node;
/* Fault, buffered FUSE read or exec under memory pressure.
 * Thread context only, with no locks or fork reservations held. */
_Bool frame_reclaim(uint64_t reserve, struct fuse_node *source);
