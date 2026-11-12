/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What slab.c (generated from slab.lean) takes on trust: the storage's
 * declarations, a free object's first word, the two conversions
 * between a frame and its address, and the bad path.
 *
 * In the model a frame is named by its address in the direct map, so
 * slab_frame_base is the identity there and slab_frame_of is "round
 * down to FRAME_SIZE". Here a frame is its table entry, and the two
 * are frame.h's frame_virt and frame_of_virt: that they are inverse
 * on a frame's addresses, that distinct frames' pages are disjoint
 * and that no frame is at address 0 is the direct map's
 * (arch/x86_64/INVARIANTS.md, "slab_prims.h"). */
#pragma once
#include <stdint.h>
#include "memory_management/page_alloc/frame.h"
#include "concurrency/adaptive.h"
#include "lib/panic.h"

#define SLAB_NCLASSES 8                  /* 16, 32, ..., 2048 */
#define SLAB_MIN 16                      /* class 0's size */

/* A free object's first word: the next free object of its class, 0 at
 * the end. The rest of a free object is not read or written. */
struct slab_object { uint64_t next; };

extern struct adaptive slab_lock;                  /* guards the two arrays and every free object's link */
extern uint64_t slab_free_list[SLAB_NCLASSES];     /* each class's free objects, by address */
extern uint64_t slab_frames_taken[SLAB_NCLASSES];  /* frames carved into each class */

static inline uint64_t slab_frame_base(const struct frame *f)
{
    return (uint64_t)frame_virt(f);
}

static inline struct frame *slab_frame_of(uint64_t p)
{
    return frame_of_virt((const void *)p);
}

/* kfree of a pointer into a frame the slab does not own. In the model
 * a no-op on a path proved dead for callers that free what kmalloc
 * returned (slab_thm.lean, bad_dead); here it stops. */
static inline void slab_bad_free(void)
{
    panic("kfree: the pointer is not in a slab frame");
}
