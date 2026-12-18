/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What slab.c (generated from slab.lean) takes on trust: the
 * storage's declarations, a free object's first word, a frame's entry
 * in the slab's table, the two conversions between a frame and its
 * address, payload poisoning and the bad path.
 *
 * In the model a frame is named by its address in the direct map, so
 * slab_frame_base is the identity there and slab_frame_of is "round
 * down to FRAME_SIZE". Here a frame is its table entry, and the two
 * are frame.h's frame_virt and frame_of_virt: that they are inverse
 * on a frame's addresses, that distinct frames' pages are disjoint
 * and that no frame is at address 0 is the direct map's
 * (arch/x86_64/INVARIANTS.md, "slab_prims.h"). kfree may be handed
 * any number, so slab_frame_of answers for every address: one that is
 * not a direct-map address of a frame in the table has the frame
 * slab_no_frame, whose owner word is 0 for good, so the generated
 * code takes its bad path before it reads anything else of it. */
#pragma once
#include <stdint.h>
#include "memory_management/page_alloc/frame.h"
#include "concurrency/adaptive.h"
#include "memory_management/poison.h"

#define SLAB_NCLASSES 8                  /* 16, 32, ..., 2048 */
#define SLAB_MIN 16                      /* class 0's size */

/* A free object's first word: the next free object of its frame, 0 at
 * the end. Only the poison checks use the remaining bytes. */
struct slab_object { uint64_t next; };

/* What the slab keeps of a frame it owns, outside the frame: its free
 * objects' list, how many of its objects are out, and its neighbours
 * on its class's list of frames with a free object. Four words a
 * frame, in a table beside the frame table (slab_table.c); the
 * frame's class is the frame table's own aux word. An entry is read
 * and written under slab_lock and only for a frame whose owner word
 * is the slab's. */
struct slab_meta {
    uint64_t head;
    uint64_t inuse;
    struct frame *prev;
    struct frame *next;
};

extern struct adaptive slab_lock;                    /* guards the lists, the table and every free object's link */
extern struct frame *slab_partial[SLAB_NCLASSES];    /* each class's frames with a free object */
extern struct slab_meta *slab_meta;                  /* entry i for frame i */
extern struct frame slab_no_frame;                   /* the frame of an address that has none */

static inline struct slab_meta *slab_meta_of(const struct frame *f)
{
    return &slab_meta[frame_index(f)];
}

static inline uint64_t slab_frame_base(const struct frame *f)
{
    if (f == &slab_no_frame)
        return 0;
    return (uint64_t)frame_virt(f);
}

static inline struct frame *slab_frame_of(uint64_t p)
{
    if (p < PHYSMAP_BASE || ((p - PHYSMAP_BASE) >> FRAME_SHIFT) >= frame_count)
        return &slab_no_frame;
    return frame_of_virt((const void *)p);
}

/* kfree of a pointer that is not an object the caller holds: one into
 * a frame the slab does not own, one that is not at an object's start,
 * or an object that is already free. In the model a step that does
 * nothing, on a path reached with no word written and never with the
 * caller's own object (slab_thm.lean, own_never_bad,
 * wild_never_pushes); here it stops. */
static inline void slab_bad_free(void)
{
    panic("kfree: the pointer is not an object in a hand");
}

static inline void slab_poison_payload(uint64_t p, uint64_t size)
{
    uint64_t link = sizeof(struct slab_object);
    memset((void *)(p + link), MEM_POISON_FREE, size - link);
}

static inline void slab_poison_carve(uint64_t base, uint64_t size)
{
    if (mem_poison_on)
        for (uint64_t off = 0; off < FRAME_SIZE; off += size)
            slab_poison_payload(base + off, size);
}

static inline void slab_poison_free(uint64_t p, uint64_t size)
{
    if (mem_poison_on)
        slab_poison_payload(p, size);
}

static inline void slab_poison_alloc(uint64_t p, uint64_t size)
{
    if (mem_poison_on)
        mem_poison_alloc((uint8_t *)p, size, sizeof(struct slab_object));
}
