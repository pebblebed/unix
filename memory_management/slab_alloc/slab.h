/* Copyright 2026 Pebblebed Management Company, LLC. */
/* kmalloc and kfree: a size-class slab over the frame allocator.
 * memory_management/INVARIANTS.md, "Slab". Objects of 16..2048 bytes
 * in power-of-two classes, each aligned to its class size (so a
 * whole-lines record such as struct thread is line-aligned), carved
 * from whole frames owned by the slab; a frame's class is in its
 * table entry, so kfree needs no size and no header. Larger
 * allocations take frames directly (frame_alloc). Takes an adaptive
 * lock: thread context only.
 *
 * slab.c is generated from slab.lean, which proves that no two
 * outstanding objects overlap and that none overlaps a free object's
 * link. There an object is its address; the two functions below are
 * the casts. What the proof assumes of a caller: kfree is handed a
 * pointer kmalloc returned and that has not been freed since. A
 * pointer into a frame the slab does not own stops the kernel; a
 * second free of an object, or a pointer into the middle of one, is
 * not detected. */
#pragma once
#include <stdint.h>

#define KMALLOC_MAX 2048

/* Generated (slab.c). slab_alloc returns 0 when out of frames, or
 * when size is 0 or above KMALLOC_MAX. */
uint64_t slab_alloc(uint64_t size);
void slab_free(uint64_t p);

static inline void *kmalloc(uint64_t size) { return (void *)slab_alloc(size); }
static inline void kfree(void *p) { slab_free((uint64_t)p); }
