/* Copyright 2026 Pebblebed Management Company, LLC. */
/* kmalloc and kfree: a size-class slab over the frame allocator.
 * memory_management/INVARIANTS.md, "Slab". Objects of 16..2048 bytes
 * in power-of-two classes, each aligned to its class size (so a
 * whole-lines record such as struct thread is line-aligned), carved
 * from whole frames owned by the slab; a frame's class is in its
 * table entry, so kfree needs no size and no header. A frame's free
 * objects are a list of its own, so a frame all of whose objects are
 * free goes back to the frame allocator (but the last frame on its
 * class's list, kept for the next kmalloc). Larger allocations take
 * frames directly (frame_alloc). Takes an adaptive lock: thread
 * context only.
 *
 * slab.c is generated from slab.lean, which proves that no two
 * objects in hands overlap. There an object is its address; the two
 * functions below are the casts. kfree checks what it is handed: a
 * pointer into a frame the slab does not own, a pointer that is not
 * at an object's start, and an object that is already free each stop
 * the kernel with nothing written. What the proof still assumes of a
 * caller: kfree is not handed a pointer that is not the caller's own
 * and lies in an object another thread holds (use after free of a
 * reallocated object, or a stray pointer into live storage). */
#pragma once
#include <stdint.h>

#define KMALLOC_MAX 2048

/* Generated (slab.c). slab_alloc returns 0 when out of frames, or
 * when size is 0 or above KMALLOC_MAX. */
uint64_t slab_alloc(uint64_t size);
void slab_free(uint64_t p);

/* Trusted (slab_table.c): the per-frame table, from the boot allocator.
 * After frame_init, before boot_mem_release and any kmalloc. */
void slab_table_init(void);

static inline void *kmalloc(uint64_t size) { return (void *)slab_alloc(size); }
static inline void kfree(void *p) { slab_free((uint64_t)p); }
