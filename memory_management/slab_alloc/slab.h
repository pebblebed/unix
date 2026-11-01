/* Copyright 2026 Pebblebed Management Company, LLC. */
/* kmalloc and kfree: a size-class slab over the frame allocator.
 * Trusted; memory_management/INVARIANTS.md. Objects of 16..2048 bytes
 * in power-of-two classes, each aligned to its class size (so a
 * whole-lines record such as struct thread is line-aligned), carved from whole frames
 * owned by the slab; a frame's class is in its table entry, so kfree
 * needs no size and no header. Larger allocations take frames
 * directly (frame_alloc). Takes an adaptive lock: thread context only. */
#pragma once
#include <stdint.h>

#define KMALLOC_MAX 2048

void *kmalloc(uint64_t size);   /* NULL when out of frames or size > KMALLOC_MAX */
void kfree(void *p);
