/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The slab's storage: its lock, each class's list of frames with a
 * free object, and the per-frame table. Trusted; zero is the start
 * state the proofs begin from (no frame the slab's, every list empty,
 * the lock free). slab.c is generated from slab.lean.
 *
 * The table has an entry for every frame of the frame table, so it is
 * sized and allocated where the frame table is: by the boot allocator,
 * after frame_init and before boot_mem_release (start_kernel). Its
 * pages come zeroed and are never freed. */
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/slab_alloc/slab_prims.h"
#include "memory_management/boot_alloc.h"

struct adaptive slab_lock = ADAPTIVE_INIT(ADAPTIVE_SLAB);
struct frame *slab_partial[SLAB_NCLASSES];
struct slab_meta *slab_meta;
struct frame slab_no_frame;

void slab_table_init(void)
{
    slab_meta = boot_alloc_pages((frame_count * sizeof(struct slab_meta) + FRAME_SIZE - 1) / FRAME_SIZE);
}
