/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Storage for the frame allocator: the lock, the list head, the count
 * and the table pointer. Trusted; the protocol over them is frame.c. */
#include "memory_management/page_alloc/frame.h"
#include "concurrency/adaptive.h"

struct adaptive frame_lock = ADAPTIVE_INIT(ADAPTIVE_FRAME);
struct frame *frame_table;
uint64_t frame_count;
struct frame *frame_head = FRAME_NONE;
uint64_t frame_nfree;

void frame_init(struct frame *table, uint64_t count)
{
    frame_table = table;
    frame_count = count;
    frame_head = FRAME_NONE;
    frame_nfree = 0;
}
