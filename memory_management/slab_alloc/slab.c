/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The slab allocator; memory_management/slab_alloc/slab.h. */
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/page_alloc/frame.h"
#include "concurrency/adaptive.h"
#include "lib/panic.h"

#define NCLASSES 8                       /* 16, 32, ..., 2048 */
#define CLASS_MIN_SHIFT 4

struct object { struct object *next; };  /* a free object's first word */

static struct adaptive slab_lock = ADAPTIVE_INIT(ADAPTIVE_SLAB);
static struct object *free_list[NCLASSES];
static uint64_t frames_taken[NCLASSES];

static unsigned class_of(uint64_t size)
{
    unsigned c = 0;
    while (((uint64_t)1 << (c + CLASS_MIN_SHIFT)) < size)
        c++;
    return c;
}

/* Carve one new frame into the class's free list. Under slab_lock. */
static int grow(unsigned c)
{
    struct frame *f = frame_alloc(FRAME_OWNER_SLAB);
    if (f == FRAME_NONE)
        return 0;
    f->aux = c;
    uint64_t size = (uint64_t)1 << (c + CLASS_MIN_SHIFT);
    char *base = frame_virt(f);
    for (uint64_t off = 0; off + size <= FRAME_SIZE; off += size) {
        struct object *o = (struct object *)(base + off);
        o->next = free_list[c];
        free_list[c] = o;
    }
    frames_taken[c]++;
    return 1;
}

void *kmalloc(uint64_t size)
{
    if (size == 0 || size > KMALLOC_MAX)
        return 0;
    unsigned c = class_of(size);
    adaptive_acquire(&slab_lock);
    if (!free_list[c] && !grow(c)) {
        adaptive_release(&slab_lock);
        return 0;
    }
    struct object *o = free_list[c];
    free_list[c] = o->next;
    adaptive_release(&slab_lock);
    return o;
}

void kfree(void *p)
{
    if (!p)
        return;
    struct frame *f = frame_of_virt(p);
    if (f->owner != FRAME_OWNER_SLAB)
        panic("kfree: %p is not in a slab frame", p);
    unsigned c = (unsigned)f->aux;
    struct object *o = p;
    adaptive_acquire(&slab_lock);
    o->next = free_list[c];
    free_list[c] = o;
    adaptive_release(&slab_lock);
}
