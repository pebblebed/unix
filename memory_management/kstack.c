/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel stack pool; memory_management/kstack.h. */
#include <stddef.h>
#include "memory_management/kstack.h"
#include "memory_management/boot_alloc.h"
#include "memory_management/page_alloc/frame.h"
#include "concurrency/corelock.h"
#include "lib/panic.h"

struct free_stack { struct free_stack *next; };   /* a free stack's first word */

static struct corelock kstack_lock = CORELOCK_INIT;  /* class kstack, concurrency/LOCKORDER */
static struct free_stack *free_head;
uint64_t kstack_nfree;

_Static_assert(KSTACK_SIZE % FRAME_SIZE == 0, "a stack is whole frames");

void kstack_init(void)
{
    /* Pages are page-aligned; round the pool up to a stack boundary. */
    uint64_t slack = KSTACK_SIZE / FRAME_SIZE - 1;
    char *raw = boot_alloc_pages(KSTACK_POOL * (KSTACK_SIZE / FRAME_SIZE) + slack);
    char *pool = (char *)(((uintptr_t)raw + KSTACK_SIZE - 1) & ~(uintptr_t)(KSTACK_SIZE - 1));
    for (uint64_t i = 0; i < KSTACK_POOL; i++)
        kstack_free(pool + i * KSTACK_SIZE);
}

void *kstack_alloc(void)
{
    corelock_acquire(&kstack_lock);
    struct free_stack *s = free_head;
    if (s != NULL) {
        free_head = s->next;
        kstack_nfree--;
    }
    corelock_release(&kstack_lock);
    return s;
}

void kstack_free(void *base)
{
    if (((uintptr_t)base & (KSTACK_SIZE - 1)) != 0)
        panic("kstack_free: %p is not a stack base", base);
    struct free_stack *s = base;
    corelock_acquire(&kstack_lock);
    s->next = free_head;
    free_head = s;
    kstack_nfree++;
    corelock_release(&kstack_lock);
}
