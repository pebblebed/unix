/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Kernel stacks; vm/kstack.h. A stack is KSTACK_PAGES frames mapped at
 * consecutive pages of a run of KSTACK_PAGES + 1 pages from the region
 * allocator, the lowest page of the run left unmapped as the guard.
 * The cache is a list through each free stack's first word, under
 * kstack_lock (class kstack, concurrency/LOCKORDER). Making a stack
 * takes the area's and the frame allocator's adaptive locks, so it is
 * done by a thread, or by the boot CPU before any other CPU runs, when
 * those locks are uncontended (vm/INVARIANTS.md, "Relies"). */
#include <stdbool.h>
#include <stddef.h>
#include "vm/kstack.h"
#include "vm/kva.h"
#include "vm/kva_region.h"
#include "arch/x86_64/boot/layout.h"
#include "memory_management/page_alloc/frame.h"
#include "concurrency/corelock.h"
#include "threads/thread.h"
#include "lib/string.h"
#include "lib/panic.h"

struct free_stack { struct free_stack *next; };   /* a cached stack's first word */

static struct corelock kstack_lock = CORELOCK_INIT;
static struct free_stack *free_head;
uint64_t kstack_nfree;

_Static_assert(KSTACK_SIZE % PAGE_SIZE == 0, "a stack is whole pages");
_Static_assert(KSTACK_PAGES <= KVA_RUN_MAX, "a stack is unmapped as one batch");

static void cache_push(void *base)
{
    struct free_stack *s = base;
    corelock_acquire(&kstack_lock);
    s->next = free_head;
    free_head = s;
    kstack_nfree++;
    corelock_release(&kstack_lock);
}

static void *cache_pop(void)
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

/* Unmap the pages [base, base + n pages) as one batch and return their
 * frames, zeroed. */
static void unmap_pages(uintptr_t base, uint64_t n)
{
    if (n == 0)
        return;
    struct frame *f = kva_unmap_run(base, n);           /* each in no TLB and no table on return */
    while (f != FRAME_NONE) {
        struct frame *next = f->vnext;
        memset(frame_virt(f), 0, PAGE_SIZE);
        frame_free(f);
        f = next;
    }
}

/* A new stack, or NULL when memory is short. */
static void *stack_make(void)
{
    uintptr_t run = kva_alloc(KSTACK_PAGES + 1);
    if (run == 0)
        return NULL;
    uintptr_t base = run + PAGE_SIZE;                       /* the guard page is run */
    for (uint64_t i = 0; i < KSTACK_PAGES; i++) {
        struct frame *f = frame_alloc(FRAME_OWNER_KSTACK);
        if (f == FRAME_NONE) {
            unmap_pages(base, i);
            kva_free(run, KSTACK_PAGES + 1);
            return NULL;
        }
        kva_map(base + i * PAGE_SIZE, f);
    }
    return (void *)base;
}

void kstack_init(void)
{
    for (unsigned i = 0; i < KSTACK_BOOT; i++) {
        void *s = stack_make();
        if (s == NULL)
            panic("kstack: out of memory at boot");
        cache_push(s);
    }
}

void *kstack_alloc(void)
{
    void *s = cache_pop();
    if (s == NULL && thread_may_block())
        s = stack_make();
    return s;
}

void kstack_free(void *base)
{
    uintptr_t b = (uintptr_t)base;
    if ((b & (PAGE_SIZE - 1)) != 0 || b < KVA_BASE + PAGE_SIZE || b + KSTACK_SIZE > KVA_BASE + KVA_SIZE)
        panic("kstack_free: %p is not a stack", base);
    unmap_pages(b, KSTACK_PAGES);
    kva_free(b - PAGE_SIZE, KSTACK_PAGES + 1);
}
