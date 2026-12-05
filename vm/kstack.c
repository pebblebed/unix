/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Kernel stacks; vm/kstack.h. A stack is KSTACK_PAGES frames mapped at
 * consecutive pages of a slot of KSTACK_PAGES + 1 pages of the stacks'
 * slot arena (vm/slot_arena.h), the lowest page of the slot left
 * unmapped as the guard. The arena is made by kstack_init over one
 * stretch of the area taken from the region allocator and never
 * given back: kstack_slots slots, one for every stack that can be out
 * at once (vm/INVARIANTS.md, "The runs out at once"), counted from
 * the boot's cap on threads. The cache is a
 * list through each free stack's first word, under kstack_lock (class
 * kstack, concurrency/LOCKORDER). Making a stack takes the arena's
 * core lock alone, then the area's and the frame allocator's adaptive
 * locks, so it is done by a thread, or by the boot CPU before any
 * other CPU runs, when those locks are uncontended (vm/INVARIANTS.md,
 * "Relies"). */
#include <stdbool.h>
#include <stddef.h>
#include "vm/kstack.h"
#include "vm/kva.h"
#include "arch/x86_64/hal/mmu.h"
#include "concurrency/adaptive.h"
#include "vm/kva_region.h"
#include "vm/slot_arena.h"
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
uint64_t kstack_slots_out, kstack_slots_high;      /* slots out now, and at most so far */

/* The stacks' arena: kstack_slots slots of KSTACK_SLOT_PAGES pages,
 * next[] and in[] count + 1 words each, static and so sized for the
 * most the count can be. */
#define KSTACK_SLOT_PAGES (KSTACK_PAGES + 1)
static struct slot_arena kstack_arena;
static uint64_t kstack_arena_next[KSTACK_SLOTS_MAX + 1], kstack_arena_in[KSTACK_SLOTS_MAX + 1];
uint64_t kstack_slots;                             /* the arena's count; kstack_init's one store */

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

/* The count of slots out, for the boot's line. */
static void slots_count(int64_t d)
{
    uint64_t now = __atomic_add_fetch(&kstack_slots_out, (uint64_t)d, __ATOMIC_RELAXED);
    uint64_t high = __atomic_load_n(&kstack_slots_high, __ATOMIC_RELAXED);
    while (now > high &&
           !__atomic_compare_exchange_n(&kstack_slots_high, &high, now, false, __ATOMIC_RELAXED,
                                        __ATOMIC_RELAXED))
        ;
}

/* A new stack, or NULL when the arena has no slot or memory is short.
 * The slot's lowest page is the guard and stays unmapped; each page
 * above it gets a frame of its own (kva_map), written to zero first.
 * The allocator does not zero, so the frame holds its last owner's
 * bytes, and a thread writes its stack only as deep as its calls
 * reach: without the write a stack would keep old bytes below that
 * for its whole life. Where the old bytes are program text that was
 * run, a machine emulated by translation keeps the page on its slow
 * store path until the text is written over, and every store of the
 * thread's to that page is slow (Linear PEB-1168: one process many
 * times slower than its siblings, made on demand by planting one
 * instruction low in a stack's top page). */
static void *stack_make(void)
{
    uint64_t slot = slot_arena_alloc(&kstack_arena);
    if (slot == SLOT_NONE)
        return NULL;
    slots_count(1);
    uintptr_t base = slot_arena_va(&kstack_arena, slot) + PAGE_SIZE;   /* the guard page below */
    for (uint64_t i = 0; i < KSTACK_PAGES; i++) {
        struct frame *f = frame_alloc(FRAME_OWNER_KSTACK);
        if (f == FRAME_NONE) {
            unmap_pages(base, i);
            slot_arena_free(&kstack_arena, slot);
            slots_count(-1);
            return NULL;
        }
        memset(frame_virt(f), 0, PAGE_SIZE);
        kva_map(base + i * PAGE_SIZE, f);
    }
    return (void *)base;
}

void kstack_init(void)
{
    if (thread_cap == 0 || thread_cap > THREADS_MAX)
        panic("kstack: the cap on threads is %lu, not yet fixed or past %lu", thread_cap, THREADS_MAX);
    kstack_slots = thread_cap + KSTACK_BOOT;         /* at most KSTACK_SLOTS_MAX: the arrays hold it */
    uintptr_t stretch = kva_alloc(kstack_slots * KSTACK_SLOT_PAGES);
    if (stretch == 0)
        panic("kstack: no stretch of the area for %lu stacks", kstack_slots);
    slot_arena_init(&kstack_arena, stretch, KSTACK_SLOT_PAGES * PAGE_SIZE, kstack_slots,
                    kstack_arena_next, kstack_arena_in);
    adaptive_acquire(&kva_lock);                     /* the stretch's page tables now: a stack made later, on a
                                                        clone's behalf, never wants a frame for one (PLAN.md, m3) */
    mmu_kva_tables(stretch, kstack_slots * KSTACK_SLOT_PAGES);
    adaptive_release(&kva_lock);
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

/* The slot whose stack is at b, which is a slot's address and a page:
 * (b - PAGE_SIZE - base) / size + 1; anything else panics. */
static uint64_t stack_slot(uintptr_t b)
{
    uintptr_t base = kstack_arena.base;
    uint64_t size = kstack_arena.size;
    if (b < base + PAGE_SIZE || (b - PAGE_SIZE - base) % size != 0 ||
        (b - PAGE_SIZE - base) / size >= kstack_arena.count)
        panic("kstack_free: %lx is not a stack", b);
    return (b - PAGE_SIZE - base) / size + 1;
}

void kstack_free(void *base)
{
    uintptr_t b = (uintptr_t)base;
    uint64_t slot = stack_slot(b);
    unmap_pages(b, KSTACK_PAGES);
    slot_arena_free(&kstack_arena, slot);
    slots_count(-1);
}
