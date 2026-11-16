/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Address spaces as objects; vm/space.h. Trusted C: a space is a root
 * page from the frame allocator, its kernel half the kernel root's
 * top-level entries (mmu_root_init), its user half empty until the
 * emitted vm code maps into it, and the CPU set the HAL's space_switch
 * keeps. space_create is tlb.lean's create (a root with no parent and
 * an empty user half) and the map of the half's table, which the HAL
 * makes lazily; the destroy is emitted (vm/space_vm.c, space_destroy)
 * and calls the two trusted frees below. vm/INVARIANTS.md, "Address
 * spaces". */
#include <stdbool.h>
#include <stdint.h>
#include "vm/space.h"
#include "vm/space_prims.h"
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/mmu.h"
#include "concurrency/xcall.h"
#include "memory_management/page_alloc/frame.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"
#include "lib/panic.h"

struct space *space_create(void)
{
    struct space *S = kmalloc(sizeof *S);
    if (S == NULL)
        return NULL;
    struct frame *f = frame_alloc(FRAME_OWNER_PT);
    if (f == FRAME_NONE) {
        kfree(S);
        return NULL;
    }
    pte_t *root = frame_virt(f);
    mmu_root_init(root);
    S->root = frame_phys(f);
    S->refs = 1;
    S->cpus = 0;
    S->root_frame = f;
    S->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_SPACE);
    S->op.n = 0;
    for (unsigned i = 0; i < SPACE_RUN_MAX; i++)
        S->op.frame[i] = FRAME_NONE;
    return S;
}

void space_evict(struct space *S)
{
    xcall(XCALL_SPACE_LEAVE, (uint64_t)S, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
}

struct space *space_get(struct space *S)
{
    __atomic_fetch_add(&S->refs, 1, __ATOMIC_ACQ_REL);
    return S;
}

void space_put(struct space *S)
{
    if (__atomic_fetch_sub(&S->refs, 1, __ATOMIC_ACQ_REL) != 1)
        return;
    space_evict(S);
    space_destroy(S);
}

/* The entry word of user page va of S, read under S's lock by the
 * walk that makes nothing: 0 where the page has no entry or no table
 * (PLAN.md, m3). */
static pte_t entry_word(struct space *S, uintptr_t va)
{
    adaptive_acquire(&S->lock);
    pte_t *e = mmu_upte_look(S, va);
    pte_t x = e != NULL ? pte_read(e) : 0;
    adaptive_release(&S->lock);
    return x;
}

struct frame *space_lookup(struct space *S, uintptr_t va, uint64_t *prot)
{
    pte_t x = entry_word(S, va);
    if ((x & PTE_MAPPED) == 0)
        return FRAME_NONE;
    *prot = space_prot(x);
    if (*prot == SPACE_PROT_COW)
        *prot = SPACE_PROT_W;                        /* what the page is to its program */
    return space_frame(x);
}

uintptr_t space_next_mapped(struct space *S, uintptr_t va, uintptr_t end)
{
    while (va < end) {
        adaptive_acquire(&S->lock);
        pte_t *e = mmu_upte_seek(S, &va, end);       /* one section: at most 4 * PT_ENTRIES entries read */
        adaptive_release(&S->lock);
        if (e != NULL)
            return va;
    }
    return end;
}

bool space_reserve(struct space *S, uintptr_t va, uint64_t n)
{
    uintptr_t end = va + n * PAGE_SIZE;
    uint64_t need = 0;
    for (uintptr_t p = va, q; p < end; p = q) {      /* count, a section a GB: one directory's entries */
        q = (p | (((uintptr_t)1 << HUGE_SHIFT) - 1)) + 1;
        if (q > end)
            q = end;
        adaptive_acquire(&S->lock);
        need += mmu_user_tables_missing(S, p, q);
        adaptive_release(&S->lock);
    }
    if (need == 0)
        return true;                                 /* and they stay: only the destroy frees a table */
    if (need > frame_count)
        return false;                                /* more tables than the machine has frames */
    struct frame *spare = FRAME_NONE;                /* every frame first, so a failure has linked nothing */
    bool ok = true;
    for (uint64_t i = 0; ok && i < need; i++) {
        struct frame *f = frame_alloc(FRAME_OWNER_PT);
        if (f == FRAME_NONE) {
            ok = false;
        } else {
            f->vnext = spare;
            spare = f;
        }
    }
    /* Link, a section a page table's span. The count was of tables
     * missing then, and none goes missing after (only the destroy
     * frees one), so the spares suffice; another mapper of S making
     * some of them meanwhile only leaves spares over. */
    for (uintptr_t p = va; ok && p < end; p = (p | (LARGE_SIZE - 1)) + 1) {
        adaptive_acquire(&S->lock);
        ok = mmu_upte_make(S, p, &spare);
        adaptive_release(&S->lock);
    }
    while (spare != FRAME_NONE) {
        struct frame *next = spare->vnext;
        frame_free(spare);
        spare = next;
    }
    return ok;
}

/* --- Copy-on-write (PLAN.md, item 9) --------------------------------
 *
 * A frame mapped in more than one space is held by each mapping
 * (frame_share, frame_drop: memory_management/page_alloc/share.lean),
 * and is writable in none: a writable page shared by a fork goes to
 * SPACE_PROT_COW in the parent, under the narrowing's protocol, and
 * is mapped SPACE_PROT_COW in the child. A write fault on such a page
 * makes it private: the sole holder's entry goes back to writable
 * (a widening, no flush); a sharer gets a copy in a fresh frame, the
 * old translation flushed from the space's set before the new one is
 * written, and its reference to the old frame dropped after.
 *
 * The fault's step and the fork's are each one section of the space's
 * lock, so a fault's "sole, so writable" and a fork's "share" of one
 * page never interleave. They write entries by hand, with the
 * protocols of the emitted code (space_vm.c: the narrowing of
 * space_protect, the batch of one of space_unmap_run, the store of
 * space_map), and are trusted until space.lean emits them
 * (arch/x86_64/INVARIANTS.md, "vm/space.c"). */

static bool fault_allowed(uint64_t prot, uint64_t kind)
{
    if (kind & SPACE_FAULT_WRITE)
        return prot == SPACE_PROT_W;
    if (kind & SPACE_FAULT_EXEC)
        return prot == SPACE_PROT_X;
    return prot != SPACE_PROT_NONE;
}

bool space_fault(struct space *S, uintptr_t va, uint64_t kind)
{
    if (va >= USER_TOP)
        return false;                                /* the kernel half is nobody's to fault in */
    adaptive_acquire(&S->lock);
    pte_t *e = mmu_upte_look(S, va);                 /* a fault makes no table: it asks */
    pte_t x = e != NULL ? pte_read(e) : 0;
    if ((x & PTE_MAPPED) == 0) {
        adaptive_release(&S->lock);
        return false;
    }
    uint64_t prot = space_prot(x);
    if (prot != SPACE_PROT_COW || !(kind & SPACE_FAULT_WRITE)) {
        adaptive_release(&S->lock);
        if (prot == SPACE_PROT_COW)
            prot = SPACE_PROT_R;
        return fault_allowed(prot, kind);            /* a stale pair, or another thread got here first */
    }
    struct frame *f = space_frame(x);
    if (frame_sole(f)) {
        pte_write(e, space_word(f, SPACE_PROT_W));   /* tlb.lean's widen: no flush */
        adaptive_release(&S->lock);
        return true;
    }
    struct frame *n = frame_alloc(FRAME_OWNER_USER);
    if (n == FRAME_NONE) {
        adaptive_release(&S->lock);
        return false;
    }
    memcpy(frame_virt(n), frame_virt(f), FRAME_SIZE);        /* f is writable nowhere: its bytes stand still */
    pte_write(e, 0);                                         /* unmap: the batch of one */
    tlb_unmap_fence();
    xcall2(XCALL_TLB_FLUSH, va, 1, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
    pte_write(e, space_word(n, SPACE_PROT_W));               /* map: the entry was empty, no flush */
    adaptive_release(&S->lock);
    frame_drop(f);                                           /* after the shootdown: this mapping's reference */
    return true;
}

bool space_fault_in(struct space *S, uintptr_t va, uint64_t n)
{
    bool all = true;
    uintptr_t end = va + n;
    if (end < va || end > USER_TOP)
        return false;
    for (uintptr_t p = va & ~(uintptr_t)(PAGE_SIZE - 1); p < end; p += PAGE_SIZE)
        if (!space_fault(S, p, SPACE_FAULT_WRITE))
            all = false;
    return all;
}

/* A mapped page whose frame another space maps too: the unmap's
 * protocol on the one entry, by hand, and this mapping's reference
 * dropped after the shootdown. Not space_unmap_run: its chain is
 * linked through frame->vnext, a word of the frame, which two spaces
 * unmapping one frame under their two locks would both write. */
static void unmap_shared_page(struct space *S, uintptr_t va)
{
    adaptive_acquire(&S->lock);
    pte_t *e = mmu_upte_look(S, va);
    pte_t x = e != NULL ? pte_read(e) : 0;
    if ((x & PTE_MAPPED) == 0) {
        adaptive_release(&S->lock);
        return;
    }
    struct frame *f = space_frame(x);
    pte_write(e, 0);
    tlb_unmap_fence();
    xcall2(XCALL_TLB_FLUSH, va, 1, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
    adaptive_release(&S->lock);
    frame_drop(f);
}

void space_unmap_pages(struct space *S, uintptr_t va, uint64_t n)
{
    uintptr_t end = va + n * PAGE_SIZE, p = va;
    /* From mapped page to mapped page: what lies between is passed a
     * missing table's span at a step, so the cost is the tables and
     * the mappings under the range, not its length (PLAN.md, m3). */
    while ((p = space_next_mapped(S, p, end)) < end) {
        uint64_t prot;
        struct frame *f = space_lookup(S, p, &prot);
        if (f == FRAME_NONE) {
            p += PAGE_SIZE;
            continue;
        }
        if (!frame_sole(f)) {
            unmap_shared_page(S, p);
            p += PAGE_SIZE;
            continue;
        }
        uint64_t run = 1;                            /* a run of pages whose frames are this space's alone */
        while (p + run * PAGE_SIZE < end && run < SPACE_RUN_MAX) {
            struct frame *g = space_lookup(S, p + run * PAGE_SIZE, &prot);
            if (g == FRAME_NONE || !frame_sole(g))
                break;
            run++;
        }
        struct frame *chain = space_unmap_run(S, p, run);
        while (chain != FRAME_NONE) {
            struct frame *next = chain->vnext;
            frame_drop(chain);
            chain = next;
        }
        p += run * PAGE_SIZE;
    }
}

void space_protect_user(struct space *S, uintptr_t va, uint64_t prot)
{
    if (prot == SPACE_PROT_W) {
        pte_t x = entry_word(S, va);
        if ((x & PTE_MAPPED) != 0 && !frame_sole(space_frame(x)))
            prot = SPACE_PROT_COW;                   /* shared: writable on its first write */
    }
    space_protect(S, va, prot);
}


struct fork_walk {
    struct space *from;
    struct space *to;
    bool short_of;                                   /* no frame for a table of the child's: the fork fails */
};

/* One page of a fork: the parent's entry read again under its lock
 * (the walk read it under none), narrowed to copy-on-write if it is
 * writable, and the frame shared, in one section; then the same frame
 * mapped in the child with the same code. The narrowing is tlb.lean's
 * `narrow` as the emitted space_protect runs it: the store, the fence,
 * one cross-call over the parent's set; when it returns no CPU of the
 * parent holds the page writable, and only then does a second mapping
 * of the frame exist. */
static void fork_page(uintptr_t va, pte_t seen, void *arg)
{
    struct fork_walk *w = arg;
    struct space *S = w->from;
    (void)seen;
    /* The child's tables for this page before anything is shared, and
     * before the parent's lock (the two are one class): space_map
     * below then makes none. */
    if (w->short_of || !space_reserve(w->to, va, 1)) {
        w->short_of = true;
        return;
    }
    adaptive_acquire(&S->lock);
    pte_t *e = mmu_upte_look(S, va);
    pte_t x = e != NULL ? pte_read(e) : 0;
    if ((x & PTE_MAPPED) == 0) {
        adaptive_release(&S->lock);
        return;
    }
    struct frame *f = space_frame(x);
    uint64_t prot = space_prot(x);
    if (prot == SPACE_PROT_W) {
        prot = SPACE_PROT_COW;
        pte_write(e, space_word(f, prot));
        tlb_unmap_fence();
        xcall2(XCALL_TLB_FLUSH, va, 1, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
    }
    frame_share(f);                                  /* the child's mapping's reference */
    adaptive_release(&S->lock);
    space_map(w->to, va, f, prot);                   /* a kept page is shared kept */
}

struct space *space_fork(struct space *S)
{
    struct space *to = space_create();
    if (to == NULL)
        return NULL;
    struct fork_walk w = { .from = S, .to = to, .short_of = false };
    mmu_user_walk((pte_t *)phys_to_virt(S->root), fork_page, &w);
    if (w.short_of) {
        /* What the child shares goes back with it: no CPU ever loaded
         * it, so the last put's eviction calls nobody and the destroy
         * drops each mapping's reference. A page of S narrowed to
         * copy-on-write for it is S's alone again and writable at its
         * next write fault. */
        space_put(to);
        return NULL;
    }
    return to;
}

void space_half_free(struct space *S)
{
    mmu_user_free(frame_virt(S->root_frame));
}

void space_root_free(struct space *S)
{
    pte_t *root = frame_virt(S->root_frame);
    uint64_t split = pt_index(USER_TOP, 3);
    for (uint64_t i = 0; i < split; i++)
        if (pte_read(&root[i]) != 0)
            panic("space_destroy: root %lx still maps its user half", S->root);
    memset(root, 0, PAGE_SIZE);                       /* a free page has no entries */
    frame_free(S->root_frame);
    kfree(S);
}
