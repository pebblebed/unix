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
    S->lock = (struct adaptive)ADAPTIVE_INIT;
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

struct frame *space_lookup(struct space *S, uintptr_t va, uint64_t *prot)
{
    adaptive_acquire(&S->lock);
    pte_t x = pte_read(mmu_upte(S, va));
    adaptive_release(&S->lock);
    if ((x & PTE_P) == 0)
        return FRAME_NONE;
    *prot = ((x & PTE_RW) ? SPACE_PROT_W : 0) | ((x & PTE_NX) ? 0 : SPACE_PROT_X);
    return space_frame(x);
}

struct fork_walk {
    struct space *to;
    bool ok;
};

static void fork_page(uintptr_t va, pte_t x, void *arg)
{
    struct fork_walk *w = arg;
    if (!w->ok)
        return;
    struct frame *f = frame_alloc(FRAME_OWNER_USER);
    if (f == FRAME_NONE) {
        w->ok = false;
        return;
    }
    memcpy(frame_virt(f), frame_virt(space_frame(x)), FRAME_SIZE);
    uint64_t prot = ((x & PTE_RW) ? SPACE_PROT_W : 0) | ((x & PTE_NX) ? 0 : SPACE_PROT_X);
    space_map(w->to, va, f, prot);
}

struct space *space_fork(struct space *S)
{
    struct space *to = space_create();
    if (to == NULL)
        return NULL;
    struct fork_walk w = { .to = to, .ok = true };
    mmu_user_walk((pte_t *)phys_to_virt(S->root), fork_page, &w);
    if (!w.ok) {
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
