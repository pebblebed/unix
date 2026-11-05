/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Address spaces as objects; vm/space.h. Trusted C: a space is a root
 * page from the frame allocator, its kernel half the kernel root's
 * top-level entries (mmu_root_init), its user half empty until the
 * emitted vm code maps into it (PLAN.md, item 9, stage B), and the CPU
 * set the HAL's space_switch keeps. vm/INVARIANTS.md, "Address
 * spaces". */
#include <stdint.h>
#include "vm/space.h"
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/mmu.h"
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
    S->cpus = 0;
    S->root_frame = f;
    S->lock = (struct adaptive)ADAPTIVE_INIT;
    S->op.n = 0;
    for (unsigned i = 0; i < SPACE_RUN_MAX; i++)
        S->op.frame[i] = FRAME_NONE;
    return S;
}

void space_destroy(struct space *S)
{
    if (S->root_frame == FRAME_NONE)
        panic("space_destroy: the kernel space");
    if (__atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE) != 0)
        panic("space_destroy: a cpu has root %lx loaded", S->root);
    pte_t *root = frame_virt(S->root_frame);
    uint64_t split = pt_index(USER_TOP, 3);
    for (uint64_t i = 0; i < split; i++)
        if (pte_read(&root[i]) != 0)
            panic("space_destroy: root %lx still maps its user half", S->root);
    memset(root, 0, PAGE_SIZE);                       /* a free page has no entries */
    frame_free(S->root_frame);
    kfree(S);
}
