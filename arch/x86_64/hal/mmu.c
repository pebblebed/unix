/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel's page tables and the TLB primitives; arch/x86_64/hal/mmu.h.
 * Trusted; axioms in arch/x86_64/INVARIANTS.md ("hal/mmu.c").
 *
 * The kernel half is three windows, one top-level entry each
 * (boot/layout.h): the image window (entry 511), the direct map
 * (entry 256) and the kernel virtual area (entry 257). Their
 * second-level tables are static pages filled here at boot, and the
 * top-level entries that name them are written once and never again:
 * a user root, when there is one, copies the kernel half's top-level
 * entries and so sees every later kernel mapping change, which is a
 * write below the top level (vm/INVARIANTS.md, "Root"; PLAN.md,
 * decision 4 of 2026-11-02). The image window and the direct map are
 * 2 MB global pages; the kernel virtual area is 4 KB pages whose
 * tables come from the frame allocator as needed. */
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/mmu.h"
#include "arch/x86_64/hal/mmu_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "memory_management/boot_alloc.h"
#include "memory_management/page_alloc/frame.h"
#include "scheduler/ccb.h"
#include "threads/thread_prims.h"
#include "vm/space.h"
#include "lib/panic.h"
#include "lib/string.h"

#define EFER_NXE  (UINT64_C(1) << 11)

#define PML4_PHYSMAP pt_index(PHYSMAP_BASE, 3)   /* 256 */
#define PML4_KVA     pt_index(KVA_BASE, 3)       /* 257 */
#define PML4_IMAGE   pt_index(KERNEL_VMA, 3)     /* 511 */

#define TABLE_FLAGS  (PTE_P | PTE_RW)            /* a non-leaf entry */
#define LARGE_FLAGS  (PTE_P | PTE_RW | PTE_PS | PTE_G)

struct space kernel_space;
uint64_t kernel_cpus;
uint8_t smap_enabled, smep_enabled;

/* The static tables. The direct map's second-level table covers 512
 * GB; its third-level tables are one per GB of memory present: the
 * first is static (the boot allocator's pages are in the first GB),
 * the rest come from the boot allocator (mmu_physmap_extend). */
static _Alignas(PAGE_SIZE) pte_t kernel_pml4[PT_ENTRIES];
static _Alignas(PAGE_SIZE) pte_t image_pdpt[PT_ENTRIES];
static _Alignas(PAGE_SIZE) pte_t image_pd[PT_ENTRIES];
static _Alignas(PAGE_SIZE) pte_t physmap_pdpt[PT_ENTRIES];
static _Alignas(PAGE_SIZE) pte_t physmap_pd0[PT_ENTRIES];
static _Alignas(PAGE_SIZE) pte_t kva_pdpt[PT_ENTRIES];

static uint64_t physmap_end;                     /* physical bytes the direct map covers */

static uint64_t static_phys(const void *table)
{
    return kernel_virt_to_phys((uintptr_t)table);
}

/* 512 large pages from phys, a GB of direct map or image window. */
static void fill_large(pte_t *pd, uint64_t phys, pte_t extra)
{
    for (unsigned i = 0; i < PT_ENTRIES; i++)
        pd[i] = (phys + (uint64_t)i * LARGE_SIZE) | LARGE_FLAGS | extra;
}

static void enable_features(void)
{
    wrmsr(IA32_EFER, rdmsr(IA32_EFER) | EFER_NXE);  /* before any entry with PTE_NX is walked */
    uint64_t cr4 = read_cr4() | CR4_PGE;
    if (cpuid(0, 0).eax >= 7) {
        uint32_t ebx = cpuid(7, 0).ebx;
        if (ebx & CPUID7_EBX_SMEP) {
            cr4 |= CR4_SMEP;
            smep_enabled = 1;
        }
        if (ebx & CPUID7_EBX_SMAP) {
            cr4 |= CR4_SMAP;
            smap_enabled = 1;                     /* read by the user-access site and the entry code */
        }
    }
    write_cr4(cr4);
    /* CR0.WP: ring 0 honours a read-only entry as ring 3 does, so the
     * kernel's own write to a copy-on-write user page faults at its
     * user-access site and is answered there, never made through to a
     * frame another space maps (arch/x86_64/INVARIANTS.md, "hal/mmu.c"). */
    write_cr0(read_cr0() | CR0_WP);
}

void mmu_init_boot(void)
{
    /* The image window: physical 0..1 GB at KERNEL_VMA, as the boot
     * tables had it, executable: the image is in it. */
    fill_large(image_pd, 0, 0);
    image_pdpt[pt_index(KERNEL_VMA, 2)] = static_phys(image_pd) | TABLE_FLAGS;
    kernel_pml4[PML4_IMAGE] = static_phys(image_pdpt) | TABLE_FLAGS;

    /* The direct map's first GB, data only. */
    fill_large(physmap_pd0, 0, PTE_NX);
    physmap_pdpt[0] = static_phys(physmap_pd0) | TABLE_FLAGS;
    kernel_pml4[PML4_PHYSMAP] = static_phys(physmap_pdpt) | TABLE_FLAGS;
    physmap_end = UINT64_C(1) << 30;

    /* The kernel virtual area: its second-level table exists from boot
     * so the top-level entry is fixed; everything below is made on
     * demand (mmu_kpte). */
    kernel_pml4[PML4_KVA] = static_phys(kva_pdpt) | TABLE_FLAGS;

    kernel_space.root = static_phys(kernel_pml4);
    enable_features();
    bool was = intr_disable();
    space_switch(&kernel_space);
    intr_set(was);
}

void mmu_physmap_extend(uint64_t phys_end)
{
    if (phys_end > PHYSMAP_MAX)
        phys_end = PHYSMAP_MAX;
    while (physmap_end < phys_end) {
        pte_t *pd = boot_alloc_pages(1);              /* in the first GB: mapped */
        fill_large(pd, physmap_end, PTE_NX);
        physmap_pdpt[pt_index(PHYSMAP_BASE + physmap_end, 2)] =
            virt_to_phys((uintptr_t)pd) | TABLE_FLAGS;
        physmap_end += UINT64_C(1) << 30;
    }
    /* The entries are new, so no CPU holds a pair for them: no flush
     * (vm/INVARIANTS.md: a map needs none). */
}

void mmu_init_cpu(void)
{
    enable_features();
    space_switch(&kernel_space);                      /* interrupts are masked on the AP's boot path */
}

void mmu_root_init(pte_t *root)
{
    uint64_t split = pt_index(USER_TOP, 3);           /* 256 */
    memset(root, 0, split * sizeof(pte_t));
    memcpy(&root[split], &kernel_pml4[split], (PT_ENTRIES - split) * sizeof(pte_t));
}

/* The table below entry e, making it from a zeroed frame if absent;
 * flags are the non-leaf entry's. */
static pte_t *table_below(pte_t *e, pte_t flags)
{
    pte_t v = pte_read(e);
    if (v & PTE_P)
        return (pte_t *)phys_to_virt(v & PTE_ADDR);
    struct frame *f = frame_alloc(FRAME_OWNER_PT);
    if (f == FRAME_NONE)
        panic("mmu: no frame for a page table");
    pte_t *t = frame_virt(f);
    memset(t, 0, PAGE_SIZE);                         /* a free page has no entries */
    pte_write(e, frame_phys(f) | flags);
    return t;
}

pte_t *mmu_upte(struct space *S, uintptr_t va)
{
    if (va >= USER_TOP || (va & (PAGE_SIZE - 1)) != 0)
        panic("mmu_upte: %lx is not a page of the user half", va);
    pte_t *root = (pte_t *)phys_to_virt(S->root);
    pte_t *pdpt = table_below(&root[pt_index(va, 3)], TABLE_FLAGS | PTE_US);
    pte_t *pd = table_below(&pdpt[pt_index(va, 2)], TABLE_FLAGS | PTE_US);
    pte_t *pt = table_below(&pd[pt_index(va, 1)], TABLE_FLAGS | PTE_US);
    return &pt[pt_index(va, 0)];
}

/* Free everything below a non-leaf entry's table at the given level
 * (0: a page table, its entries leaves). */
static void free_below(pte_t *table, unsigned level)
{
    for (unsigned i = 0; i < PT_ENTRIES; i++) {
        pte_t v = table[i];
        if (!(v & (level == 0 ? PTE_MAPPED : PTE_P)))   /* a kept leaf has a frame to free */
            continue;
        struct frame *f = frame_at((v & PTE_ADDR) >> FRAME_SHIFT);
        if (level > 0 && !(v & PTE_PS)) {
            free_below(frame_virt(f), level - 1);
            memset(frame_virt(f), 0, PAGE_SIZE);     /* a free page has no entries */
        }
        table[i] = 0;
        if (level == 0)
            frame_drop(f);                           /* a mapped frame: this mapping's reference (share.c) */
        else
            frame_free(f);
    }
}

void mmu_user_free(pte_t *root)
{
    uint64_t split = pt_index(USER_TOP, 3);
    for (uint64_t i = 0; i < split; i++) {
        pte_t v = root[i];
        if (!(v & PTE_P))
            continue;
        struct frame *f = frame_at((v & PTE_ADDR) >> FRAME_SHIFT);
        free_below(frame_virt(f), 2);
        memset(frame_virt(f), 0, PAGE_SIZE);
        root[i] = 0;
        frame_free(f);
    }
}

static void walk_below(pte_t *table, unsigned level, uintptr_t base,
                       void (*fn)(uintptr_t, pte_t, void *), void *arg)
{
    for (unsigned i = 0; i < PT_ENTRIES; i++) {
        pte_t v = pte_read(&table[i]);
        if (!(v & (level == 0 ? PTE_MAPPED : PTE_P)))   /* a kept leaf is a mapping */
            continue;
        uintptr_t va = base + ((uintptr_t)i << PAGE_LEVEL_SHIFT(level));
        if (level > 0 && !(v & PTE_PS))
            walk_below((pte_t *)phys_to_virt(v & PTE_ADDR), level - 1, va, fn, arg);
        else
            fn(va, v, arg);
    }
}

void mmu_user_walk(pte_t *root, void (*fn)(uintptr_t va, pte_t entry, void *arg), void *arg)
{
    uint64_t split = pt_index(USER_TOP, 3);
    for (uint64_t i = 0; i < split; i++) {
        pte_t v = pte_read(&root[i]);
        if (v & PTE_P)
            walk_below((pte_t *)phys_to_virt(v & PTE_ADDR), 2, i << PAGE_LEVEL_SHIFT(3), fn, arg);
    }
}

pte_t *mmu_kpte(uintptr_t va)
{
    if (va < KVA_BASE || va >= KVA_BASE + KVA_SIZE || (va & (PAGE_SIZE - 1)) != 0)
        panic("mmu_kpte: %lx is not a page of the kernel virtual area", va);
    pte_t *pd = table_below(&kva_pdpt[pt_index(va, 2)], TABLE_FLAGS);
    pte_t *pt = table_below(&pd[pt_index(va, 1)], TABLE_FLAGS);
    return &pt[pt_index(va, 0)];
}

void tlb_flush_local(uintptr_t va)
{
    invlpg(va);
}
void tlb_flush_local_run(uintptr_t va, uint64_t npages)
{
    if (npages > TLB_FLUSH_RUN_MAX) {
        tlb_flush_local_all();
        return;
    }
    for (uint64_t i = 0; i < npages; i++)
        invlpg(va + (i << PAGE_SHIFT));
}

void tlb_flush_local_nonglobal(void)
{
    write_cr3(this_ccb()->space->root);
}

void tlb_flush_local_all(void)
{
    uint64_t cr4 = read_cr4();
    write_cr4(cr4 & ~CR4_PGE);
    write_cr4(cr4);
}

#ifdef SPACE_SWITCH_WIDEN
/* The test-only kernel, build/widen/ (the root Makefile; PLAN.md,
 * v7d): v7b's delay after the root load (PLAN.md, v7b, "FORCED"),
 * on a switch away from a user space with interrupts on at entry.
 * A switch into another user space whose old space's count reached
 * zero during the delay met another CPU's eviction there (the last
 * put's own leave is into the kernel space): counted and printed.
 * Before the leave, this CPU's bit must still be in the old mask:
 * only this CPU clears it, so gone means a handler's nested switch
 * left the space inside this one, and the leave would write a space
 * whose destroy may have run (v7b's second window).
 * SPACE_SWITCH_UNMASKED (build/widen-unmasked/, `make widen-bites`)
 * takes the mask off: the switch as before v7b's mend. Both off in
 * the shipped kernel (arch/x86_64/INVARIANTS.md, hal/mmu.c). */
#include "devices/console/console.h"
#define SPACE_SWITCH_WIDEN_SPIN 20000
static uint64_t widen_met;
#endif

/* Masked from the read of ccb.space to the leave: a cross-call's
 * stub on this CPU (XCALL_SPACE_LEAVE, xcall_handlers.c) never runs
 * between the record of the new space and the bit's leaving the old
 * one's set. Unmasked, it did, under uaccess_enter and under the
 * initiator's own handler, which hold preemption off only: the stub
 * found ccb.space no longer the evicted space, left nothing and
 * acknowledged with this CPU still in the set (space_destroy's
 * panic, "a cpu has root ... loaded"; before the load, with the root
 * still in CR3), or, taken before the record, left for this switch
 * and this switch's AND then wrote a space already freed (PLAN.md,
 * v7b). */
void space_switch(struct space *S)
{
#ifdef SPACE_SWITCH_UNMASKED
    bool was = intr_enabled();
#else
    bool was = intr_disable();
#endif
    struct ccb *c = this_ccb();
    struct space *old = c->space;
    uint64_t bit = UINT64_C(1) << ccb_index(c);
    __atomic_fetch_or(&kernel_cpus, bit, __ATOMIC_SEQ_CST);
    __atomic_fetch_or(&S->cpus, bit, __ATOMIC_SEQ_CST);  /* join: a locked instruction, visible before the load */
    c->space = S;
    write_cr3(S->root);                                   /* load: serializing */
#ifdef SPACE_SWITCH_WIDEN
    bool met = false;
    if (was && old != 0 && old != S && old != &kernel_space)
        for (volatile uint64_t i = 0; i < SPACE_SWITCH_WIDEN_SPIN; i++) {
            __builtin_ia32_pause();
            met |= S != &kernel_space && __atomic_load_n(&old->refs, __ATOMIC_ACQUIRE) == 0;
        }
    if (old != 0 && old != S && !(__atomic_load_n(&old->cpus, __ATOMIC_ACQUIRE) & bit))
        panic("space_switch: cpu %lu left space %lx inside its switch from it; the leave would write a space "
              "perhaps destroyed", ccb_index(c), (uint64_t)old);
#endif
    if (old != 0 && old != S)
        __atomic_fetch_and(&old->cpus, ~bit, __ATOMIC_SEQ_CST);
#ifndef SPACE_SWITCH_UNMASKED
    intr_set(was);
#endif
#ifdef SPACE_SWITCH_WIDEN
    if (met)
        printk("widen: eviction %lu met the switch's window on cpu %lu\n",
               __atomic_add_fetch(&widen_met, 1, __ATOMIC_RELAXED), ccb_index(c));
#endif
}

void tlb_unmap_fence(void)
{
    mfence();
}
