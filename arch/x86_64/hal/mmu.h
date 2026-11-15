/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Paging on x86_64: the kernel's page tables, and the HAL's TLB
 * primitives as vm/tlb.lean specifies them (vm/INVARIANTS.md,
 * "Relies"). Trusted; axioms in arch/x86_64/INVARIANTS.md
 * ("hal/mmu.c", "hal/mmu_prims.h"). The emitted vm code, when it
 * arrives, calls these and nothing lower. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/page.h"

/* A page-table entry is a hardware word, not an index. */
typedef uint64_t pte_t;

#define PTE_P    (UINT64_C(1) << 0)     /* present */
#define PTE_RW   (UINT64_C(1) << 1)     /* writable */
#define PTE_US   (UINT64_C(1) << 2)     /* user accessible */
#define PTE_PWT  (UINT64_C(1) << 3)
#define PTE_PCD  (UINT64_C(1) << 4)     /* cache disabled */
#define PTE_A    (UINT64_C(1) << 5)
#define PTE_D    (UINT64_C(1) << 6)
#define PTE_PS   (UINT64_C(1) << 7)     /* large page, at the second and third levels */
#define PTE_G    (UINT64_C(1) << 8)     /* global: survives a root load */
#define PTE_KEPT (UINT64_C(1) << 9)     /* software, a user leaf with P clear: the frame is kept
                                           and the page allows nothing (mprotect's PROT_NONE;
                                           vm/space_prot.lean). Bits 9 to 11 are ignored by
                                           the walker whatever P is */
/* A user leaf that names a frame: present, or kept with no access. */
#define PTE_COW  (UINT64_C(1) << 10)    /* software, a read-only user leaf: copy-on-write. The frame
                                          may be shared with another space; a write fault is
                                          answered with a private copy (vm/space.h, SPACE_PROT_COW) */
#define PTE_MAPPED (PTE_P | PTE_KEPT)
#define PTE_NX   (UINT64_C(1) << 63)    /* no execute (EFER.NXE is on) */
#define PTE_ADDR UINT64_C(0x000ffffffffff000)

/* The index of va at level l: 3 is the top level, 0 the leaf table.
 * The sizes (PAGE_SHIFT, PT_INDEX_BITS, PT_ENTRIES, LARGE_SIZE) are
 * page.h's. */
static inline uint64_t pt_index(uintptr_t va, unsigned l)
{
    return (va >> PAGE_LEVEL_SHIFT(l)) & (PT_ENTRIES - 1);
}

/* --- The kernel tables -------------------------------------------- */

/* Boot CPU, once, before anything calls phys_to_virt: build the kernel
 * root (the image window, the first GB of the direct map, the kernel
 * virtual area's second-level table) in static pages, turn on global
 * pages and no-execute, and load it: this CPU joins kernel_space. The
 * boot tables of boot.S are then used only by the trampoline. */
void mmu_init_boot(void);

/* Boot CPU, after boot_mem_init and before boot_mem_release: extend
 * the direct map to cover physical addresses below phys_end with
 * second-level tables from the boot allocator. */
void mmu_physmap_extend(uint64_t phys_end);

/* Every other CPU, after cpu_init_percpu (the IPI that will reach it
 * needs its APIC) and before anything calls phys_to_virt on it: global
 * pages and no-execute on, then space_switch to kernel_space. */
void mmu_init_cpu(void);

/* A new space's root page: the user half (entries below USER_TOP)
 * empty, the kernel half a copy of the kernel root's top-level
 * entries, which are fixed at boot (PLAN.md, decision 4 of 2026-11-02),
 * so every kernel mapping change is visible through it. root is a
 * zeroed, page-aligned page of the caller's. */
void mmu_root_init(pte_t *root);

/* The leaf entry for a page of a space's user half, making the tables
 * below the root from the frame allocator (zeroed before they are
 * linked; owner FRAME_OWNER_PT; user-accessible) if they do not
 * exist. Thread context; callers serialise under the space's lock
 * (vm/space.c is the caller). va is below USER_TOP and page aligned. */
struct space;
pte_t *mmu_upte(struct space *S, uintptr_t va);

/* Free a user half as it stands: every table page below the root's
 * user entries (zeroed, then to the frame allocator) and every frame
 * they map (to the allocator as is), the root's user entries zero
 * after. The caller knows no CPU has the root loaded and nothing else
 * walks it (vm/space_vm.c's destroy, under the space's lock, the set
 * empty). Thread context. */
void mmu_user_free(pte_t *root);

/* Call fn(va, entry, arg) for every present leaf of the user half
 * below root, in address order. The caller keeps the half still
 * meanwhile (vm/space.c's fork). Thread context. */
void mmu_user_walk(pte_t *root, void (*fn)(uintptr_t va, pte_t entry, void *arg), void *arg);

/* Whether CR4.SMEP and CR4.SMAP are on (every CPU alike; set by the
 * boot CPU's mmu_init_boot and confirmed by each mmu_init_cpu). With
 * SMAP on, ring 0 reaches a user-accessible page only between stac
 * and clac: the copy primitive's sites (hal/uaccess_site.S), and the
 * entry code clears AC on every entry from ring 3 (hal/entry.S). A
 * byte, since the assembly reads it. */
extern uint8_t smap_enabled, smep_enabled;

/* --- Entries ------------------------------------------------------ */

/* The leaf entry for a page of the kernel virtual area, making the
 * tables down to it from the frame allocator (zeroed before they are
 * linked; owner FRAME_OWNER_PT) if they do not exist. Thread context,
 * since frame_alloc may block; callers serialise under kva_lock, since
 * the creation is read-allocate-link (vm/kva.c is the caller). va is
 * in [KVA_BASE, KVA_BASE + KVA_SIZE) and page aligned. */
pte_t *mmu_kpte(uintptr_t va);

/* Reading and writing an entry: the table word is shared with every
 * CPU's page walker, which reads it as ordinary memory. A write is one
 * aligned store, so a walker sees the old or the new word. tlb.lean:
 * `map` and `unmap` write `mem`. */
static inline pte_t pte_read(const pte_t *e) { return __atomic_load_n(e, __ATOMIC_RELAXED); }
static inline void pte_write(pte_t *e, pte_t v) { __atomic_store_n(e, v, __ATOMIC_RELAXED); }

/* --- The HAL's TLB primitives (vm/INVARIANTS.md, "Relies") --------- */

/* On return this CPU holds no cached pair for va's page: not its
 * translation and not a paging-structure entry on its path.
 * tlb.lean: `ack` for the calling CPU. Any context. */
void tlb_flush_local(uintptr_t va);

/* The same for every page of the run [va, va + npages pages): one
 * INVLPG per page up to TLB_FLUSH_RUN_MAX pages, a full flush beyond
 * (allowed: `evict` drops more). tlb.lean: `ack` of an operation
 * whose paths are the run's pages. Any context. */
#define TLB_FLUSH_RUN_MAX 32
void tlb_flush_local_run(uintptr_t va, uint64_t npages);

/* Drop every non-global pair on this CPU (a root reload), or every
 * pair including global ones (CR4.PGE off and on). tlb.lean: `evict`. */
void tlb_flush_local_nonglobal(void);
void tlb_flush_local_all(void);

/* tlb.lean's `join` then `load`: this CPU's bit in S's set is visible
 * to every CPU before this CPU can derive anything from S's root
 * (the membership store is a locked instruction and the root load is
 * serializing), the load drops every non-global pair, and the CPU
 * then leaves the set of the space it was in. Also sets this CPU's
 * bit in kernel_cpus. Preemption disabled or interrupts masked: the
 * CPU must not change under the caller. The body masks interrupts
 * itself, from its read of ccb.space to the leave, so that to this
 * CPU's interrupt handlers (the cross-call's stub) a switch is one
 * step: outside it, this CPU's bit is in a space's set exactly when
 * ccb.space is that space and CR3 its root. */
struct space;
void space_switch(struct space *S);

/* The fence between an initiator's entry write and its read of the
 * CPU set (tlb.lean: `unmap` before `snapshot`): the write is visible
 * to every CPU before the read is made. */
void tlb_unmap_fence(void);
