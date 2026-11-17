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
/* Software, a user leaf with P and KEPT clear: an untouched page of
 * private anonymous memory (vm/space.c, "Untouched pages"; PLAN.md,
 * m5b). It names no frame: the word is PTE_LAZY and, from bit
 * PTE_LAZY_SHIFT, the permission the page takes at its first touch
 * (a SPACE_PROT_ code other than COW). To the walker it is not
 * present, whatever its other bits, and nothing is cached for it
 * (arch/x86_64/INVARIANTS.md, "A not-present entry is never
 * cached"); to vm/tlb.lean it is an empty entry. A leaf that is
 * mapped or untouched is the program's page: PTE_HELD. */
#define PTE_LAZY (UINT64_C(1) << 11)
#define PTE_LAZY_SHIFT 12
#define PTE_HELD (PTE_MAPPED | PTE_LAZY)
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

/* A space's user half is walked two ways (PLAN.md, m3): by the
 * callers that ask, with a walk that reads and writes nothing, and by
 * the callers that map, with a walk that makes the tables above a
 * leaf entry or fails with nothing made. Tables are user-accessible
 * non-leaf entries, frames of owner FRAME_OWNER_PT zeroed before they
 * are linked, and are freed by mmu_user_free, all of them, or one
 * by one when empty (mmu_utables_detach, below). Every walk is
 * called under the space's lock (vm/space.c and the emitted
 * vm/space_vm.c are the callers), thread context. */
struct space;
struct frame;

/* The walk that asks. From *va, a page of the user half below end
 * (end at most USER_TOP): the leaf entry of the first page at or
 * after *va whose entry names a frame or is an untouched page's
 * (PTE_HELD), *va moved to that page; or NULL, *va moved past everything the walk found empty: an
 * absent entry's whole span at whatever level it is absent, in one
 * step. NULL with *va below end means a table was scanned to its end
 * and the caller asks again from *va; NULL with *va at or past end
 * means no page of [*va, end) is mapped. It writes nothing and takes
 * no frame, and reads at most 4 * PT_ENTRIES entries a call. */
pte_t *mmu_upte_seek(struct space *S, uintptr_t *va, uintptr_t end);

/* The leaf entry of page va if every table above it exists, else
 * NULL, by reading: nothing is written and no frame taken. The entry
 * may be empty. */
pte_t *mmu_upte_look(struct space *S, uintptr_t va);

/* The tables that would have to be made for every page of [va, end)
 * to have a leaf entry, counted by reading: an absent entry's by
 * arithmetic, so the cost is the tables present under the range, not
 * its length. Writes nothing. */
uint64_t mmu_user_tables_missing(struct space *S, uintptr_t va, uintptr_t end);

/* The walk that makes. The tables above page va's leaf entry (at
 * most three), each from *spare (a chain through frame->vnext; a
 * frame used is taken off it) while it has one and from the frame
 * allocator after; spare may be NULL. True with every table above
 * the entry present. False when a frame was wanted and not had: then
 * no entry was written, no table made, and the frames this call took
 * are back with the allocator. */
bool mmu_upte_make(struct space *S, uintptr_t va, struct frame **spare);

/* The leaf entry for a page of a space's user half, for a caller
 * about to write or clear it (the emitted vm/space_vm.c): the tables
 * above it are there already, the page being mapped (the unmap, the
 * protect) or reserved by the caller before its space_map
 * (vm/space.h, space_reserve), and then this makes nothing. Where
 * they are not it makes them as mmu_upte_make does and panics if no
 * frame is to be had: reached only by a caller that did not reserve,
 * which no path from user space is (PLAN.md, m3). va is below
 * USER_TOP and page aligned. */
pte_t *mmu_upte(struct space *S, uintptr_t va);

/* The first page table at or after *va below end (end at most
 * USER_TOP), by reading: true with *va a page of its span; false
 * with *va moved past everything the walk found absent, an absent
 * entry's whole span in one step, as mmu_upte_seek moves it (false
 * with *va below end: a table was read to its end, ask again). It
 * writes nothing and reads at most 3 * PT_ENTRIES entries a call. */
bool mmu_utable_seek(struct space *S, uintptr_t *va, uintptr_t end);

/* Detach the empty page tables of [va, end) (PLAN.md, m3b). For
 * each page table whose span meets the range and whose every word
 * is zero (no entry of any kind: mapped, kept with no access,
 * untouched): the entry above it is cleared and its frame put on
 * the chain *gone (through frame->vnext); if that leaves the table
 * above with every word zero, the same for it, and for the one
 * above that; never the root. Returns the tables detached. Nothing
 * is freed and nothing flushed: a CPU with the space loaded may
 * still hold a paging-structure entry for a table on the chain, so
 * the caller flushes the space's set before a frame of the chain
 * goes back (vm/space_prims.h, space_tables_detach and
 * space_tables_free; vm/tlb.lean's unmap of a table's entry and its
 * done). Under the space's lock. It reads PT_ENTRIES words a table
 * it looks at, at most three tables a page table of the range: the
 * caller bounds the range (vm/space.c, space_trim_range). */
uint64_t mmu_utables_detach(struct space *S, uintptr_t va, uintptr_t end, struct frame **gone);

/* Free a user half as it stands: every table page below the root's
 * user entries (zeroed, then to the frame allocator) and every frame
 * they map (to the allocator as is), the root's user entries zero
 * after. An untouched page's entry (PTE_LAZY) names no frame and
 * goes with its table's zeroing. The caller knows no CPU has the root loaded and nothing else
 * walks it (vm/space_vm.c's destroy, under the space's lock, the set
 * empty). Thread context. */
void mmu_user_free(pte_t *root);

/* Call fn(va, entry, arg) for every leaf of the user half below
 * root that is mapped (present or kept) or untouched (PTE_HELD), in
 * address order. The caller keeps the half still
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

/* The tables of [va, va + npages pages) of the kernel virtual area,
 * made now: mmu_kpte of each afterwards makes nothing, so a mapping
 * there never waits on, or panics for, a table's frame. For a stretch
 * the area holds for good, at boot (the kernel stacks', the
 * descriptor tables'), under kva_lock as mmu_kpte's callers are;
 * panics if memory is short, as boot does. */
void mmu_kva_tables(uintptr_t va, uint64_t npages);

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

/* Drop every pair on this CPU, global ones included (CR4.PGE off
 * and on). tlb.lean: `evict`. */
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
 * ccb.space is that space and CR3 its root. Emitted: vm/space_switch.c
 * (vm/space_switch.lean; its theorems vm/space_switch_thm.lean, the
 * masked stretch's bound vm/space_switch_masked.lean). */
struct space;
void space_switch(struct space *T);

/* The fence between an initiator's entry write and its read of the
 * CPU set (tlb.lean: `unmap` before `snapshot`): the write is visible
 * to every CPU before the read is made. */
void tlb_unmap_fence(void);
