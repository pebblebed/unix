/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted vm/space.c (vm/space.lean names
 * each by the text of its call); arch/x86_64/INVARIANTS.md,
 * "vm/space_prims.h". */
#pragma once
#include <stdint.h>
#include "arch/x86_64/hal/mmu.h"
#include "memory_management/page_alloc/frame.h"
#include "lib/panic.h"
#include "lib/string.h"

/* A user page with prot's permissions (space.h): readable, writable
 * with SPACE_PROT_W, executable with SPACE_PROT_X, never both; or,
 * with SPACE_PROT_NONE, kept with no access: P clear, PTE_KEPT set,
 * the frame named; or, with SPACE_PROT_COW, read-only with PTE_COW
 * set (vm/space_prot.lean, wordOf). space_frame is its inverse on
 * mapped entries. */
static inline pte_t space_word(struct frame *f, uint64_t prot)
{
    if ((prot & SPACE_PROT_W) && (prot & SPACE_PROT_X))
        panic("space_map: a page is writable or executable, not both");
    if (prot & SPACE_PROT_NONE)
        return frame_phys(f) | PTE_KEPT;
    if (prot == SPACE_PROT_COW)
        return frame_phys(f) | PTE_P | PTE_US | PTE_COW | PTE_NX;
    if (prot & SPACE_PROT_COW)
        panic("space_map: copy-on-write is a code of its own");
    pte_t w = frame_phys(f) | PTE_P | PTE_US;
    if (prot & SPACE_PROT_W)
        w |= PTE_RW;
    if (!(prot & SPACE_PROT_X))
        w |= PTE_NX;
    return w;
}

/* The permission code of a mapped user entry, space_word's inverse on
 * the codes it accepts: P clear is SPACE_PROT_NONE; PTE_COW is
 * SPACE_PROT_COW; else the entry's
 * RW bit is SPACE_PROT_W and a clear NX bit is SPACE_PROT_X
 * (vm/space_prot.lean, protOfWord_wordOf; space_lookup uses it). The
 * model reads the code as a Perm by permOfProt (permOfWord_wordOf). */
static inline uint64_t space_prot(pte_t x)
{
    if (!(x & PTE_P))
        return SPACE_PROT_NONE;
    if (x & PTE_COW)
        return SPACE_PROT_COW;
    return ((x & PTE_RW) ? SPACE_PROT_W : 0) | ((x & PTE_NX) ? 0 : SPACE_PROT_X);
}

static inline struct frame *space_frame(pte_t x)
{
    return frame_at((x & PTE_ADDR) >> FRAME_SHIFT);
}

static inline void space_bad_map(void)
{
    panic("space_map: page is mapped already");
}

static inline void space_bad_protect(void)
{
    panic("space_protect: page is not mapped");
}

static inline void space_bad_unmap(void)
{
    panic("space_unmap_run: page is not mapped");
}

static inline void space_bad_run(void)
{
    panic("space_unmap_run: batch longer than SPACE_RUN_MAX");
}

/* The empty page tables of [va, end) detached, onto S's record
 * S->tgone, and their number (hal/mmu.h, mmu_utables_detach:
 * tlb.lean's unmap of each table's entry, the operation the trim's
 * cross-call flushes). The caller holds S's mm lock, which keeps
 * out every mapper of S, between its reserve and its map, and the
 * fork's walk of S's tables, of whichever group on S: the lock is
 * the mm's and a space with a group has one mm (proc/mm.h; PLAN.md,
 * m6). Zero, and nothing detached, unless S has one reference
 * (refs == 1, read here under S's lock): the mm's is the one, so
 * the test refuses only a space something else holds as well, which
 * no caller makes. (Until m6 the mm lock was a group's and refs
 * counted the groups: PLAN.md, m3b; vm/space_trim_sim.py, the
 * `shared` and `twomm` mutants.) */
static inline uint64_t space_tables_detach(struct space *S, uintptr_t va, uintptr_t end)
{
    if (__atomic_load_n(&S->refs, __ATOMIC_ACQUIRE) != 1)
        return 0;
    return mmu_utables_detach(S, va, end, &S->tgone);
}

/* The tables on S's record back to the allocator, after the
 * cross-call: tlb.lean's done has freed them, no CPU holds a pair
 * for one and no table names one (space.lean, trim_clean_c). Each
 * read all zeros when it was detached and nothing reaches it to
 * write since; it is zeroed all the same, as every table page is
 * before it goes back (vm/INVARIANTS.md, Relies). */
static inline void space_tables_free(struct space *S)
{
    while (S->tgone != FRAME_NONE) {
        struct frame *f = S->tgone;
        S->tgone = f->vnext;
        memset(frame_virt(f), 0, PAGE_SIZE);
        frame_free(f);
    }
}

/* The destroy's precondition, checked: not the kernel space, and the
 * space's set is empty, read with acquire after every leaver's locked
 * clear. The model proves the set empty for a space destroyed by its
 * last user (space.lean, destroy_step); the HAL's mask is the set. */
static inline void space_destroy_check(struct space *S)
{
    if (S->root_frame == FRAME_NONE)
        panic("space_destroy: the kernel space");
    if (__atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE) != 0)
        panic("space_destroy: a cpu has root %lx loaded", S->root);
}

/* The user half's tables and frames freed as they stand, the root's
 * user entries zero after: tlb.lean's destroy for the subtree below
 * the root, which no TLB holds a pair of since the set is empty.
 * space.c (trusted). */
void space_half_free(struct space *S);

/* The root frame, zeroed, and the object, freed; after the lock's
 * release, since the lock is in the object. space.c (trusted). */
void space_root_free(struct space *S);
