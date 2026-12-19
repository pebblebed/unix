/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Address spaces as objects; vm/space.h. Trusted C: a space is a root
 * page from the frame allocator, its kernel half the kernel root's
 * top-level entries (mmu_root_init), its user half empty until the
 * emitted vm code maps into it, and the CPU set the emitted
 * space_switch keeps (vm/space_switch.c). space_create is tlb.lean's
 * create (a root with no parent and an empty user half) and the map
 * of the half's table, which the HAL makes lazily; the destroy is
 * emitted (vm/space_vm.c, space_destroy) and calls the two trusted
 * frees below; the last put and the eviction are emitted too
 * (vm/space_switch.c). vm/INVARIANTS.md, "Address spaces". */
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
    S->header_refs = 1;
    S->cpus = 0;
    S->root_frame = f;
    S->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_SPACE);
    S->op.n = 0;
    S->tgone = FRAME_NONE;
    for (unsigned i = 0; i < SPACE_RUN_MAX; i++) {
        S->op.frame[i] = FRAME_NONE;
        S->move_saved[i] = 0;
    }
    return S;
}

/* space_evict and space_put are emitted: vm/space_switch.c. */

struct space *space_get(struct space *S)
{
    __atomic_fetch_add(&S->refs, 1, __ATOMIC_ACQ_REL);
    return S;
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

/* --- Untouched pages (PLAN.md, m5b) -----------------------------------
 *
 * A page of private anonymous memory that has not been touched has
 * an entry that names no frame: PTE_LAZY and the permission the page
 * is to have (hal/mmu.h), P clear. The walker finds nothing present
 * and caches nothing, so no CPU holds a translation for the page
 * (arch/x86_64/INVARIANTS.md, "A not-present entry is never
 * cached"), and to vm/tlb.lean the entry is empty: the first touch
 * writes the entry by one store, tlb.lean's `map`, with no flush and
 * no cross-call (vm/tlb_untouched.lean, untouched_uncached: no pair
 * at an empty entry's path while the owner has no operation in
 * flight, which under the space's lock it has not). Every store of
 * or over such a word is under the space's lock, and a store that
 * replaces a present entry by one (space_zero_again) flushes before
 * the lock is released, so whoever holds the lock and reads the
 * word knows no CPU has the page cached.
 *
 * To the callers above vm the page is what it was before m5b, a
 * zero page: space_lookup answers the zero frame and the page's own
 * permission, space_next_mapped stops at it, the unmap, the fork and
 * the protect take it. Only the entry differs: there is no reference
 * to the zero frame behind it and nothing to flush. */
static pte_t lazy_word(uint64_t prot)
{
    return PTE_LAZY | (prot << PTE_LAZY_SHIFT);
}

static bool is_lazy(pte_t x)
{
    return (x & PTE_HELD) == PTE_LAZY;
}

static uint64_t lazy_prot(pte_t x)
{
    return (x >> PTE_LAZY_SHIFT) & (SPACE_PROT_W | SPACE_PROT_X | SPACE_PROT_NONE);
}

struct frame *space_lookup(struct space *S, uintptr_t va, uint64_t *prot)
{
    pte_t x = entry_word(S, va);
    if (is_lazy(x)) {
        *prot = lazy_prot(x);
        return space_zero_frame_made();              /* made before the first such word was written */
    }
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
        return true;                                 /* and they stay while the caller's mm lock is held
                                                        (vm/space.h): a trim is under the same lock,
                                                        the space's one */
    if (need > __atomic_load_n(&frame_nfree, __ATOMIC_RELAXED))
        return false;                                /* more tables than there are free frames
                                                        now (read under no lock: a
                                                        request that cannot be met takes none of
                                                        the last frames while it finds that out;
                                                        PLAN.md, m5) */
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
     * missing then, and none goes missing after (the destroy frees
     * one, and a trim, which the caller's mm lock keeps out), so the
     * spares suffice; another mapper of S making some of them
     * meanwhile only leaves spares over. */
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

/* --- The zero frame (PLAN.md, n1c, m5) -------------------------------
 *
 * One frame of zeros, made by the first caller that needs it and
 * never written or freed after its publication. The kernel holds a
 * reference of its own that it never drops, so no mapping of it is
 * ever sole (frame_sole): a write fault on a copy-on-write mapping of
 * it copies (space_fault, below), a request to make it writable makes
 * it copy-on-write (space_protect_user), and the unmap and the destroy
 * drop a reference (frame_drop) that is never the last. An image's
 * zero-filled part (proc/exec.c) and private anonymous memory
 * (proc/sys.c: mmap, brk, mprotect of a reservation, MADV_DONTNEED)
 * are untouched pages first (above), which hold no reference to it;
 * a page of either that is read before it is written maps it then
 * (space_fault), that mapping holding a reference, and takes a
 * frame of its own at its first write and none before. */
static struct frame *zero_frame;

struct frame *space_zero_frame_made(void)
{
    return __atomic_load_n(&zero_frame, __ATOMIC_ACQUIRE);
}

struct frame *space_zero_frame(void)
{
    struct frame *z = __atomic_load_n(&zero_frame, __ATOMIC_ACQUIRE);
    if (z != FRAME_NONE)
        return z;
    struct frame *f = frame_alloc(FRAME_OWNER_ZERO); /* no process's: a census counts it apart */
    if (f == FRAME_NONE)
        return FRAME_NONE;
    memset(frame_virt(f), 0, FRAME_SIZE);
    if (__atomic_compare_exchange_n(&zero_frame, &z, f, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
        return f;
    frame_free(f);                                   /* another caller made it first: never shared */
    return z;
}

bool space_map_zero(struct space *S, uintptr_t va, uint64_t n, uint64_t prot)
{
    if (space_zero_frame() == FRAME_NONE)
        return false;                                /* a read of the page will want it (space_fault) */
    pte_t w = lazy_word(prot);
    for (uint64_t i = 0; i < n; ) {
        adaptive_acquire(&S->lock);
        do {                                         /* a section a page table: at most PT_ENTRIES stores */
            pte_t *e = mmu_upte_look(S, va + i * PAGE_SIZE);
            if (e == NULL)
                panic("space_map_zero: no page table for %lx, which its caller did not reserve",
                      va + i * PAGE_SIZE);
            if (pte_read(e) != 0)
                panic("space_map_zero: page %lx is mapped already", va + i * PAGE_SIZE);
            pte_write(e, w);                         /* an entry the walker finds not present: to
                                                        tlb.lean no step, the entry stays empty */
            i++;
        } while (i < n && pt_index(va + i * PAGE_SIZE, 0) != 0);
        adaptive_release(&S->lock);
    }
    return true;
}

/* --- Copy-on-write (PLAN.md, item 9) --------------------------------
 *
 * A frame mapped in more than one space is held by each mapping
 * (frame_share, frame_drop: memory_management/page_alloc/share.lean),
 * with writable aliases allowed for MAP_SHARED. A fork takes a
 * writable private page to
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

/* A frame for a program's write, or FRAME_NONE. The last
 * USER_FRAME_RESERVE frames are not a program's write's to take: the
 * kernel's own allocations go on while a program that has written
 * all it can is killed. The count is read under no lock, so a few
 * CPUs' faults may pass the test together and go that many frames
 * below it. */
static struct frame *write_frame(void)
{
    return __atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) > USER_FRAME_RESERVE
               ? frame_alloc(FRAME_OWNER_USER) : FRAME_NONE;
}

uint64_t space_first_writes, space_first_reads;

/* The first touch of an untouched page: e is its entry and x the
 * word read from it, under S's lock, which this releases. A touch
 * the page's permission does not allow is the program's fault. A
 * write gives the page a zeroed frame of its own, writable; the
 * frame is taken and zeroed with the lock released, so the threads
 * of a group zero their pages side by side, and the entry is read
 * again under the lock: if another thread's touch, a protect or an
 * unmap got there first the frame goes back and the fault is
 * answered from the entry as it now is (space_fault's loop). A read
 * or a fetch maps the zero frame, read-only (copy-on-write where
 * the page is writable: its first write is then the copying path,
 * with its flush), that mapping's reference taken here. Either is
 * one store over a word no CPU has cached: tlb.lean's `map`, no
 * fence, no flush, no cross-call. SPACE_FAULT_AGAIN is for the loop
 * alone. */
#define SPACE_FAULT_AGAIN 3
static uint64_t fault_untouched(struct space *S, uintptr_t va, pte_t *e, pte_t x, uint64_t kind)
{
    uint64_t want = lazy_prot(x);
    if (!fault_allowed(want, kind)) {
        adaptive_release(&S->lock);
        return SPACE_FAULT_NO;
    }
    if (want == SPACE_PROT_W && (kind & SPACE_FAULT_WRITE)) {
        adaptive_release(&S->lock);
        struct frame *n = write_frame();
        if (n == FRAME_NONE)
            return SPACE_FAULT_NOMEM;                /* nothing taken, the entry as it was */
        memset(frame_virt(n), 0, FRAME_SIZE);
        adaptive_acquire(&S->lock);
        e = mmu_upte_look(S, va);                    /* again: a trim may have freed the table meanwhile,
                                                        after an unmap of the page (PLAN.md, m3b) */
        if (e == NULL || pte_read(e) != x) {
            adaptive_release(&S->lock);
            frame_free(n);                           /* never mapped: nobody else's */
            return SPACE_FAULT_AGAIN;
        }
        pte_write(e, space_word(n, SPACE_PROT_W));   /* map: the entry was empty to every walker */
        adaptive_release(&S->lock);
        __atomic_fetch_add(&space_first_writes, 1, __ATOMIC_RELAXED);
        return SPACE_FAULT_OK;
    }
    struct frame *z = space_zero_frame_made();       /* made before the word was (space_map_zero) */
    frame_share(z);                                  /* this mapping's reference */
    pte_write(e, space_word(z, want == SPACE_PROT_W ? SPACE_PROT_COW : want));
    adaptive_release(&S->lock);
    __atomic_fetch_add(&space_first_reads, 1, __ATOMIC_RELAXED);
    return SPACE_FAULT_OK;
}

static uint64_t fault_once(struct space *S, uintptr_t va, uint64_t kind)
{
    adaptive_acquire(&S->lock);
    pte_t *e = mmu_upte_look(S, va);                 /* a fault makes no table: it asks */
    pte_t x = e != NULL ? pte_read(e) : 0;
    if (is_lazy(x))
        return fault_untouched(S, va, e, x, kind);
    if ((x & PTE_MAPPED) == 0) {
        adaptive_release(&S->lock);
        return SPACE_FAULT_ABSENT;
    }
    uint64_t prot = space_prot(x);
    if (prot != SPACE_PROT_COW || !(kind & SPACE_FAULT_WRITE)) {
        adaptive_release(&S->lock);
        if (prot == SPACE_PROT_COW)
            prot = SPACE_PROT_R;
        return fault_allowed(prot, kind) ? SPACE_FAULT_OK : SPACE_FAULT_NO;   /* a stale pair, or another
                                                                                 thread got here first */
    }
    struct frame *f = space_frame(x);
    if (frame_sole(f)) {
        pte_write(e, space_word(f, SPACE_PROT_W));   /* tlb.lean's widen: no flush */
        adaptive_release(&S->lock);
        return SPACE_FAULT_OK;
    }
    struct frame *n = write_frame();
    if (n == FRAME_NONE) {
        adaptive_release(&S->lock);
        return SPACE_FAULT_NOMEM;                    /* nothing taken, the entry as it was */
    }
    /* A shared alias can change file bytes during the copy. */
    if (f->owner == FRAME_OWNER_TMPFS || f->owner == FRAME_OWNER_FUSE) {
        for (unsigned i = 0; i < FRAME_SIZE; i++)
            ((uint8_t *)frame_virt(n))[i] = __atomic_load_n((uint8_t *)frame_virt(f) + i, __ATOMIC_RELAXED);
    } else
        memcpy(frame_virt(n), frame_virt(f), FRAME_SIZE);
    pte_write(e, 0);                                         /* unmap: the batch of one */
    tlb_unmap_fence();
    xcall2(XCALL_TLB_FLUSH, va, 1, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
    pte_write(e, space_word(n, SPACE_PROT_W));               /* map: the entry was empty, no flush */
    adaptive_release(&S->lock);
    frame_drop(f);                                           /* after the shootdown: this mapping's reference */
    return SPACE_FAULT_OK;
}

uint64_t space_fault(struct space *S, uintptr_t va, uint64_t kind)
{
    if (va >= USER_TOP)
        return SPACE_FAULT_NO;                       /* the kernel half is nobody's to fault in */
    /* Again only when a first write's frame was zeroed and the entry
     * had changed meanwhile: each round another operation on this
     * page, of a thread of any group on the space, got in between,
     * a touch (the
     * page is then mapped, and the next round answers from it), a
     * protect or a DONTNEED. */
    for (;;) {
        uint64_t r = fault_once(S, va, kind);
        if (r != SPACE_FAULT_AGAIN)
            return r;
    }
}

uint64_t space_fault_in(struct space *S, uintptr_t va, uint64_t n, uint64_t kind, uintptr_t *miss)
{
    if (!n)
        return SPACE_FAULT_OK;
    if (va >= USER_TOP || n > USER_TOP - va)
        return SPACE_FAULT_NO;
    for (uintptr_t p = va & ~(uintptr_t)(PAGE_SIZE - 1); p < va + n; p += PAGE_SIZE) {
        uint64_t r = space_fault(S, p, kind);
        if (r != SPACE_FAULT_OK) {
            if (miss)
                *miss = p;
            return r;
        }
    }
    return SPACE_FAULT_OK;
}

/* Caller holds mm, excluding trim through the reservation and
 * publication. Empty includes neither a lazy word nor a kept page.
 * A rival keeps its mapping and the caller keeps its frame. */
uint64_t space_try_map(struct space *S, uintptr_t va, struct frame *f, uint64_t prot)
{
    if (!space_reserve(S, va, 1))
        return SPACE_FAULT_NOMEM;
    adaptive_acquire(&S->lock);
    pte_t *e = mmu_upte_look(S, va);
    if (!e)
        panic("space_try_map: lost reservation");
    bool empty = pte_read(e) == 0;
    if (empty)
        pte_write(e, space_word(f, prot));
    adaptive_release(&S->lock);
    return empty ? SPACE_FAULT_OK : SPACE_FAULT_ABSENT;
}

/* A run of at most SPACE_RUN_MAX pages whose frames other mappings
 * hold too (a fork's share; the zero frame, which a zero page read
 * before it was written maps) or that are untouched and have none:
 * the unmap's protocol on the run's entries, by hand, as
 * space_unmap_run's batch is: each entry cleared, the fence, one
 * cross-call over the run to S's set; then, the lock released, each
 * cleared mapping's reference dropped. The fence and the cross-call
 * are for the entries that were present: where every entry cleared
 * was one the walker finds not present (untouched, or kept with no
 * access after its narrowing's flush) no CPU has a pair to flush
 * (vm/tlb_untouched.lean) and none is called, so the unmap of a
 * range never touched costs its stores. Not
 * space_unmap_run: its chain is linked through frame->vnext, a word
 * of the frame, which two spaces unmapping one frame under their two
 * locks would both write, and which one frame mapped at two pages of
 * the run cannot hold twice. The frames are kept in a local of the
 * run's bound instead. An entry is read again under the lock, so one
 * a fault made private a moment ago is unmapped with the frame it
 * has now. */
static void unmap_shared_run(struct space *S, uintptr_t va, uint64_t n, struct frame *match)
{
    struct frame *gone[SPACE_RUN_MAX];
    uint64_t k = 0;
    bool flush = false;
    if (n > SPACE_RUN_MAX)
        panic("unmap_shared_run: batch longer than SPACE_RUN_MAX");
    adaptive_acquire(&S->lock);
    for (uint64_t i = 0; i < n; i++) {
        pte_t *e = mmu_upte_look(S, va + i * PAGE_SIZE);
        pte_t x = e != NULL ? pte_read(e) : 0;
        if ((x & PTE_HELD) == 0 || (match && (!(x & PTE_MAPPED) || space_frame(x) != match)))
            continue;
        if (x & PTE_P)
            flush = true;
        if (x & PTE_MAPPED)
            gone[k++] = space_frame(x);              /* an untouched page has no frame */
        pte_write(e, 0);
    }
    if (flush) {
        tlb_unmap_fence();
        xcall2(XCALL_TLB_FLUSH, va, n, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
    }
    adaptive_release(&S->lock);
    for (uint64_t i = 0; i < k; i++)
        frame_drop(gone[i]);                         /* after the shootdown: each mapping's reference */
}

/* How page va of S is to be unmapped: not at all (no entry), through
 * the emitted batch (a frame that is S's alone), or by hand (a frame
 * other mappings hold too, or an untouched page, which has none: the
 * emitted batch takes a nonzero word to name a frame). The caller's
 * mm lock, the space's one (proc/mm.h), keeps a sole frame sole, a
 * mapped page mapped until the batch that takes it for mapped
 * (space_unmap_run panics on one that is not) and a page of the
 * range from being made untouched again; a touch meanwhile makes
 * an untouched
 * page a mapped one, which unmap_shared_run, reading the entry
 * again under the lock, unmaps as what it finds. */
enum { UNMAP_NOTHING, UNMAP_BATCH, UNMAP_BY_HAND };
static int unmap_kind(struct space *S, uintptr_t va)
{
    pte_t x = entry_word(S, va);
    if (is_lazy(x))
        return UNMAP_BY_HAND;
    if ((x & PTE_MAPPED) == 0)
        return UNMAP_NOTHING;
    return frame_sole(space_frame(x)) ? UNMAP_BATCH : UNMAP_BY_HAND;
}

void space_unmap_match(struct space *s, uintptr_t p, struct frame *f)
{
    unmap_shared_run(s, p, 1, f);
}

void space_unmap_pages(struct space *S, uintptr_t va, uint64_t n)
{
    uintptr_t end = va + n * PAGE_SIZE, p = va;
    /* From mapped page to mapped page: what lies between is passed a
     * missing table's span at a step, so the cost is the tables and
     * the mappings under the range, not its length (PLAN.md, m3).
     * The mapped pages go in runs of at most SPACE_RUN_MAX, a
     * cross-call a run: a run of pages whose frames are S's alone
     * through the emitted batch, a run of pages whose frames are
     * shared, or that are untouched and have none (PLAN.md, m5,
     * m5b), by hand. */
    while ((p = space_next_mapped(S, p, end)) < end) {
        int kind = unmap_kind(S, p);
        if (kind == UNMAP_NOTHING) {
            p += PAGE_SIZE;
            continue;
        }
        uint64_t run = 1;                            /* a run of pages of that kind */
        while (p + run * PAGE_SIZE < end && run < SPACE_RUN_MAX && unmap_kind(S, p + run * PAGE_SIZE) == kind)
            run++;
        if (kind == UNMAP_BY_HAND) {
            unmap_shared_run(S, p, run, NULL);
            p += run * PAGE_SIZE;
            continue;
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

void space_trim_range(struct space *S, uintptr_t va, uint64_t n)
{
    uintptr_t end = va + n * PAGE_SIZE, p = va;
    if (__atomic_load_n(&S->refs, __ATOMIC_ACQUIRE) != 1)
        return;                                      /* a space something beside its mm holds: nothing
                                                        would be detached (space_tables_detach asks
                                                        again, under the lock) */
    while (p < end) {
        adaptive_acquire(&S->lock);
        bool found = mmu_utable_seek(S, &p, end);    /* one section: at most 3 * PT_ENTRIES entries read */
        adaptive_release(&S->lock);
        if (!found)
            continue;                                /* p is past what the walk found absent */
        /* A stretch of at most SPACE_RUN_MAX page tables from p's:
         * a section, PT_ENTRIES words read a table it looks at. A
         * table that goes between the seek and the trim was another
         * trim's, and this one finds it absent. */
        uintptr_t q = (p & ~(uintptr_t)(LARGE_SIZE - 1)) + SPACE_RUN_MAX * LARGE_SIZE;
        if (q > end)
            q = end;
        space_trim(S, p, q);
        p = q;
    }
}

/* The unmap of unmap_shared_run and the store of an untouched word
 * in one section (vm/space.h, space_zero_run; PLAN.md, m5c, m5b):
 * the clear, the fence, the cross-call, as space_fault's copying
 * path has them, over a run, and then into each empty entry the
 * word of an untouched page with the permission the page had (to
 * tlb.lean no step: the entry stays empty). The flush is done
 * before the section ends, so the untouched word is, as everywhere,
 * one no CPU has cached; it is left out when nothing cleared was
 * present. The frames, the entries and their permissions are kept
 * in locals of the run's bound, as unmap_shared_run keeps its
 * frames, for the batch's chain through frame->vnext is a sole
 * mapper's. An entry is read under the lock, so one a fault has
 * just made private goes with the frame it has now; one that is not
 * mapped, is untouched, or maps the zero frame already (it was read
 * and not written), is left as it is. */
bool space_zero_run(struct space *S, uintptr_t va, uint64_t n)
{
    struct frame *z = space_zero_frame_made(), *gone[SPACE_RUN_MAX];
    pte_t *at[SPACE_RUN_MAX];
    uint64_t prot[SPACE_RUN_MAX], k = 0;
    bool flush = false;
    if (n > SPACE_RUN_MAX)
        panic("space_zero_run: batch longer than SPACE_RUN_MAX");
    if (z == FRAME_NONE)
        return false;
    adaptive_acquire(&S->lock);
    for (uint64_t i = 0; i < n; i++) {
        pte_t *e = mmu_upte_look(S, va + i * PAGE_SIZE);
        pte_t x = e != NULL ? pte_read(e) : 0;
        if ((x & PTE_MAPPED) == 0 || space_frame(x) == z)
            continue;
        uint64_t p = space_prot(x);
        at[k] = e;
        gone[k] = space_frame(x);
        prot[k++] = p == SPACE_PROT_COW ? SPACE_PROT_W : p;  /* the page's own permission */
        if (x & PTE_P)
            flush = true;
        pte_write(e, 0);
    }
    if (flush) {
        tlb_unmap_fence();
        xcall2(XCALL_TLB_FLUSH, va, n, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
    }
    for (uint64_t j = 0; j < k; j++)
        pte_write(at[j], lazy_word(prot[j]));        /* untouched again: flushed above, cached nowhere */
    adaptive_release(&S->lock);
    for (uint64_t j = 0; j < k; j++)
        frame_drop(gone[j]);                         /* after the shootdown: the old mapping's reference */
    return true;
}

/* MAP_FIXED's replace (vm/space.h, space_remap_zero; PLAN.md, m5b):
 * every page of the range an untouched page with prot, whatever it
 * was, a section of the lock at a time. In a section each entry
 * that names a frame is cleared and kept (at most SPACE_RUN_MAX of
 * them: the locals' bound, as in space_zero_run), each that is
 * empty or untouched already is given the word at once, being
 * cached nowhere; then the fence and one cross-call over the
 * section's pages if an entry cleared was present, the word into
 * each cleared entry, and, the lock released, each old frame's
 * reference dropped. A section ends at a page table's end, so it is
 * at most PT_ENTRIES entries. Another thread that touches a page
 * meanwhile faults on a cleared entry, waits in space_fault for the
 * lock and finds the untouched page: no page of the range is ever
 * seen unmapped. */
void space_remap_zero(struct space *S, uintptr_t va, uint64_t n, uint64_t prot)
{
    pte_t w = lazy_word(prot);
    uint64_t i = 0;
    while (i < n) {
        struct frame *gone[SPACE_RUN_MAX];
        pte_t *at[SPACE_RUN_MAX];
        uint64_t k = 0, from = i;
        bool flush = false;
        adaptive_acquire(&S->lock);
        do {
            pte_t *e = mmu_upte_look(S, va + i * PAGE_SIZE);
            if (e == NULL)
                panic("space_remap_zero: no page table for %lx, which its caller did not reserve",
                      va + i * PAGE_SIZE);
            pte_t x = pte_read(e);
            if (x & PTE_MAPPED) {
                if (x & PTE_P)
                    flush = true;
                gone[k] = space_frame(x);
                at[k++] = e;
                pte_write(e, 0);
            } else {
                pte_write(e, w);                     /* empty or untouched: no CPU has it cached */
            }
            i++;
        } while (i < n && k < SPACE_RUN_MAX && pt_index(va + i * PAGE_SIZE, 0) != 0);
        if (flush) {
            tlb_unmap_fence();
            xcall2(XCALL_TLB_FLUSH, va + from * PAGE_SIZE, i - from, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
        }
        for (uint64_t j = 0; j < k; j++)
            pte_write(at[j], w);                     /* flushed above: cached nowhere */
        adaptive_release(&S->lock);
        for (uint64_t j = 0; j < k; j++)
            frame_drop(gone[j]);                     /* after the shootdown: the old mapping's reference */
    }
}

void space_protect_user(struct space *S, uintptr_t va, uint64_t prot, bool shared)
{
    /* An untouched page takes the permission in its word: one store
     * over an entry no CPU has cached, whichever way the rights go;
     * to tlb.lean nothing, the entry is empty before and after. */
    adaptive_acquire(&S->lock);
    pte_t *e = mmu_upte_look(S, va);
    if (e != NULL && is_lazy(pte_read(e))) {
        pte_write(e, lazy_word(prot));
        adaptive_release(&S->lock);
        return;
    }
    adaptive_release(&S->lock);                      /* mapped, and stays so: the caller's mm lock, the
                                                        space's one, keeps every unmap and DONTNEED
                                                        out, of whichever group on the space */
    if (prot == SPACE_PROT_W) {
        pte_t x = entry_word(S, va);
        if (x & PTE_MAPPED)
            prot = space_file_prot(prot, shared, !frame_sole(space_frame(x)));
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
    if (is_lazy(x)) {
        /* Untouched in the parent: untouched in the child, the same
         * word. The parent's entry is not written and nothing of the
         * page becomes readable in either, so there is nothing to
         * narrow, to share or to flush. A touch by the parent after
         * this read is after the fork. */
        adaptive_release(&S->lock);
        adaptive_acquire(&w->to->lock);
        pte_t *c = mmu_upte_look(w->to, va);
        if (c == NULL || pte_read(c) != 0)
            panic("space_fork: the child's page %lx has no table or is mapped", va);
        pte_write(c, x);
        adaptive_release(&w->to->lock);
        return;
    }
    if ((x & PTE_MAPPED) == 0) {
        adaptive_release(&S->lock);
        return;
    }
    struct frame *f = space_frame(x);
    uint64_t prot = space_prot(x);
    /* Only MAP_SHARED installs W on a tmpfs or FUSE frame. All private
     * writable copies have their own USER frame. */
    if (prot != space_file_prot(prot, f->owner == FRAME_OWNER_TMPFS || f->owner == FRAME_OWNER_FUSE, 1)) {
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
    /* The walk below reads S's tables under no lock of S's. A trim
     * frees a table only under S's mm lock (space_trim_range's
     * caller), which this function's caller holds across the walk
     * (proc/mm.c, mm_fork): the lock is one a space, whichever
     * group's thread forks or trims, so no trim is in flight and
     * none starts. (Until m6 the lock was a group's, a trim ran only
     * in a space of one group, and a group that had just joined
     * waited here for a trim that began before it.) */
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
    space_header_put(S);
}

void space_header_get(struct space *s)
{
    uint64_t n = __atomic_load_n(&s->header_refs, __ATOMIC_RELAXED);
    do {
        if (!n || n == UINT64_MAX)
            panic("invalid space header count");
    } while (!__atomic_compare_exchange_n(&s->header_refs, &n, n + 1, false,
                                           __ATOMIC_ACQ_REL, __ATOMIC_RELAXED));
}

void space_header_put(struct space *s)
{
    if (__atomic_fetch_sub(&s->header_refs, 1, __ATOMIC_ACQ_REL) == 1)
        kfree(s);
}
