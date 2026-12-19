/* Copyright 2026 Pebblebed Management Company, LLC. */
/* An address space as the HAL and the TLB model see it: a root and
 * the CPU set (vm/INVARIANTS.md, "CPU set of a space" and "Address
 * spaces"; tlb.lean's `root` and `cpuset`). space.c (trusted) makes
 * and unmakes one; its user half's mappings are the emitted vm code's
 * (PLAN.md, item 9, the address-space stages). */
#pragma once
#include <stdint.h>
#include "concurrency/adaptive.h"

struct frame;

/* The longest batch space_unmap_run takes: the record's capacity. */
#define SPACE_RUN_MAX 16

/* A space's in-flight record: the frames the batch in flight has
 * detached, frame[0..n). tlb.lean's detached status for the space's
 * user half, concrete (space.lean). */
struct space_op {
    uint64_t n;
    struct frame *frame[SPACE_RUN_MAX];
};

struct space {
    uint64_t refs;      /* references: its mm's (proc/mm.h: one, whatever groups share the mm) or
                           a bare thread's; the last space_put evicts and destroys it. Atomic; 1
                           from space_create */
    uint64_t root;      /* physical address of the top-level table; what the HAL loads */
    uint64_t cpus;      /* bit c set while CPU c may hold this space's non-global pairs:
                           set before c loads root, cleared after c loads another
                           (space_switch, vm/space_switch.c) */
    struct frame *root_frame;   /* the root's frame; FRAME_NONE for kernel_space, whose root is static */
    struct adaptive lock;       /* serialises the user half's mappers (class space, concurrency/LOCKORDER);
                                   mmu_upte makes tables under it */
    struct space_op op;         /* the in-flight record of the user half's one batch */
    uint64_t move_saved[SPACE_RUN_MAX]; /* entries detached by space_move_run before shootdown; under lock */
    uint64_t header_refs; /* includes private requeue destinations */
    struct frame *tgone;        /* the page tables a trim in flight has detached, a chain through
                                   frame->vnext, FRAME_NONE outside one: the same record for
                                   tables (space_trim, below); under lock */
};

/* What a mapping permits: space_map's and space_protect's prot. A
 * page is readable and writable or executable or neither, never both
 * (W^X), or kept with no access at all (SPACE_PROT_NONE: the frame
 * stays, the entry has P clear and PTE_KEPT set; a change to it is a
 * narrowing, from it a widening; PLAN.md decision 14). */
#define SPACE_PROT_R    0
#define SPACE_PROT_W    1
#define SPACE_PROT_X    2
#define SPACE_PROT_NONE 4
/* Copy-on-write: read-only to the hardware, marked (PTE_COW) as a
 * page whose frame may be shared with another space and which a write
 * fault makes private and writable (space_cow, below). To the model
 * it is read-only (vm/space_prot.lean, PROT_COW): writable to
 * copy-on-write is a narrowing, with its flush; copy-on-write to
 * writable a widening, with none. */
#define SPACE_PROT_COW  8

/* The user half's mappings and the destroy: emitted from
 * vm/space.lean (space_vm.c). space_map writes the entry of an
 * unmapped page to name f, a user-accessible page with prot's
 * permissions; space_unmap_run unmaps the n pages from va, each mapped,
 * as one batch with one shootdown of the space's set, and returns the
 * frames as a chain through frame->vnext, last page first, each in no
 * TLB and no table (space.lean, unmap_clean_c). space_destroy unmakes
 * a space no CPU has loaded (its set is empty, which the caller
 * guarantees by holding the last reference and which is checked):
 * its user half's tables and the frames mapped in it, whatever is
 * there, then the root and the object, with no shootdown, since a CPU
 * that leaves a space drops its pairs (tlb.lean, destroy_clean;
 * space.lean, destroy_clean_c). The frames of a space's user half are
 * the space's: the destroy frees them. Thread context: all three take
 * the space's lock. */
void space_map(struct space *S, uintptr_t va, struct frame *f, uint64_t prot);
/* space_protect changes the permission of the mapped user page va to
 * prot (SPACE_PROT_*, W or X never both), keeping its frame. A change
 * that takes a right away (the page was writable or executable and
 * prot lacks it) runs the unmap's protocol on the one entry: the entry
 * goes to read-only, the fence, one cross-call to the space's set, and
 * only then the entry takes prot; on return no CPU holds the page with
 * a right it lost (space.lean, narrow_clean_c). A change that only
 * gives rights is one store of the entry with no flush: a CPU holding
 * the smaller permission faults and refills (tlb.lean, widen_noflush).
 * Under the space's lock; thread context. */
void space_protect(struct space *S, uintptr_t va, uint64_t prot);
/* space_unmap_run's frames come back chained through frame->vnext,
 * so its caller names only pages whose frames no other space maps
 * (space_unmap_pages, above, is the general unmap). */
struct frame *space_unmap_run(struct space *S, uintptr_t va, uint64_t n);
void space_destroy(struct space *S);
/* space_trim frees the page tables of [va, end) that hold no entry
 * (PLAN.md, m3b), in one section of S's lock: each is detached, the
 * entry above it cleared, and a table above so emptied likewise
 * (space_tables_detach, vm/space_prims.h); then the fence and one
 * cross-call under which every CPU of S's set drops every pair it
 * holds; then the frames go back (space_tables_free). When it
 * returns no CPU holds a paging-structure entry for a table it freed
 * and no table names one (space.lean, trim_clean_c). Nothing is
 * detached unless S has one reference (space_tables_detach says
 * why). The caller holds S's mm lock and bounds the range to
 * SPACE_RUN_MAX page tables (space_trim_range, below). Thread
 * context. */
void space_trim(struct space *S, uintptr_t va, uintptr_t end);

/* Empty S's set: every CPU that has S's root loaded loads the kernel
 * space instead, through the cross-call XCALL_SPACE_LEAVE (tlb.lean's
 * join and load of the kernel space, which drops the CPU's pairs of
 * S). For a space no thread will return to ring 3 in again (its
 * threads have exited): a CPU loads a thread's space lazily on the
 * way back to ring 3 (arch/x86_64/hal/user.c), and keeps it while it
 * runs kernel threads. Before space_destroy. Thread context. Emitted
 * (vm/space_switch.c), as are space_put and the handler. */
void space_evict(struct space *S);

/* XCALL_SPACE_LEAVE's handler (concurrency/xcall_handlers.c calls
 * it): if this CPU's ccb.space is S, space_switch to the kernel
 * space. Interrupts masked (the stub, a waiting initiator's poll) or
 * preemption off (the initiator's own CPU). */
void space_leave(struct space *S);

/* Counted references (proc/INVARIANTS.md, "Each shareable resource is
 * reached only through a reference"): space_get takes one and returns
 * S; space_put drops one, and the last evicts S from every CPU and
 * destroys it. Thread context for a put that may destroy. */
struct space *space_get(struct space *S);
void space_put(struct space *S);

/* The frame mapped at user page va of S and its permission
 * (SPACE_PROT_*), or FRAME_NONE. A copy-on-write page reads as
 * writable: the permission is the program's, not the entry's. An
 * untouched page (space_map_zero) answers the zero frame and the
 * permission it will have: to the caller it is a zero page, though
 * its entry names no frame yet. It asks: nothing is written and no
 * table made (PLAN.md, m3). Under S's lock. Thread context. */
struct frame *space_lookup(struct space *S, uintptr_t va, uint64_t *prot);

/* The first page of [va, end) that is mapped or untouched, or end: what is
 * unmapped between is passed a missing table's whole span at a step,
 * each step a section of S's lock that reads at most 4 * PT_ENTRIES
 * entries and writes nothing. The steps are at most the tables of S
 * under the range and one more. end is at most USER_TOP. Thread
 * context. */
uintptr_t space_next_mapped(struct space *S, uintptr_t va, uintptr_t end);

/* Make sure of the page tables for the n pages from va, before they
 * are mapped: true when every table above their leaf entries exists,
 * and then space_map of any of them makes none and cannot want a
 * frame for one. False when the frames were not to be had: then no
 * table was made and no frame is kept (the frames are all taken
 * before the first is linked). A table once made stays while it
 * holds an entry; an empty one stays until the destroy or until a
 * trim finds it (space_trim_range, below), and a trim runs only
 * under the space's mm lock (proc/mm.h: one a space, shared by
 * every group on it; PLAN.md, m6). So a reservation holds while
 * its caller holds that lock, or while the space has no thread yet
 * (exec's and fork's new space), which is from the reserve to the
 * map in every caller (PLAN.md, m3b; until then "until the
 * destroy").
 * Every caller that maps on a program's behalf reserves first and
 * answers ENOMEM on false (PLAN.md, m3). Takes S's lock and, under
 * it, frame; holds neither across the allocation. Thread context. */
_Bool space_reserve(struct space *S, uintptr_t va, uint64_t n);

/* A new space whose user half shares S's, copy-on-write (fork): every
 * mapped page of S is mapped at the same address in the new space,
 * the same frame with the same permission, the frame's share count
 * one higher (frame_share); a writable private page goes to SPACE_PROT_COW in
 * both, in S by a narrowing whose flush is done before the frame has
 * its second mapping. An untouched page of S is untouched in the new
 * space with the same permission: S's entry is not written, no frame
 * is shared and nothing is flushed. NULL when memory is short, with
 * nothing kept.
 * The caller holds S's mm lock (proc/mm.c, mm_fork), so no mapper
 * and no trim of S runs meanwhile, of any group on S; S's threads
 * may fault. Thread context. */
struct space *space_fork(struct space *S);

/* The zero frame: one frame of zeros that nothing writes after its
 * publication, held by a reference of the kernel's that is never
 * dropped, so no mapping of it is ever sole. space_zero_frame makes
 * it at its first call (FRAME_NONE when memory is short);
 * space_zero_frame_made is the frame if it has been made and
 * FRAME_NONE if not, for a caller that only compares. */
struct frame *space_zero_frame(void);
struct frame *space_zero_frame_made(void);

/* Pages [va, va + n pages) of S, unmapped and with their page tables
 * there (space_reserve), each made an untouched page with prot
 * (SPACE_PROT_R, W or X): an entry that names no frame and that the
 * hardware finds not present, so no CPU ever caches it (PLAN.md,
 * m5b). The page reads zero. Its first touch is a fault that
 * space_fault answers with one store and no cross-call: a write
 * gives it a zeroed frame of its own; a read maps the zero frame
 * read-only (that mapping holding a reference, dropped by its unmap
 * or the destroy), and a write after that is copy-on-write's. Until
 * the touch the page holds no frame and no reference. False, with
 * nothing changed, only if the zero frame cannot be made. The
 * caller holds S's mm lock from the lookup or the bookkeeping that
 * told it the pages are unmapped (the call panics on one that is
 * not), or S is no thread's yet. A
 * section of S's lock a page table, at most PT_ENTRIES stores.
 * Thread context. */
_Bool space_map_zero(struct space *S, uintptr_t va, uint64_t n, uint64_t prot);

/* A page fault at user page va of S: what the access was
 * (SPACE_FAULT_WRITE, SPACE_FAULT_EXEC). SPACE_FAULT_OK if the access
 * is possible now and the
 * faulting instruction is to be run again: an untouched page was
 * given what its first touch wants (a write a zeroed frame of its
 * own, a read the zero frame read-only; one store, no flush, no
 * cross-call), a write to a
 * copy-on-write page was made private (the sole holder's entry made
 * writable; a sharer's page replaced by a copy in a fresh frame, the
 * old translation flushed from S's set first), or the entry already
 * allows the access (a stale pair, which a fault drops; another
 * thread's fault resolved first: vm/INVARIANTS.md, "Copy-on-write").
 * SPACE_FAULT_ABSENT for a missing entry, SPACE_FAULT_NO on denial: the
 * pager can still authorize a shared file write. SPACE_FAULT_NOMEM
 * if the write is allowed (an untouched writable page, or a
 * copy-on-write page whose frame is shared) and no frame could
 * be had for it: nothing was taken
 * and the entry is as it was;
 * the caller ends the process (arch/x86_64/hal/user.c: SIGKILL) or
 * fails its copy (space_fault_in). Takes S's
 * lock and, under it, frame; may cross-call. Thread context, holding
 * no lock ranked at or below space. */
#define SPACE_FAULT_WRITE 1
#define SPACE_FAULT_EXEC  2
/* Frames a program's write does not take: with this many free or
 * fewer, a write that wants a frame is answered SPACE_FAULT_NOMEM
 * (arch/x86_64/INVARIANTS.md, "Constants"). */
#define USER_FRAME_RESERVE 64
#define SPACE_FAULT_ABSENT 4
#define SPACE_FAULT_BUS 5
#define SPACE_FAULT_INTERRUPTED 6
#define SPACE_FAULT_DENIED 7
uint64_t space_try_map(struct space *, uintptr_t, struct frame *, uint64_t);
#define SPACE_FAULT_NO    0     /* the fault is the program's */
#define SPACE_FAULT_OK    1     /* run the instruction again */
#define SPACE_FAULT_NOMEM 2     /* allowed access, no frame for the page */
uint64_t space_fault(struct space *S, uintptr_t va, uint64_t kind);

/* space_fault of kind (SPACE_FAULT_WRITE, or 0 for a read) for each
 * page of [va, va + n): OK or the first failure and its page.
 * For the kernel's own copy to or from user memory, whose access to
 * an untouched page, or write to a copy-on-write one, faults at a
 * user-access site and is tried again after this
 * (arch/x86_64/hal/user.c). */
uint64_t space_fault_in(struct space *, uintptr_t, uint64_t, uint64_t, uintptr_t *);

/* Untouched pages given a frame of their own by a first write, and
 * given the zero frame by a first read, since boot: counts, for a
 * test to read (files/mem.h, MEM_GETTOUCH). Atomic. */
extern uint64_t space_first_writes, space_first_reads;

/* Unmap whatever is mapped in the n pages from va and give up each
 * mapping's reference to its frame (frame_drop: a frame no other
 * space maps is freed), every translation flushed from S's set
 * first. Pages whose frames are S's alone go in batches through
 * space_unmap_run; pages whose frames are shared, and untouched
 * pages, which have none, in runs by hand, since the batch's chain
 * runs through a word of the frame (frame->vnext) that only a sole
 * mapper may write; a run in which nothing was present is cleared
 * with no cross-call. The caller holds
 * S's mm lock: no other mapper of S and no fork of S meanwhile, so
 * a frame found S's alone stays so and a page found mapped stays
 * mapped until its batch. Thread context. */
void space_unmap_pages(struct space *S, uintptr_t va, uint64_t n);

/* Give back the page tables under [va, va + n pages) of S that hold
 * no entry, after an unmap (PLAN.md, m3b): from page table to page
 * table by a walk that passes an absent table's span in one step,
 * so the cost is the tables present under the range and not its
 * length; space_trim on each stretch of at most SPACE_RUN_MAX page
 * tables that has one, a section of S's lock and, if a table went,
 * a cross-call each. A table with any entry stays, an untouched
 * page's among them; the root stays. The caller holds S's mm lock,
 * as for space_unmap_pages: no mapper of S between its
 * space_reserve and its map, and no fork of S, meanwhile. A space
 * that two groups share (clone with CLONE_VM and without
 * CLONE_THREAD) has the one mm lock and gives its tables back like
 * any other (until m6 it kept them until its destroy). Thread
 * context. */
void space_trim_range(struct space *S, uintptr_t va, uint64_t n);

/* MADV_DONTNEED's replace (PLAN.md, m5c): each page of the n from
 * va, n at most SPACE_RUN_MAX, that is mapped and not a zero page
 * becomes an untouched page again with the permission it had
 * (space_map_zero's kind of entry, since m5b; until then a mapping
 * of the zero frame), in one section of S's lock: every such entry
 * cleared, the fence, one cross-call over the run to S's set (none
 * if no entry cleared was present), then the untouched word stored
 * in each, and, the lock released, each old frame's reference
 * dropped. Another thread of the group that touches a page of the
 * run meanwhile faults on the cleared entry, waits in space_fault
 * for the lock and finds the untouched page, which its fault then
 * gives a frame or the zero frame: the replace is one step to it. False, with
 * nothing changed, only if the zero frame was never made. The caller
 * holds S's mm lock. Thread context. */
_Bool space_zero_run(struct space *S, uintptr_t va, uint64_t n);

/* MAP_FIXED's replace (PLAN.md, m5b): each of the n pages from va,
 * whose page tables are there (space_reserve) and whatever it holds
 * (nothing, an untouched page, a mapping), becomes an untouched page
 * with prot (SPACE_PROT_R, W or X), as space_map_zero makes one. A
 * section of S's lock at a time, each at most a page table's
 * entries and at most SPACE_RUN_MAX mappings: the mappings cleared,
 * the fence and one cross-call over the section's pages to S's set
 * if any was present, the untouched word stored, and, the lock
 * released, each old frame's reference dropped. Another thread of
 * the group that touches a page meanwhile finds it as it was or
 * untouched, never unmapped: the replace is one step to it, as
 * space_zero_run's is. The zero frame is made (the caller's
 * space_zero_frame). The caller holds S's mm lock. Thread
 * context. */
void space_remap_zero(struct space *S, uintptr_t va, uint64_t n, uint64_t prot);

/* space_protect for a program's own request (mprotect): a page asked
 * writable whose frame is shared becomes copy-on-write instead, and
 * writable on its first write; an untouched page takes prot in its
 * word, one store with no flush, and stays untouched. The caller holds S's mm lock from
 * its lookup of va (no unmap and no fork of S meanwhile). */
void space_protect_user(struct space *S, uintptr_t va, uint64_t prot, _Bool shared);
uint64_t space_file_prot(uint64_t, uint64_t, uint64_t);
void space_unmap_match(struct space *, uintptr_t, struct frame *);
void space_header_get(struct space *);
void space_header_put(struct space *);

/* A new space: a root whose kernel half is the kernel's and whose user
 * half is empty, in no CPU's set (tlb.lean's create and the map of
 * the half's table; space.c, trusted). NULL when memory is short.
 * Thread context. */
struct space *space_create(void);

/* The one space until user spaces exist: the kernel tables hal/mmu.c
 * builds at boot. Defined there. */
extern struct space kernel_space;

/* The kernel half's CPU set: every CPU that has ever loaded a root,
 * since every root carries the kernel half. Bit c is set by CPU c's
 * first space_switch and never cleared. A kernel-half shootdown
 * targets this set. */
extern uint64_t kernel_cpus;
