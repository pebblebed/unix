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
    uint64_t refs;      /* references: the groups and the bare threads attached to it; the last
                           space_put evicts and destroys it. Atomic; 1 from space_create */
    uint64_t root;      /* physical address of the top-level table; what the HAL loads */
    uint64_t cpus;      /* bit c set while CPU c may hold this space's non-global pairs:
                           set before c loads root, cleared after c loads another
                           (space_switch, arch/x86_64/hal/mmu.c) */
    struct frame *root_frame;   /* the root's frame; FRAME_NONE for kernel_space, whose root is static */
    struct adaptive lock;       /* serialises the user half's mappers (class space, concurrency/LOCKORDER);
                                   mmu_upte makes tables under it */
    struct space_op op;         /* the in-flight record of the user half's one batch */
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

/* Empty S's set: every CPU that has S's root loaded loads the kernel
 * space instead, through the cross-call XCALL_SPACE_LEAVE (tlb.lean's
 * join and load of the kernel space, which drops the CPU's pairs of
 * S). For a space no thread will return to ring 3 in again (its
 * threads have exited): a CPU loads a thread's space lazily on the
 * way back to ring 3 (arch/x86_64/hal/user.c), and keeps it while it
 * runs kernel threads. Before space_destroy. Thread context. */
void space_evict(struct space *S);

/* Counted references (proc/INVARIANTS.md, "Each shareable resource is
 * reached only through a reference"): space_get takes one and returns
 * S; space_put drops one, and the last evicts S from every CPU and
 * destroys it. Thread context for a put that may destroy. */
struct space *space_get(struct space *S);
void space_put(struct space *S);

/* The frame mapped at user page va of S and its permission
 * (SPACE_PROT_*), or FRAME_NONE. A copy-on-write page reads as
 * writable: the permission is the program's, not the entry's. It
 * asks: nothing is written and no table made (PLAN.md, m3). Under
 * S's lock. Thread context. */
struct frame *space_lookup(struct space *S, uintptr_t va, uint64_t *prot);

/* The first page of [va, end) that is mapped, or end: what is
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
 * before the first is linked). Tables once made stay until the
 * destroy, so a reservation holds for as long as the space does.
 * Every caller that maps on a program's behalf reserves first and
 * answers ENOMEM on false (PLAN.md, m3). Takes S's lock and, under
 * it, frame; holds neither across the allocation. Thread context. */
_Bool space_reserve(struct space *S, uintptr_t va, uint64_t n);

/* A new space whose user half shares S's, copy-on-write (fork): every
 * mapped page of S is mapped at the same address in the new space,
 * the same frame with the same permission, the frame's share count
 * one higher (frame_share); a writable page goes to SPACE_PROT_COW in
 * both, in S by a narrowing whose flush is done before the frame has
 * its second mapping. NULL when memory is short, with nothing kept.
 * The caller holds S's group's mm lock, so no mapper of S runs
 * meanwhile; S's threads may fault. Thread context. */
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
 * there (space_reserve), each a mapping of the zero frame with prot,
 * copy-on-write where prot is SPACE_PROT_W: the page reads zero and
 * takes a frame of its own at its first write (space_fault), none
 * before. Each mapping holds a reference to the zero frame
 * (frame_share), dropped by its unmap or the destroy. False, with
 * nothing mapped, only if the zero frame cannot be made. The caller
 * holds S's group's mm lock, or S is no thread's yet. Thread
 * context. */
_Bool space_map_zero(struct space *S, uintptr_t va, uint64_t n, uint64_t prot);

/* A page fault at user page va of S: what the access was
 * (SPACE_FAULT_WRITE, SPACE_FAULT_EXEC). SPACE_FAULT_OK if the access
 * is possible now and the
 * faulting instruction is to be run again: a write to a
 * copy-on-write page was made private (the sole holder's entry made
 * writable; a sharer's page replaced by a copy in a fresh frame, the
 * old translation flushed from S's set first), or the entry already
 * allows the access (a stale pair, which a fault drops; another
 * thread's fault resolved first: vm/INVARIANTS.md, "Copy-on-write").
 * SPACE_FAULT_NO if the page is not mapped or does not allow it: the
 * fault is the program's. SPACE_FAULT_NOMEM if the write is allowed
 * (a copy-on-write page whose frame is shared) and no frame could be
 * had for the copy: nothing was taken and the entry is as it was;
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
#define SPACE_FAULT_NO    0     /* the fault is the program's */
#define SPACE_FAULT_OK    1     /* run the instruction again */
#define SPACE_FAULT_NOMEM 2     /* a write that is allowed, and no frame for its page */
uint64_t space_fault(struct space *S, uintptr_t va, uint64_t kind);

/* space_fault for a write to each page of [va, va + n): true if every
 * page is writable after. For the kernel's own copy to user memory,
 * whose write to a copy-on-write page faults at a user-access site
 * and is tried again after this (arch/x86_64/hal/user.c). */
_Bool space_fault_in(struct space *S, uintptr_t va, uint64_t n);

/* Unmap whatever is mapped in the n pages from va and give up each
 * mapping's reference to its frame (frame_drop: a frame no other
 * space maps is freed), every translation flushed from S's set
 * first. Pages whose frames are S's alone go in batches through
 * space_unmap_run; a page whose frame is shared is unmapped by
 * itself, since the batch's chain runs through a word of the frame
 * (frame->vnext) that only a sole mapper may write. The caller holds
 * the group's mm lock: no other mapper of S and no fork of S
 * meanwhile, so a frame found S's alone stays so. Thread context. */
void space_unmap_pages(struct space *S, uintptr_t va, uint64_t n);

/* MADV_DONTNEED's replace (PLAN.md, m5c): each page of the n from
 * va, n at most SPACE_RUN_MAX, that is mapped and not a zero page
 * becomes a zero page with the permission it had (writable as
 * copy-on-write), in one section of S's lock: every such entry
 * cleared, the fence, one cross-call over the run to S's set, then
 * the zero frame stored in each (a reference taken for each), and,
 * the lock released, each old frame's reference dropped. Another
 * thread of the group that touches a page of the run meanwhile
 * faults on the cleared entry, waits in space_fault for the lock and
 * finds the zero page: the replace is one step to it. False, with
 * nothing changed, only if the zero frame was never made. The caller
 * holds the group's mm lock. Thread context. */
_Bool space_zero_run(struct space *S, uintptr_t va, uint64_t n);

/* space_protect for a program's own request (mprotect): a page asked
 * writable whose frame is shared becomes copy-on-write instead, and
 * writable on its first write. The caller holds the group's mm lock
 * (no fork of S meanwhile). */
void space_protect_user(struct space *S, uintptr_t va, uint64_t prot);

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
