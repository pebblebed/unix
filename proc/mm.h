/* Copyright 2026 Pebblebed Management Company, LLC. */
/* An address space as its programs keep it: the space (vm/space.h),
 * the one lock under which its memory calls run, and the bookkeeping
 * of what those calls have given (proc/INVARIANTS.md, "One mm a
 * space"; PLAN.md, m6). One of clone's shareable resources, reached
 * through a counted reference like the descriptor table and the
 * filesystem context: clone with CLONE_VM shares the caller's
 * (threads of one group, and a second group on the same space
 * alike), clone without it takes a copy whose space shares the
 * caller's pages copy-on-write, exec takes a fresh one. A space with
 * a thread group on it has exactly one mm, from the space's making
 * to its last put, and the mm holds the space's one reference for
 * every group that shares it. The four functions below are
 * proc/mm.c, generated from proc/mm.lean and proved
 * (proc/mm_thm.lean); the record's storage is proc/mm_alloc.c,
 * trusted. */
#pragma once
#include <stdint.h>
#include "concurrency/adaptive.h"

struct space;
_Bool proc_fault_in(uintptr_t, uint64_t, uint64_t);
struct vnode;

#define USER_VMA_MAX 65536
#define VMA_IMAGE     (1ull << 32)
#define VMA_STACK     (1ull << 33)
#define VMA_HEAP      (1ull << 34)
#define VMA_MAYWRITE  (1ull << 35)

struct vma {
    uint64_t va, end, prot, flags;
    struct vnode *vn;
    uint64_t file_off, file_end;
    struct file *handle;
    struct vma *next;
};

struct mm {
    uint64_t refs;                  /* the groups that share it. Atomic; 1 from mm_new and mm_fork */
    struct space *space;            /* its space, and its reference to it: set at the making and
                                       taken out by the last put, each by an atomic exchange */
    struct vnode *exe;              /* the executable image's vnode, and its counted reference to it
                                       (NULL for init's bootstrap mm): set at the making and taken
                                       out by the last put, each by an atomic exchange */
    /* The user half's bookkeeping beyond the image (proc/sys.c),
     * under lock (class mm, concurrency/LOCKORDER; the space's lock
     * is taken under it): the heap [brk_start, brk) and the mmap
     * area growing down from USER_MMAP_TOP, mmap_next its lowest
     * page so far, mmap_pages the pages ever given (never reused),
     * and the ordered, disjoint mapping list. Each call holds
     * lock from its first lookup to its last vm call, and so does a
     * fork of the space: what one call looked up, no other undoes
     * before the call that relies on it (proc/mm_calls.lean). */
    struct adaptive lock;
    uint64_t brk_start;
    uint64_t brk;
    uint64_t mmap_next;
    uint64_t mmap_pages;
    struct vma *head;
    uint64_t nvma;
    uint64_t edits;
    uint64_t dumpable;              /* under lock, shared by CLONE_VM */
};

uint64_t vma_classify(uint64_t, uint64_t, uint64_t);
uint64_t pager_decide(uint64_t, uint64_t);
void vma_pin(const struct vma *);
void vma_drop(const struct vma *);
void vma_drain(struct vma *);
struct vma *vma_copy(const struct vma *);
/* Fixed replacement in a fresh exec mm, before any segment PTE. */
_Bool mm_image_insert(struct mm *, const struct vma *);
uint64_t proc_fault(struct mm *, uintptr_t, uint64_t);

/* A new mm over S and optional executable image vnode E (NULL for
 * init's bootstrap mm), with no heap, no mapping given and no
 * reservation; S's and E's references, which were the caller's, are
 * the mm's, including E's deny-write hold. NULL when memory is
 * short, leaving both with the caller. Thread context. */
struct mm *mm_new(struct space *S, struct vnode *E);

/* A copy of mm for a fork: a new space that shares mm's pages
 * copy-on-write (vm/space.h, space_fork), a reference to mm's
 * executable vnode with its deny-write hold if non-NULL, and
 * the bookkeeping as it stands, all taken in one section of mm's
 * lock, so no memory call of any group on mm's space runs between
 * the two or inside the fork's walk. NULL when memory is short, with
 * nothing kept. Thread context. The caller is a thread of a group
 * whose mm is mm. */
struct mm *mm_fork(struct mm *mm);

/* Counted references: mm_get takes one and returns mm; mm_put drops
 * one, and the last puts the space, drains the VMA pins, gives up
 * the image hold and vnode (if non-NULL) and frees the record.
 * Thread context with no lock at or
 * below the file layer's ranks for a put that may be the last.
 * mm_get's caller is a thread of a group whose mm is mm, or holds a
 * reference; mm_put's holds the reference it puts, and puts it once. */
struct mm *mm_get(struct mm *mm);
void mm_put(struct mm *mm);

_Bool mm_try_get(struct mm *);
void rmap_link(struct mm *, struct vma *, struct vma *);
void rmap_remove(struct vma *, struct vma *);
uint64_t rmap_pending(uint64_t, uint64_t);
uint64_t rmap_start(uint64_t, uint64_t);
uint64_t rmap_current(uint64_t, uint64_t, uint64_t);
uint64_t vma_access(uint64_t, uint64_t, uint64_t);
uint64_t pager_cacheable(uint64_t, uint64_t);
uint64_t futex_domain(uint64_t, uint64_t, uint64_t);
uint64_t futex_offset(uint64_t, uint64_t, uint64_t, uint64_t);
void futex_clear_wake(uint64_t);
