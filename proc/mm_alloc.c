/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The mm's storage and the copy of its bookkeeping: proc/mm_prims.h.
 * Trusted C (arch/x86_64/INVARIANTS.md, "proc/mm_alloc.c"); the
 * count's four functions are proc/mm.c, generated from proc/mm.lean,
 * whose model takes mm_alloc as handing out a record nobody names,
 * with no space, its lock free and one reference, and mm_free as
 * taking back a record nobody else can reach. */
#include <stddef.h>
#include <stdint.h>
#include "proc/mm_prims.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"
#include "files/vfs.h"
#include "vm/space.h"
#include "memory_management/page_alloc/frame.h"
#include "lib/panic.h"

_Noreturn void mm_overflow(void) { panic("mm reference overflow"); }

void mm_get_live(struct mm *m)
{
    if (!mm_try_get(m))
        panic("mm_get on dead mm");
}

/* Keep mutable intrusive state outside the value copied by snapshot,
 * split and fork. Only heap records have this suffix. */
struct mapped_vma {
    struct vma v;
    struct reverse_link link;
};

static struct reverse_link *link_of(struct vma *v)
{
    return &((struct mapped_vma *)v)->link;
}

static struct page_cache *object(const struct vma *v)
{
    return v->vn ? v->vn->cache : NULL;
}

static struct reverse_link **list_of(struct page_cache *c, uint64_t seen)
{
    return rmap_pending(seen, c->epoch) ? &c->pending : &c->live;
}

static void unlink_locked(struct page_cache *c, struct reverse_link *l)
{
    if (!l->prev) {
        struct reverse_link **head = list_of(c, l->seen);
        if (*head != l)
            panic("missing reverse link");
        *head = l->next;
    }
    rmap_join(l->prev, l->next);
}

static void insert_locked(struct page_cache *c, struct reverse_link *l, uint64_t seen)
{
    struct reverse_link **head = list_of(c, seen);
    l->seen = seen;
    rmap_join(NULL, l);
    rmap_join(l, *head);
    *head = l;
}

/* New coverage is empty, a split inherits the source's debt. A
 * merge takes the older visit. No edit can create debt for an mm
 * that has already been swept, even during repeated splits. */
void rmap_link(struct mm *m, struct vma *v, struct vma *source)
{
    struct page_cache *c = object(v);
    if (!c)
        return;
    struct reverse_link *l = link_of(v);
    adaptive_acquire(c->lock);
    l->owner = m;
    insert_locked(c, l, source ? link_of(source)->seen : c->epoch);
    adaptive_release(c->lock);
}

void rmap_remove(struct vma *v, struct vma *merged)
{
    struct page_cache *c = object(v);
    if (!c)
        return;
    struct reverse_link *l = link_of(v);
    adaptive_acquire(c->lock);
    if (merged && l->seen < link_of(merged)->seen) {
        unlink_locked(c, link_of(merged));
        insert_locked(c, link_of(merged), l->seen);
    }
    unlink_locked(c, l);
    bool wake = c->invalidating;
    if (wake)
        cache_changed(c);
    adaptive_release(c->lock);
    if (wake)
        cache_wake(c);
}

void cache_sweep(struct page_cache *c, uint64_t end, bool shrink, struct frame *tail)
{
    uint64_t whole = (end + FRAME_SIZE - 1) & ~(uint64_t)(FRAME_SIZE - 1);
    uint64_t partial = end - end % FRAME_SIZE;
    for (;;) {
        adaptive_acquire(c->lock);
        if (!c->pending) {
            adaptive_release(c->lock);
            return;
        }
        struct mm *m = c->pending->owner;
        if (!mm_try_get(m)) {
            uint64_t seq = c->seq;
            adaptive_release(c->lock);
            cache_wait(c, seq);
            continue;
        }
        adaptive_release(c->lock);
        adaptive_acquire(&m->lock);
        for (struct vma *v = m->head; v; v = v->next) {
            if (object(v) != c)
                continue;
            uint64_t off = v->file_off, len = v->end - v->va;
            if (tail && partial >= off && partial - off < len)
                space_unmap_match(m->space, v->va + (partial - off), tail);
            uint64_t delta = rmap_start(off, whole) - off;
            if (shrink && delta < len)
                space_unmap_pages(m->space, v->va + delta, (len - delta) / FRAME_SIZE);
        }
        adaptive_acquire(c->lock);
        for (struct vma *v = m->head; v; v = v->next) {
            if (object(v) != c)
                continue;
            struct reverse_link *l = link_of(v);
            if (rmap_pending(l->seen, c->epoch)) {
                unlink_locked(c, l);
                insert_locked(c, l, c->epoch);
            }
        }
        adaptive_release(c->lock);
        adaptive_release(&m->lock);
        mm_put(m);
    }
}

static void release_builders(struct vma *v, struct vma *stop)
{
    for (; v != stop; v = v->next) {
        struct page_cache *c = object(v);
        if (!c)
            continue;
        adaptive_acquire(c->lock);
        if (!c->builders)
            panic("fork reservation underflow");
        bool wake = !--c->builders && c->intent;
        if (wake)
            cache_changed(c);
        adaptive_release(c->lock);
        if (wake)
            cache_wake(c);
    }
}

static void reserve_builders(struct mm *m)
{
restart:
    for (struct vma *v = m->head; v; v = v->next) {
        struct page_cache *c = object(v);
        if (!c)
            continue;
        adaptive_acquire(c->lock);
        if (c->intent) {
            uint64_t seq = c->seq;
            struct vnode *vn = vnode_get(v->vn);
            adaptive_release(c->lock);
            release_builders(m->head, v);
            adaptive_release(&m->lock);
            cache_wait(c, seq);
            vnode_put(vn);
            adaptive_acquire(&m->lock);
            goto restart;
        }
        if (c->builders == UINT64_MAX)
            panic("fork reservation overflow");
        c->builders++;
        adaptive_release(c->lock);
    }
}

struct mm *mm_alloc(void)
{
    struct mm *m = kmalloc(sizeof *m);
    if (m == NULL)
        return NULL;
    memset(m, 0, sizeof *m);
    m->dumpable = 1;
    m->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_MM);
    /* The count last, and not a plain store: the model's is an
     * exchange, so nothing of the record waits in a store buffer
     * when the caller goes on (proc/mm_thm.lean, prog_storeFree). */
    __atomic_store_n(&m->refs, 1, __ATOMIC_SEQ_CST);
    return m;
}

void mm_free(struct mm *mm)
{
    vma_drain(mm->head); /* partial fork, after dropping parent lock */
    kfree(mm);
}

void mm_account_copy(struct mm *n, const struct mm *mm)
{
    n->brk_start = mm->brk_start;
    n->dumpable = mm->dumpable;
    n->brk = mm->brk;
    n->mmap_next = mm->mmap_next;
    n->mmap_pages = mm->mmap_pages;
    for (struct vma *v = n->head; v; v = v->next)
        rmap_link(n, v, NULL);
    release_builders(n->head, NULL);
}

void vma_pin(const struct vma *v)
{
    if (v->vn)
        vnode_get(v->vn);
    if (v->handle)
        file_get(v->handle);
}

void vma_drop(const struct vma *v)
{
    if (v->handle)
        file_put(v->handle);
    if (v->vn)
        vnode_put(v->vn);
}

void vma_drain(struct vma *v)
{
    while (v) {
        struct vma *next = v->next;
        if (v->handle && v->vn->ops->page_unmap)
            v->vn->ops->page_unmap(v->handle);
        vma_drop(v);
        kfree(v);
        v = next;
    }
}

struct vma *vma_copy(const struct vma *v)
{
    struct vma *n = kmalloc(sizeof(struct mapped_vma));
    if (n) {
        *n = *v;
        n->next = NULL;
        vma_pin(n);
    }
    return n;
}

struct space *mm_fork_space(struct mm *n, struct mm *m, struct space *sp)
{
    reserve_builders(m);
    struct vma **tail = &n->head;
    for (struct vma *v = m->head; v; v = v->next) {
        *tail = vma_copy(v);
        if (!*tail) {
            release_builders(m->head, NULL);
            return NULL;
        }
        tail = &(*tail)->next;
        n->nvma++;
    }
    struct space *child = space_fork(sp);
    if (!child)
        release_builders(m->head, NULL);
    return child;
}

void mm_release_space(struct mm *m, struct space *sp)
{
    struct vma *v = m->head;
    m->head = NULL;
    space_put(sp);
    for (struct vma *p = v; p; p = p->next)
        rmap_remove(p, NULL);
    vma_drain(v);
}
