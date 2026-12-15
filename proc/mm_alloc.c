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
#include "syscall/syscall.h"
#include "arch/x86_64/hal/page.h"
#include "arch/x86_64/boot/layout.h"

struct mm *mm_alloc(void)
{
    struct mm *m = kmalloc(sizeof *m);
    if (m == NULL)
        return NULL;
    memset(m, 0, sizeof *m);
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
    n->brk = mm->brk;
    n->mmap_next = mm->mmap_next;
    n->mmap_pages = mm->mmap_pages;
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
        vma_drop(v);
        kfree(v);
        v = next;
    }
}

struct vma *vma_copy(const struct vma *v)
{
    struct vma *n = kmalloc(sizeof *n);
    if (n) {
        *n = *v;
        n->next = NULL;
        vma_pin(n);
    }
    return n;
}

struct space *mm_fork_space(struct mm *n, struct mm *m, struct space *sp)
{
    struct vma **tail = &n->head;
    for (struct vma *v = m->head; v; v = v->next) {
        *tail = vma_copy(v);
        if (!*tail)
            return NULL;
        tail = &(*tail)->next;
        n->nvma++;
    }
    return space_fork(sp);
}

void mm_release_space(struct mm *m, struct space *sp)
{
    struct vma *v = m->head;
    m->head = NULL;
    space_put(sp);
    vma_drain(v);
}

/* The unpublished eager image has already resolved PT_LOAD overlaps.
 * Recover its final runs, skipping holes and including lazy bss. */
bool mm_seed(struct mm *m, uint64_t stack)
{
    struct vma *last = NULL;
    for (uintptr_t p = 0; (p = space_next_mapped(m->space, p, USER_TOP)) < USER_TOP; p += PAGE_SIZE) {
        uint64_t sp;
        if (space_lookup(m->space, p, &sp) == FRAME_NONE)
            panic("mm_seed: missing image page");
        uint64_t prot = sp == SPACE_PROT_NONE ? 0 : PROT_READ |
            (sp == SPACE_PROT_W ? PROT_WRITE : sp == SPACE_PROT_X ? PROT_EXEC : 0);
        uint64_t flags = MAP_PRIVATE | MAP_ANONYMOUS | VMA_MAYWRITE | (p >= stack ? VMA_STACK : VMA_IMAGE);
        if (last && last->end == p && last->flags == flags && last->prot == prot) {
            last->end += PAGE_SIZE;
            continue;
        }
        struct vma *v = vma_copy(&(struct vma){ .va = p, .end = p + PAGE_SIZE, .prot = prot, .flags = flags });
        if (!v)
            return false;
        if (last)
            last->next = v;
        else
            m->head = v;
        last = v;
        m->nvma++;
    }
    return true;
}
