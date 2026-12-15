/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Advisory locks. The table identifies a POSIX owner even during
 * teardown, when the exiting process has detached its table. A flock
 * instead names an open description, regardless of its table. */
#include <stddef.h>
#include "files/flock.h"
#include "files/vfs.h"
#include "files/fd.h"
#include "files/mtab_prims.h"
#include "files/fdcall_prims.h"
#include "memory_management/slab_alloc/slab.h"
#include "scheduler/sleepq.h"
#include "syscall/syscall.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "proc/proc.h"
#include "lib/string.h"

struct record {
    int16_t type, whence;
    int64_t start, len;
    int32_t pid;
};

_Static_assert(sizeof(struct record) == FLOCK_LEN &&
               offsetof(struct record, whence) == 2 &&
               offsetof(struct record, start) == 8 &&
               offsetof(struct record, len) == 16 &&
               offsetof(struct record, pid) == 24, "x86-64 struct flock");

struct advisory {
    struct advisory *next;
    struct fdtable *table;
    struct file *file;
    uint64_t lo, hi;                 /* inclusive, INT64_MAX means EOF */
    int32_t pid;
    int type;
};

/* One mutex also orders waits on different vnodes. Stack records
 * stay linked only while their owner is in wait_for_change. */
struct waiter {
    struct waiter *next;
    struct fdtable *owner, *blocker;
    struct vnode *v;
    uint64_t seq;
};
static struct waiter *waiters;

static struct wchan channel(struct vnode *v)
{
    return (struct wchan){(uint64_t)&v->lock_seq, 0};
}

static void changed(struct vnode *v)
{
    __atomic_add_fetch(&v->lock_seq, 1, __ATOMIC_RELEASE);
    sleepq_wake(channel(v), UINT64_MAX);
}

/* Enter and leave with mount_lock. Ignore edges already invalidated by
 * a wake. A flock wait has no process edge. */
static uint64_t wait_for_change(struct vnode *v, struct fdtable *owner, struct fdtable *blocker)
{
    struct waiter w = {waiters, owner, blocker, v, v->lock_seq};
    if (owner) {
        for (struct waiter *p = waiters; p; p = p->next)
            if (p->owner == blocker && p->blocker == owner && p->seq == p->v->lock_seq)
                return ERR(EDEADLK);
        waiters = &w;
    }
    adaptive_release(&mount_lock);
    uint64_t why = sleepq_wait(channel(v), &v->lock_seq, w.seq, 0, 0);
    adaptive_acquire(&mount_lock);
    if (owner) {
        struct waiter **p = &waiters;
        while (*p != &w)
            p = &(*p)->next;
        *p = w.next;
    }
    return why == SLEEPQ_INTR ? ERR(EINTR) : 0;
}

/* Only close tests the head without mount_lock. Edit through a local
 * head so replace never publishes a transient empty list. */
static struct advisory *head(struct vnode *v)
{
    return __atomic_load_n(&v->locks, __ATOMIC_ACQUIRE);
}

static void publish(struct vnode *v, struct advisory *first)
{
    __atomic_store_n(&v->locks, first, __ATOMIC_RELEASE);
}

static void insert(struct advisory **p, struct advisory *a)
{
    while (*p && (*p)->lo < a->lo)
        p = &(*p)->next;
    a->next = *p;
    *p = a;
}

static struct advisory *conflict(struct vnode *v, const struct advisory *a)
{
    for (struct advisory *p = head(v); p && p->lo <= a->hi; p = p->next) {
        if (a->file ? (!p->file || p->file == a->file) : (!p->table || p->table == a->table))
            continue;
        if (p->hi >= a->lo && (a->type == F_WRLCK || p->type == F_WRLCK))
            return p;
    }
    return NULL;
}

/* A granted lock pins its vnode through file_put's final file_free,
 * after the open description's ordinary vnode reference is gone.
 * The caller returns the extra pin after dropping mount_lock. */
static void remove_whole(struct vnode *v, struct file *f)
{
    struct advisory *first = head(v);
    struct advisory **p = &first;
    while ((*p)->file != f)
        p = &(*p)->next;
    struct advisory *old = *p;
    *p = old->next;
    publish(v, first);
    f->flock_v = NULL;
    kfree(old);
    changed(v);
}

void flock_release(struct file *f)
{
    struct vnode *v = f->flock_v;
    adaptive_acquire(&mount_lock);
    remove_whole(v, f);
    adaptive_release(&mount_lock);
    vnode_put(v);
}

static uint64_t whole(struct file *f, int type, bool nb)
{
    struct vnode *v = f->v;
    struct advisory a = {.file = f, .hi = INT64_MAX, .type = type};
    uint64_t r = 0;
    adaptive_acquire(&mount_lock);
    for (;;) {
        if (f->flock_v) {
            struct advisory *old = head(v);
            while (old->file != f)
                old = old->next;
            if (old->type == type)
                break;
            if (type != F_UNLCK && !conflict(v, &a)) {
                old->type = type;
                changed(v);
                break;
            }
            /* Even a failed nonblocking upgrade loses the old lock. */
            remove_whole(v, f);
            adaptive_release(&mount_lock);
            vnode_put(v);
            if (type == F_UNLCK || nb)
                return type == F_UNLCK ? 0 : ERR(EAGAIN);
            adaptive_acquire(&mount_lock);
            continue;
        }
        if (type == F_UNLCK)
            break;
        if (!conflict(v, &a)) {
            struct advisory *n = kmalloc(sizeof *n);
            if (!n) {
                r = ERR(ENOLCK);
                break;
            }
            *n = a;
            f->flock_v = vnode_get(v);
            struct advisory *first = head(v);
            insert(&first, n);
            publish(v, first);
            break;
        }
        r = nb ? ERR(EAGAIN) : wait_for_change(v, NULL, NULL);
        if (r)
            break;
    }
    adaptive_release(&mount_lock);
    return r;
}

uint64_t sys_flock(uint64_t fd, uint64_t op)
{
    struct file *f = fd_file(fd);
    if (!f)
        return ERR(EBADF);
    unsigned mode = (unsigned)op & ~LOCK_NB;
    uint64_t r;
    if (file_is_path(f))
        r = ERR(EBADF);
    else if (mode != LOCK_SH && mode != LOCK_EX && mode != LOCK_UN)
        r = ERR(EINVAL);
    else if (!f->v)
        r = ERR(EBADF);
    else
        r = whole(f, mode == LOCK_SH ? F_RDLCK : mode == LOCK_EX ? F_WRLCK : F_UNLCK, op & LOCK_NB);
    file_put(f);
    return r;
}

/* Reserve everything before mutating. At most one old interval can
 * straddle both ends. Same-type neighbours are already maximal. */
static uint64_t replace(struct vnode *v, struct advisory a)
{
    struct advisory *right = NULL, *fresh = NULL;
    struct advisory *first = head(v);
    for (struct advisory *p = first; p; p = p->next) {
        if (p->table != a.table)
            continue;
        if (p->type == a.type && p->lo <= a.hi + 1 && a.lo <= p->hi + 1) {
            if (p->lo < a.lo)
                a.lo = p->lo;
            if (p->hi > a.hi)
                a.hi = p->hi;
        } else if (p->lo < a.lo && p->hi > a.hi) {
            right = kmalloc(sizeof *right);
            if (!right)
                return ERR(ENOLCK);
            *right = *p;
            right->lo = a.hi + 1;
            break;
        }
    }
    if (a.type != F_UNLCK) {
        fresh = kmalloc(sizeof *fresh);
        if (!fresh) {
            if (right)
                kfree(right);
            return ERR(ENOLCK);
        }
        *fresh = a;
    }
    struct advisory **link = &first;
    while (*link) {
        struct advisory *p = *link;
        if (p->table != a.table || p->hi < a.lo || p->lo > a.hi) {
            link = &p->next;
        } else if (p->lo < a.lo) {
            p->hi = a.lo - 1;
            link = &p->next;
        } else {
            *link = p->next;
            if (p->hi > a.hi) {
                p->lo = a.hi + 1;
                right = p;
            } else {
                kfree(p);
            }
        }
    }
    if (right)
        insert(&first, right);
    if (fresh)
        insert(&first, fresh);
    publish(v, first);
    changed(v);
    return 0;
}

static void posix_lock_release_proc(struct vnode *v, struct fdtable *t)
{
    /* The fd lock's release exchange orders slot removal before this
     * test. Never follow the sampled pointer outside mount_lock. */
    if (!head(v))
        return;
    adaptive_acquire(&mount_lock);
    struct advisory *first = head(v);
    struct advisory **link = &first;
    bool removed = false;
    while (*link) {
        struct advisory *p = *link;
        if (p->table == t) {
            *link = p->next;
            kfree(p);
            removed = true;
        } else {
            link = &p->next;
        }
    }
    if (removed) {
        publish(v, first);
        changed(v);
    }
    adaptive_release(&mount_lock);
}

void file_close_put(struct fdtable *t, struct file *f)
{
    if (f->v)
        posix_lock_release_proc(f->v, t);
    file_put(f);
}

static uint64_t normalize(struct file *f, const struct record *l, struct advisory *a)
{
    int64_t base = 0, start;
    if (l->whence == SEEK_CUR || l->whence == SEEK_END) {
        file_pos_lock(f);
        base = l->whence == SEEK_CUR ? f->pos : f->v->size;
        file_pos_unlock(f);
    } else if (l->whence != SEEK_SET) {
        return ERR(EINVAL);
    }
    if (__builtin_add_overflow(base, l->start, &start))
        return ERR(EOVERFLOW);
    if (start < 0)
        return ERR(EINVAL);
    if (l->len < 0) {
        if (start + l->len < 0)
            return ERR(EINVAL);
        a->lo = start + l->len;
        a->hi = start - 1;
    } else {
        a->lo = start;
        a->hi = l->len ? a->lo + l->len - 1 : INT64_MAX;
        if (a->hi > INT64_MAX)
            return ERR(EOVERFLOW);
    }
    return 0;
}

uint64_t posix_lock(struct fdtable *t, uint64_t fd, struct file *f, uint64_t cmd)
{
    struct thread *self = thread_self();
    struct record l;
    memcpy(&l, self->exec->scratch, sizeof l);
    struct vnode *v = f->v;
    if (!v)
        return ERR(EBADF);
    if (l.type != F_RDLCK && l.type != F_WRLCK && (l.type != F_UNLCK || cmd == F_GETLK))
        return ERR(EINVAL);
    struct advisory a = {.table = t, .type = l.type, .pid = self->proc ? self->proc->pid : 0};
    uint64_t r = normalize(f, &l, &a);
    if (r)
        return r;
    if (cmd == F_GETLK) {
        adaptive_acquire(&mount_lock);
        struct advisory *p = conflict(v, &a);
        l.type = p ? p->type : F_UNLCK;
        if (p) {
            l.whence = SEEK_SET;
            l.start = p->lo;
            l.len = p->hi == INT64_MAX ? 0 : p->hi - p->lo + 1;
            l.pid = p->pid;
        }
        adaptive_release(&mount_lock);
        memcpy(self->exec->scratch, &l, sizeof l);
        return 0;
    }
    if ((a.type == F_WRLCK && !file_writable(f)) || (a.type == F_RDLCK && !file_readable(f)))
        return ERR(EBADF);
    for (;;) {
        /* Serialize installation with close, including a close while
         * asleep. Never wait on a channel holding the table lock. */
        adaptive_acquire(&t->lock);
        if (fd >= t->size || t->slots[fd].file != f) {
            adaptive_release(&t->lock);
            return ERR(EBADF);
        }
        adaptive_acquire(&mount_lock);
        struct advisory *p = a.type == F_UNLCK ? NULL : conflict(v, &a);
        if (!p) {
            r = replace(v, a);
            adaptive_release(&mount_lock);
            adaptive_release(&t->lock);
            return r;
        }
        adaptive_release(&t->lock);
        r = cmd == F_SETLK ? ERR(EAGAIN) : wait_for_change(v, t, p->table);
        adaptive_release(&mount_lock);
        if (r)
            return r;
    }
}
