/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The operations of the filesystem "fuse" (PLAN.md, u1e; doc/
 * fuse-survey.md, sections 2 and 3; files/INVARIANTS.md, "vnode_ops"
 * and "file_ops"): each a request to the daemon over the connection
 * (files/fuse.h) and its reply, read by files/fuse_reply.c. Trusted C
 * (arch/x86_64/INVARIANTS.md has its line).
 *
 * Regular files share cached pages. Lookup and stat always ask
 * the daemon, ignoring its timeouts. What is
 * kept of a node is what cannot change while its vnode lives: its
 * node id, its file type (an answer that gives a node another type
 * is EIO). A directory also tracks its parent for "..".
 *
 * The daemon is not trusted. A reply's length is the connection's
 * (never more than the buffer it was given: fuse.h), and its bytes
 * are looked at only by fuse_reply.c's functions, which refuse a
 * reply of any length but its shape's; what they refuse is EIO here.
 * READ's bytes are copied, not looked at. No lock is held across a
 * request: a daemon that never answers holds its callers, each
 * killable, and nothing else.
 *
 * Positioned I/O uses the calling thread's offset. The file layer
 * calls ordinary read, write, readdir and lseek holding the file's
 * pos_lock (files/calls.c). An operation here
 * marks the file busy under that lock, releases it for the request,
 * and takes it again to move the position and clear the mark, so the
 * lock is never held across a daemon's answer and FILE_MAX stays its
 * bound; a second caller on the same open file sleeps on the mark,
 * the lock released, and a dying one leaves. A write batch can
 * take several requests. Threads using one open file at once
 * may interleave by read chunk or write batch,
 * where the reference kernel serialises whole calls. */
#include <stdbool.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/reclaim.h"
#include "vm/space.h"
#include "memory_management/page_alloc/frame.h"
#include "files/fuse.h"
#include "files/fuse_fs.h"
#include "files/pack_prims.h"
#include "lib/panic.h"
#include "lib/string.h"
#include "memory_management/slab_alloc/slab.h"
#include "scheduler/sleepq.h"
#include "proc/proc.h"
#include "threads/thread.h"
#include "scheduler/ccb.h"
#include "threads/thread_prims.h"

extern uint64_t fuse_fatal(void);       /* files/fuse_glue.c: the calling thread is dying */
#define FF_SIG_TICKS 10
#define FUSE_EXIT_WRITEBACK_TICKS 10

_Static_assert(FUSE_DIR_BUF <= KMALLOC_MAX && FUSE_DIR_BUF <= FUSE_IO_MAX, "a READDIR's reply fits its buffer");
_Static_assert(SYS_WRITE_MAX <= FUSE_IO_MAX, "a chunk's READ is within the connection's largest reply");
_Static_assert(NAME_MAX + 1 <= FUSE_ARG_MAX, "a LOOKUP's name fits a request");

/* --- Requests -------------------------------------------------------- */

/* One request and its reply: 0 with *rlen bytes at reply, or the
 * error (the daemon's own, ENOTCONN, EINTR for a dying caller, EIO
 * for a reply longer than cap). INIT's answer is waited for first. */
static uint64_t call(struct fusefs *fs, uint32_t op, uint64_t nodeid, const void *arg, uint64_t arglen,
                     void *reply, uint64_t cap, uint64_t *rlen)
{
    uint64_t r = fusefs_ready(fs);
    if (r != 0)
        return r;
    struct fuse_req q = { .opcode = op, .nodeid = nodeid, .arg = arg, .arglen = arglen, .reply = reply, .cap = cap };
    r = fuse_request(fs->conn, &q);
    if (r == 0)
        *rlen = q.rlen;
    return r;
}

/* FORGET(nodeid, count): queued, not waited for; lost with the
 * connection, which ends the daemon's count too. */
static void forget(struct fusefs *fs, uint64_t nodeid, uint64_t count)
{
    struct { uint64_t nlookup; } in = { .nlookup = count };
    struct fuse_req q = { .opcode = FUSE_FORGET, .nodeid = nodeid, .arg = &in, .arglen = sizeof in };
    (void)fuse_request_noreply(fs->conn, &q);
}

/* --- The instance's vnodes, counted (the table is files/fuse_node.c's) */

/* Count child references in linear time. Every parent is either
 * the root or pinned in this table by its child. The lock excludes
 * eviction and parent changes throughout all three passes. */
uint64_t fusefs_held(struct fusefs *fs, uint64_t root_extra)
{
    struct fuse_nodes *t = fs->nodes;
    adaptive_acquire(&t->lock);
    fs->root.children = 0;
    for (uint64_t i = 0; i < FUSE_NODES_MAX; i++) {
        struct vnode *v = fnode_slot(t, i)->nvn;
        if (v != NULL)
            fuse_node_of(v)->children = 0;
    }
    for (uint64_t i = 0; i < FUSE_NODES_MAX; i++) {
        struct vnode *v = fnode_slot(t, i)->nvn;
        if (v != NULL)
            fuse_node_of(v)->parent->children++;
    }
    uint64_t held = __atomic_load_n(&fs->root.v.refs, __ATOMIC_ACQUIRE) != root_extra + fs->root.children;
    for (uint64_t i = 0; i < FUSE_NODES_MAX && !held; i++) {
        struct vnode *v = fnode_slot(t, i)->nvn;
        if (v != NULL)
            held = __atomic_load_n(&v->refs, __ATOMIC_ACQUIRE) != 1 + fuse_node_of(v)->children;
    }
    adaptive_release(&t->lock);
    return held;
}

void fusefs_drain(struct fusefs *fs)
{
    for (;;) {
        struct fuse_evicted ev;
        struct vnode *v = fnode_evict(fs->nodes, &ev);
        if (v == NULL)
            break;
        vnode_put(v);                   /* the last: its release frees it and puts its parent */
    }
    for (uint64_t i = 0; i < FUSE_NODES_MAX; i++)
        if (fnode_slot(fs->nodes, i)->nvn != NULL)
            panic("fusefs: node %lu held at the unmount", fnode_slot(fs->nodes, i)->nid);
}

/* --- Vnodes ---------------------------------------------------------- */

/* A read pin can outlive removal. Dirty state is under page_lock.
 * Each bucket owns one reference per slot. */
struct fuse_page {
    uint64_t off;
    struct frame *frame;
    struct fuse_page *next, *batch;
    bool dirty, sending;
};

static struct fuse_page **slot(struct fuse_node *n, uint64_t off)
{
    struct fuse_page **p = &n->pages[off / FRAME_SIZE % 32];
    while (*p && (*p)->off != off)
        p = &(*p)->next;
    return p;
}

static void discard(struct fuse_page *p)
{
    frame_drop(p->frame);
    kfree(p);
}

/* frame_lock protects FIFO links and scanner ownership. A scanner
 * borrows only the node storage, never its parent or mount. Last
 * release can thus retire a scanned node without blocking drain. */
static struct fuse_node *head, **tail = &head;

static void unqueue(struct fuse_node *n)
{
    if (!n->prev)
        return;
    *n->prev = n->next;
    if (n->next)
        n->next->prev = n->prev;
    else
        tail = n->prev;
    n->prev = NULL;
}

/* Called under both page_lock and frame_lock. */
static void queue_node(struct fuse_node *n)
{
    if (n->scanning || n->retired)
        return;
    if (!n->resident) {
        unqueue(n);
    } else if (!n->prev) {
        n->prev = tail;
        n->next = NULL;
        *tail = n;
        tail = &n->next;
    }
}

static void free_pages(struct fuse_node *n)
{
    for (unsigned i = 0; i < 32; i++)
        while (n->pages[i]) {
            struct fuse_page *p = n->pages[i];
            n->pages[i] = p->next;
            discard(p);
        }
    kfree(n);
}

/* intent excludes other mutations. Only finite fork builders and
 * reverse walks can delay admission. No daemon wait owns this gate. */
static void sweep(struct page_cache *c, uint64_t end, bool shrink, struct frame *f)
{
    if (c->epoch == UINT64_MAX || c->pending)
        panic("fuse cache epoch");
    c->epoch++;
    c->invalidating = true;
    c->pending = c->live;
    c->live = NULL;
    adaptive_release(c->lock);
    cache_sweep(c, end, shrink, f);
    adaptive_acquire(c->lock);
}

/* Serialize the daemon's size changes and writes. This mark never
 * blocks a fault, a read, a reverse walk or the daemon's reply. */
static struct wchan io_chan(struct fuse_node *n)
{
    return (struct wchan){ .a = (uint64_t)n, .b = 0xf5b6 };
}

static uint64_t io_begin(struct fuse_node *n)
{
    for (;;) {
        adaptive_acquire(&n->page_lock);
        if (!n->writing) {
            __atomic_store_n(&n->writing, 1, __ATOMIC_RELEASE);
            adaptive_release(&n->page_lock);
            return 0;
        }
        adaptive_release(&n->page_lock);
        if (fuse_fatal())
            return ERR(EINTR);
        sleepq_wait(io_chan(n), &n->writing, 1, FF_SIG_TICKS, SLEEPQ_UNINTERRUPTIBLE);
    }
}

static uint64_t writeback(struct fuse_node *, struct file *, uint64_t, uint64_t);

/* The FIFO owns a vnode reference through the worker's file_put.
 * Use global wake addresses so the last decrement can be the last
 * access to the mount. The lookup reference pins a waiting mount. */
static struct adaptive wb_lock = ADAPTIVE_INIT(ADAPTIVE_FUSE);
static struct fuse_node *wb_head, **wb_tail = &wb_head;
static uint64_t wb_seq;
static const struct wchan wb_ready = { .a = (uint64_t)&wb_head };
static const struct wchan wb_done = { .a = (uint64_t)&wb_seq };

/* Called with writing reserved and page_lock dropped. */
static void wb_enqueue(struct fuse_node *n)
{
    adaptive_acquire(&wb_lock);
    if (!n->wb_queued) {
        n->wb_queued = true;
        vnode_get(&n->v);
        __atomic_add_fetch(&n->fs->wb_count, 1, __ATOMIC_RELEASE);
        n->wb_next = NULL;
        *wb_tail = n;
        wb_tail = &n->wb_next;
        __atomic_add_fetch(&wb_seq, 1, __ATOMIC_RELEASE);
    }
    adaptive_release(&wb_lock);
    sleepq_wake(wb_ready, 1);
}

void fusefs_sync(struct mount *m)
{
    struct fusefs *fs = m->priv;
    uint64_t count;
    while ((count = __atomic_load_n(&fs->wb_count, __ATOMIC_ACQUIRE)) && !fuse_fatal())
        sleepq_wait(wb_done, &fs->wb_count, count, FF_SIG_TICKS, SLEEPQ_UNINTERRUPTIBLE);
}

/* Complete any unmap handed to this writer before giving up its
 * turn. A reverse walk can itself take the last mm reference. */
static void io_end(struct fuse_node *n, bool background)
{
    struct thread *t = thread_self();
    bool exiting = t->proc && !t->space && !t->fuse_exit_until;
    struct file *put = NULL;
    adaptive_acquire(&n->page_lock);
    bool failed = false;
    while (n->drain && n->writer) {
        n->drain = false;
        adaptive_release(&n->page_lock);
        if (exiting && !t->fuse_exit_until)
            t->fuse_exit_until = __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED) +
                                 FUSE_EXIT_WRITEBACK_TICKS;
        uint64_t r = writeback(n, NULL, 0, UINT64_MAX);
        adaptive_acquire(&n->page_lock);
        failed = r && r != ERR(EINTR);
        /* A racing store gets another pass at the FIFO tail. */
        if (n->dirty && (r == ERR(EINTR) || (!r && background))) {
            adaptive_release(&n->page_lock);
            wb_enqueue(n);
            adaptive_acquire(&n->page_lock);
            break;
        }
        if (failed)
            n->error = r;
    }
    if (exiting)
        t->fuse_exit_until = 0;
    if (failed && !n->cache.live && !n->cache.pending) {
        for (unsigned i = 0; i < 32; i++)
            for (struct fuse_page *p = n->pages[i]; p; p = p->next)
                p->dirty = false;
        n->dirty = 0;
    }
    if (!n->dirty) {
        put = n->writer;
        n->writer = NULL;
    }
    __atomic_store_n(&n->writing, 0, __ATOMIC_RELEASE);
    adaptive_release(&n->page_lock);
    sleepq_wake(io_chan(n), UINT64_MAX);
    if (put)
        file_put(put);
}

void fusewb(void *arg)
{
    (void)arg;
    for (;;) {
        adaptive_acquire(&wb_lock);
        struct fuse_node *n = wb_head;
        if (!n) {
            uint64_t seq = __atomic_load_n(&wb_seq, __ATOMIC_ACQUIRE);
            adaptive_release(&wb_lock);
            sleepq_wait(wb_ready, &wb_seq, seq, 0, SLEEPQ_UNINTERRUPTIBLE);
            continue;
        }
        wb_head = n->wb_next;
        if (!wb_head)
            wb_tail = &wb_head;
        adaptive_release(&wb_lock);

        struct fusefs *fs = n->fs;
        if (io_begin(n))
            panic("fusewb interrupted");
        /* Only the writing owner can enqueue. From here a fresh
         * interruption takes its own reference and count. */
        adaptive_acquire(&wb_lock);
        n->wb_queued = false;
        adaptive_release(&wb_lock);
        adaptive_acquire(&n->page_lock);
        n->drain = true;
        adaptive_release(&n->page_lock);
        io_end(n, true);
        vnode_put(&n->v);
        __atomic_sub_fetch(&fs->wb_count, 1, __ATOMIC_RELEASE);
        sleepq_wake(wb_done, UINT64_MAX);
    }
}

static void drain(struct fuse_node *n)
{
    adaptive_acquire(&n->page_lock);
    if (!n->writer) {
        adaptive_release(&n->page_lock);
        return;
    }
    n->drain = true;
    if (n->cache.intent || n->writing) {
        adaptive_release(&n->page_lock);
        return;
    }
    __atomic_store_n(&n->writing, 1, __ATOMIC_RELEASE);
    adaptive_release(&n->page_lock);
    io_end(n, false);
}

static void ff_unmap(struct file *f)
{
    struct fuse_node *n = fuse_node_of(f->v);
    adaptive_acquire(&n->page_lock);
    bool last = !n->cache.live && !n->cache.pending;
    adaptive_release(&n->page_lock);
    if (last || (f->flags & FILE_WRITE))
        drain(n);
}

static void ff_expose(struct file *f, uint64_t off)
{
    struct fuse_node *n = fuse_node_of(f->v);
    struct fuse_page *p = *slot(n, off);
    if (!p->dirty)
        n->dirty++;
    p->dirty = true;
    if (!n->writer)
        n->writer = file_get(f);
}

static void begin_change(struct page_cache *c)
{
    c->intent = true;
    while (c->builders) {
        uint64_t seq = c->seq;
        adaptive_release(c->lock);
        cache_wait(c, seq);
        adaptive_acquire(c->lock);
    }
}

static void finish_change(struct fuse_node *n)
{
    struct page_cache *c = &n->cache;
    adaptive_acquire(&frame_lock);
    queue_node(n);
    adaptive_release(&frame_lock);
    bool pending = n->drain && !n->writing;
    c->intent = c->invalidating = false;
    cache_changed(c);
    adaptive_release(c->lock);
    cache_wake(c);
    if (pending)
        drain(n);
}

enum change { REOPEN, WRITE_RANGE, RESIZE, REFRESH, TRIM };

/* Drop matching canonical aliases only. Shrink also revokes private
 * pages past EOF. Keep dirty prefixes and zero the new tail.
 * Advance the epoch even without a resident hit. */
static void invalidate(struct fuse_node *n, enum change why, uint64_t start, uint64_t end,
                       const struct record_msg *msg, uint64_t base)
{
    struct page_cache *c = n->v.cache;
    if (!c)
        return;
    if (why == TRIM) {
        /* Close can run during a reverse walk. Never wait for a
         * gate or revoke a mapping just to shed a stream's pages. */
        adaptive_acquire(c->lock);
        if (!n->resident || c->intent || c->builders || c->live || c->pending) {
            adaptive_release(c->lock);
            return;
        }
    } else {
        cache_enter(c, NULL);
    }
    uint64_t old = n->v.size;
    if (why == REFRESH && (old == end || start < n->version || n->writing)) {
        adaptive_release(c->lock);
        return;
    }
    begin_change(c);
    bool resize = why == RESIZE || why == REFRESH;
    bool shrink = resize && end < old;
    if (resize || (why == WRITE_RANGE && end > old))
        n->v.size = end;
    n->version = __atomic_add_fetch(&n->fs->changes, 1, __ATOMIC_ACQ_REL);
    if (!n->version)
        panic("fuse version overflow");
    if (shrink)
        sweep(c, end, true, NULL);
    for (unsigned i = 0; i < 32; i++) {
        struct fuse_page **link = &n->pages[i];
        while (*link) {
            struct fuse_page *p = *link;
            bool overlap = p->off < end && start < p->off + FRAME_SIZE;
            bool boundary = end > old && p->off <= old && old - p->off < FRAME_SIZE;
            if (why == WRITE_RANGE && !overlap && !boundary) {
                link = &p->next;
                continue;
            }
            if ((p->dirty || p->sending) && (!shrink || p->off < end)) {
                if (why == WRITE_RANGE || resize) {
                    sweep(c, p->off, false, p->frame);
                    uint8_t *bytes = frame_virt(p->frame);
                    uint64_t from = why == WRITE_RANGE && end <= old ? UINT64_MAX :
                                    old < end ? old : end;
                    if (from >= p->off && from - p->off < FRAME_SIZE)
                        memset(bytes + from - p->off, 0, FRAME_SIZE - (from - p->off));
                    if (why == WRITE_RANGE && overlap) {
                        uint64_t a = start > p->off ? start : p->off;
                        uint64_t b = end < p->off + FRAME_SIZE ? end : p->off + FRAME_SIZE;
                        record_msg_copy(bytes + (a - p->off), msg, a - base, b - a);
                    }
                }
                link = &p->next;
                continue;
            }
            if ((!shrink || p->off < end) && c->live)
                sweep(c, p->off, false, p->frame);
            *link = p->next;
            n->resident--;
            if (p->dirty)
                n->dirty--;
            discard(p);
        }
    }
    if (!c->invalidating)
        sweep(c, 0, false, NULL);
    finish_change(n);
}

enum reclaim_result fuse_reclaim_one(struct fuse_node *source)
{
    adaptive_acquire(&frame_lock);
    /* A buffered reader pins its node. A non-NULL backlink means
     * the FIFO still owns it and no other scanner has it. */
    struct fuse_node *n = source ? (source->prev ? source : NULL) : head;
    if (n) {
        unqueue(n);
        n->scanning = true;
    }
    adaptive_release(&frame_lock);
    if (!n)
        return RECLAIM_EMPTY;

    struct page_cache *c = &n->cache;
    adaptive_acquire(c->lock);
    bool drop = false;
    struct fuse_page **link = NULL;
    for (unsigned i = 0; i < 32 && !link; i++) {
        struct fuse_page **candidate = &n->pages[n->cursor++ % 32];
        if (*candidate && !(*candidate)->dirty && !(*candidate)->sending)
            link = candidate;
    }
    if (reclaim_isolate(link != NULL, c->intent || c->invalidating ||
                        c->pending || c->epoch == UINT64_MAX, c->builders)) {
        struct fuse_page *p = *link;
        struct frame *f = p->frame;
        frame_share(f);
        c->intent = true;
        sweep(c, p->off, false, f);
        bool valid = reclaim_recheck(*link == p && p->frame == f, !p->dirty && !p->sending &&
                                     f->owner == FRAME_OWNER_FUSE);
        uint64_t d = __atomic_load_n(&f->dropped, __ATOMIC_ACQUIRE);
        uint64_t s = __atomic_load_n(&f->shared, __ATOMIC_ACQUIRE);
        drop = reclaim_drop(valid, s, d);
        if (drop) {
            *link = p->next;
            n->resident--;
            discard(p);
        }
        frame_drop(f);
        finish_change(n);
        adaptive_acquire(c->lock);
    }
    adaptive_acquire(&frame_lock);
    n->scanning = false;
    bool retired = n->retired;
    queue_node(n);
    adaptive_release(&frame_lock);
    adaptive_release(c->lock);
    if (retired)
        free_pages(n);
    return drop ? RECLAIM_FREED : RECLAIM_SKIP;
}

static void node_free(struct fuse_node *n)
{
    if (n->text != NULL)
        kfree(n->text);
    kfree(n);
}

/* The last reference to a vnode the table gave up (fnode_evict's
 * caller put it): nothing names it. The root's count reaches zero
 * never: the unmount frees it. */
static void ff_release(struct vnode *v)
{
    struct fuse_node *n = fuse_node_of(v);
    struct fuse_node *p = n->parent;
    if (p == NULL)
        panic("fusefs: the root released");
    if (v->cache) {
        adaptive_acquire(n->cache.lock);
        adaptive_acquire(&frame_lock);
        unqueue(n);
        n->retired = true;
        bool scanning = n->scanning;
        adaptive_release(&frame_lock);
        adaptive_release(n->cache.lock);
        if (!scanning)
            free_pages(n);
    } else {
        node_free(n);
    }
    vnode_put(&p->v);
}

static bool same_type(const struct vnode *v, uint64_t mode)
{
    return (v->mode & S_IFMT) == (mode & S_IFMT);
}

/* A symbolic link's target, asked once, when its vnode is made: the
 * walk reads vnode.link with no lock (files/vfs.h), and a link's
 * target cannot change while the link is the same node. At most
 * PATH_MAX_KERNEL - 1 bytes (a longer reply is EIO); the text ends
 * at its first NUL. */
static uint64_t node_readlink(struct fusefs *fs, struct fuse_node *n)
{
    char *t = kmalloc(PATH_MAX_KERNEL);
    if (t == NULL)
        return ERR(ENOMEM);
    uint64_t len = 0;
    uint64_t r = call(fs, FUSE_READLINK, n->nodeid, NULL, 0, t, PATH_MAX_KERNEL - 1, &len);
    if (r == 0 && fuse_reply_read(len, PATH_MAX_KERNEL - 1) != 0)
        r = ERR(EIO);
    if (r == 0 && (len == 0 || t[0] == 0))
        r = ERR(ENOENT);                 /* an empty target names nothing (the reference kernel's answer
                                            to following it; here the link itself is not made) */
    if (r != 0) {
        kfree(t);
        return r;
    }
    t[len] = 0;
    n->text = t;
    n->v.link = t;
    n->v.size = strlen(t);
    return 0;
}

/* The vnode named by an entry in `dir`, with a reference
 * for the caller. The daemon has counted the lookup; where no vnode
 * comes of it, the count is given back by a FORGET. */
static uint64_t node_for(struct fuse_node *dir, const struct fuse_rattr *a, uint64_t version, struct vnode **out)
{
    struct fusefs *fs = dir->fs;
    struct fuse_node *n = kmalloc(sizeof *n);
    if (n == NULL) {
        forget(fs, a->nodeid, 1);
        return ERR(ENOMEM);
    }
    memset(n, 0, sizeof *n);
    n->fs = fs;
    n->nodeid = a->nodeid;
    n->parent = dir;
    n->v.ops = &fusefs_vops;
    n->v.mnt = dir->v.mnt;
    n->v.mode = (uint32_t)(a->mode & (S_IFMT | 07777));
    n->v.ino = a->ino;
    n->v.size = a->size;
    if (S_ISREG(n->v.mode)) {
        n->page_lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_TMPNODE);
        cache_init(&n->v, &n->cache, &n->page_lock);
    }
    n->v.nlink = a->nlink;
    n->v.rdev = a->rdev;
    n->v.priv = n;
    n->v.refs = 1;                       /* the caller's */
    uint64_t r = 0;
    if (S_ISLNK(n->v.mode))
        r = node_readlink(fs, n);
    if (r != 0) {
        node_free(n);
        forget(fs, a->nodeid, 1);
        return r;
    }
    /* Publish the parent reference with the vnode. A rename may
     * transfer it as soon as fnode_get releases the table lock. */
    vnode_get(&dir->v);
    struct vnode *v = fnode_get(fs->nodes, a->nodeid, &n->v);
    if (v == NULL) {                    /* full: one vnode nothing holds makes room */
        struct fuse_evicted ev;
        struct vnode *old = fnode_evict(fs->nodes, &ev);
        if (old != NULL) {
            /* Only the table held old. Every rejected hit has
             * recorded its FORGET before dropping its reference. */
            uint64_t sent = __atomic_load_n(&fuse_node_of(old)->forgotten, __ATOMIC_ACQUIRE);
            forget(fs, ev.nodeid, ev.count - sent);
            vnode_put(old);
            v = fnode_get(fs->nodes, a->nodeid, &n->v);
        }
    }
    if (v != &n->v)
        vnode_put(&dir->v);
    if (v == NULL) {                    /* FUSE_NODES_MAX vnodes of this mount are held */
        node_free(n);
        forget(fs, a->nodeid, 1);
        return ERR(ENFILE);
    }
    if (v != &n->v) {                   /* known already: its count is one more */
        node_free(n);
        if (!same_type(v, a->mode)) {
            /* fnode_get counted this reply. Give it back now and
             * exclude it from the eventual eviction's FORGET. */
            (void)__atomic_fetch_add(&fuse_node_of(v)->forgotten, 1, __ATOMIC_ACQ_REL);
            forget(fs, a->nodeid, 1);
            vnode_put(v);
            return ERR(EIO);
        }
        invalidate(fuse_node_of(v), REFRESH, version, a->size, NULL, 0);
    }
    *out = v;
    return 0;
}

static uint64_t ff_lookup(struct vnode *dv, const char *name, uint64_t len, struct vnode **out)
{
    struct fuse_node *dir = fuse_node_of(dv);
    if (!S_ISDIR(dv->mode))
        return ERR(ENOTDIR);
    if (len == 1 && name[0] == '.') {
        *out = vnode_get(dv);
        return 0;
    }
    if (len == 2 && name[0] == '.' && name[1] == '.') {
        adaptive_acquire(&dir->fs->nodes->lock);
        *out = vnode_get(dir->parent != NULL ? &dir->parent->v : dv);
        adaptive_release(&dir->fs->nodes->lock);
        return 0;
    }
    if (len == 0 || len > NAME_MAX)
        return ERR(len == 0 ? ENOENT : ENAMETOOLONG);
    char arg[NAME_MAX + 1];
    memcpy(arg, name, len);
    arg[len] = 0;
    uint64_t version = __atomic_load_n(&dir->fs->changes, __ATOMIC_ACQUIRE);
    uint8_t reply[FUSE_ENTRY_OUT_SIZE];
    uint64_t rlen = 0;
    uint64_t r = call(dir->fs, FUSE_LOOKUP, dir->nodeid, arg, len + 1, reply, sizeof reply, &rlen);
    if (r != 0)
        return r;
    struct fuse_rattr a;
    if (fuse_reply_entry(reply, rlen, &a) != 0)
        return ERR(EIO);
    if (a.nodeid == 0)
        return ERR(ENOENT);
    return node_for(dir, &a, version, out);
}

/* An entry made by the daemon counts as one lookup. Unlike LOOKUP,
 * none of these operations can succeed with a negative entry. */
static uint64_t make_entry(struct vnode *dv, uint32_t op, const void *arg, uint64_t n,
                           uint32_t type, struct vnode **out)
{
    struct fuse_node *dir = fuse_node_of(dv);
    uint64_t version = __atomic_load_n(&dir->fs->changes, __ATOMIC_ACQUIRE);
    uint8_t reply[FUSE_ENTRY_OUT_SIZE];
    uint64_t rlen = 0;
    uint64_t r = call(dir->fs, op, dir->nodeid, arg, n, reply, sizeof reply, &rlen);
    if (r != 0)
        return r;
    struct fuse_rattr a = { 0 };
    if (fuse_reply_entry(reply, rlen, &a) != 0 || a.nodeid == 0 ||
        (a.mode & S_IFMT) != type) {
        /* The reader sets nodeid before checking the attributes
         * of a full entry. Neither a negative nor the root counts. */
        if (a.nodeid > FUSE_ROOT_ID)
            forget(dir->fs, a.nodeid, 1);
        return ERR(EIO);
    }
    return node_for(dir, &a, version, out);
}

/* A fixed header and the new name. The VFS has applied the
 * caller's umask already. */
static uint64_t make_name(struct vnode *dv, uint32_t op, const void *in, uint64_t size,
                          const char *name, uint64_t len, uint32_t type, struct vnode **out)
{
    char arg[sizeof(struct fuse_mknod_in) + NAME_MAX + 1];
    _Static_assert(sizeof arg <= FUSE_ARG_MAX, "a node request fits");
    if (len > NAME_MAX || size > sizeof arg - len - 1)
        return ERR(ENAMETOOLONG);
    memcpy(arg, in, size);
    memcpy(arg + size, name, len);
    arg[size + len] = 0;
    return make_entry(dv, op, arg, size + len + 1, type, out);
}

static uint64_t ff_mknod(struct vnode *dir, const char *name, uint64_t len, uint32_t mode,
                         uint32_t type, struct vnode **out)
{
    struct fuse_mknod_in in = { .mode = type | (mode & 07777) };
    return make_name(dir, FUSE_MKNOD, &in, sizeof in, name, len, type, out);
}

static uint64_t ff_mksock(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, struct vnode **out)
{
    return ff_mknod(dir, name, len, mode, S_IFSOCK, out);
}

static uint64_t ff_mkfifo(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, struct vnode **out)
{
    return ff_mknod(dir, name, len, mode, S_IFIFO, out);
}

/* open_resolve gets a vnode here. The file layer opens it separately
 * (ff_open), as on Linux after CREATE returns ENOSYS. */
static uint64_t ff_create(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, bool excl,
                          struct vnode **out)
{
    if (!excl) {
        uint64_t r = ff_lookup(dir, name, len, out);
        if (r != ERR(ENOENT))
            return r;
    }
    uint64_t r = ff_mknod(dir, name, len, mode, S_IFREG, out);
    if (!excl && r == ERR(EEXIST))
        return ff_lookup(dir, name, len, out);
    return r;
}

static uint64_t ff_mkdir(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, struct vnode **out)
{
    struct fuse_mkdir_in in = { .mode = mode & 07777 };
    return make_name(dir, FUSE_MKDIR, &in, sizeof in, name, len, S_IFDIR, out);
}

static uint64_t ff_link(struct vnode *v, struct vnode *dir, const char *name, uint64_t len)
{
    struct fuse_link_in in = { .oldnodeid = fuse_node_of(v)->nodeid };
    struct vnode *tmp;
    uint64_t r = make_name(dir, FUSE_LINK, &in, sizeof in, name, len, v->mode & S_IFMT, &tmp);
    if (r == 0)
        vnode_put(tmp);
    return r;
}

static uint64_t ff_symlink(struct vnode *dir, const char *name, uint64_t len, const char *text, uint64_t tlen,
                           struct vnode **out)
{
    char arg[NAME_MAX + 1 + PATH_MAX_KERNEL];
    if (len > NAME_MAX || tlen >= PATH_MAX_KERNEL || len + 1 + tlen + 1 > FUSE_ARG_MAX)
        return ERR(ENAMETOOLONG);
    memcpy(arg, name, len);
    arg[len] = 0;
    memcpy(arg + len + 1, text, tlen);
    arg[len + 1 + tlen] = 0;
    return make_entry(dir, FUSE_SYMLINK, arg, len + 1 + tlen + 1, S_IFLNK, out);
}

/* Only the name goes away. Open files still hold the vnode. */
static uint64_t remove_name(struct vnode *dv, uint32_t op, const char *name, uint64_t len)
{
    struct fuse_node *dir = fuse_node_of(dv);
    char arg[NAME_MAX + 1];
    if (len > NAME_MAX)
        return ERR(ENAMETOOLONG);
    memcpy(arg, name, len);
    arg[len] = 0;
    uint64_t rlen = 0;
    uint64_t r = call(dir->fs, op, dir->nodeid, arg, len + 1, NULL, 0, &rlen);
    return rlen == 0 ? r : ERR(EIO);
}

static uint64_t ff_unlink(struct vnode *dir, const char *name, uint64_t len)
{
    return remove_name(dir, FUSE_UNLINK, name, len);
}

static uint64_t ff_rmdir(struct vnode *dir, const char *name, uint64_t len)
{
    return remove_name(dir, FUSE_RMDIR, name, len);
}

/* Check the chain both before the request and at publication. A
 * racing move or a dishonest LOOKUP must never leave a reference
 * cycle for fusefs_drain. Every non-root parent is in the table. */
static bool move_parent(struct vnode *v, struct vnode *dd, bool publish)
{
    struct fuse_node *n = fuse_node_of(v), *dir = fuse_node_of(dd);
    struct fuse_nodes *t = n->fs->nodes;
    struct fuse_node *old = NULL;
    adaptive_acquire(&t->lock);
    struct fuse_node *p = dir;
    while (p != NULL && p != n)
        p = p->parent;
    if (p == NULL && publish && n->parent != dir) {
        vnode_get(dd);
        old = n->parent;
        n->parent = dir;
    }
    adaptive_release(&t->lock);
    if (old != NULL)
        vnode_put(&old->v);
    return p == NULL;
}

static uint64_t ff_rename(struct vnode *sd, const char *sn, uint64_t sl,
                          struct vnode *dd, const char *dn, uint64_t dl, uint64_t flags)
{
    struct fuse_node *dir = fuse_node_of(sd);
    struct fuse_rename_in in = { .newdir = fuse_node_of(dd)->nodeid };
    struct fuse_rename2_in in2 = { .newdir = in.newdir, .flags = (uint32_t)flags };
    uint8_t arg[sizeof in2 + 2 * (NAME_MAX + 1)];
    _Static_assert(sizeof arg <= FUSE_ARG_MAX, "both rename names fit");
    if (sl > NAME_MAX || dl > NAME_MAX)
        return ERR(ENAMETOOLONG);

    /* Pin the source through the reply, even when only a cwd holds
     * it. The daemon must still enforce NOREPLACE atomically. */
    struct vnode *src, *dst = NULL;
    uint64_t r = ff_lookup(sd, sn, sl, &src);
    if (r != 0)
        return r;
    bool isdir = S_ISDIR(src->mode);
    if (isdir && !move_parent(src, dd, false)) {
        r = ERR(EINVAL);
        goto out;
    }
    r = ff_lookup(dd, dn, dl, &dst);
    if (r != 0 && r != ERR(ENOENT))
        goto out;
    if (dst != NULL && (flags & RENAME_NOREPLACE))
        r = ERR(EEXIST);
    else if (!isdir && (sn[sl] == '/' || dn[dl] == '/'))
        r = ERR(ENOTDIR);
    else if (dst == src)
        r = 0;
    else if (dst != NULL && isdir != S_ISDIR(dst->mode))
        r = ERR(isdir ? ENOTDIR : EISDIR);
    else if (__atomic_load_n(&src->mounted, __ATOMIC_ACQUIRE) ||
             (dst != NULL && __atomic_load_n(&dst->mounted, __ATOMIC_ACQUIRE)))
        r = ERR(EBUSY);
    else {
        uint64_t len = flags ? sizeof in2 : sizeof in;
        if (flags)
            memcpy(arg, &in2, sizeof in2);
        else
            memcpy(arg, &in, sizeof in);
        memcpy(arg + len, sn, sl);
        arg[len + sl] = 0;
        memcpy(arg + len + sl + 1, dn, dl);
        arg[len + sl + 1 + dl] = 0;
        uint64_t rlen = 0;
        r = call(dir->fs, flags ? FUSE_RENAME2 : FUSE_RENAME, dir->nodeid,
                 arg, len + sl + dl + 2, NULL, 0, &rlen);
        if (flags && r == ERR(ENOSYS))
            r = ERR(EINVAL);
        if (r == 0 && isdir && sd != dd && !move_parent(src, dd, true))
            r = ERR(EIO);
    }
out:
    if (dst != NULL)
        vnode_put(dst);
    vnode_put(src);
    return r;
}

/* GETATTR and SETATTR have the same reply. Neither changes the
 * vnode: stat and SEEK_END ask again, and a link's size must stay
 * the length of the target stored at lookup. */
static uint64_t attr_request(struct fuse_node *n, uint32_t op, const void *in, uint64_t len,
                             struct fuse_rattr *a)
{
    uint8_t reply[FUSE_ATTR_OUT_SIZE];
    uint64_t rlen = 0;
    uint64_t r = call(n->fs, op, n->nodeid, in, len, reply, sizeof reply, &rlen);
    if (r != 0)
        return r;
    if (fuse_reply_attr(reply, rlen, a) != 0 || !same_type(&n->v, a->mode))
        return ERR(EIO);
    return 0;
}

static uint64_t node_getattr(struct fuse_node *n, struct fuse_rattr *a)
{
    struct { uint32_t getattr_flags, dummy; uint64_t fh; } in = { 0, 0, 0 };
    uint64_t version = __atomic_load_n(&n->fs->changes, __ATOMIC_ACQUIRE);
    uint64_t r = attr_request(n, FUSE_GETATTR, &in, sizeof in, a);
    if (!r)
        invalidate(n, REFRESH, version, a->size, NULL, 0);
    return r;
}

struct fuse_setattr_in {
    uint32_t valid, padding;
    uint64_t fh, size, lock_owner, atime, mtime, ctime;
    uint32_t atimensec, mtimensec, ctimensec, mode, unused4, uid, gid, unused5;
};
_Static_assert(sizeof(struct fuse_setattr_in) == 88, "struct fuse_setattr_in");

/* KATTR_* are the wire bits. No file handle at this interface, no
 * forwarded locks and no writeback cache (the daemon sets ctime).
 * HANDLE_KILLPRIV_V2 was not negotiated: chown must send the mode
 * with the affected bits cleared, even if neither id was given. */
#define FATTR_FH (1u << 6)

static uint64_t ff_setattr_fh(struct vnode *v, uint64_t valid, const struct kattr *attr, bool has_fh, uint64_t fh)
{
    struct fuse_node *n = fuse_node_of(v);
    struct fuse_rattr a;
    struct fuse_setattr_in in = { .valid = (uint32_t)valid & ~KATTR_KILL_SUIDGID };
    if (has_fh) {
        in.valid |= FATTR_FH;
        in.fh = fh;
    }
    if (valid & KATTR_KILL_SUIDGID) {
        uint64_t r = node_getattr(n, &a);
        if (r != 0)
            return r;
        uint32_t mode = (uint32_t)a.mode & (S_IFMT | 07777);
        uint32_t clear = 04000 | ((mode & 00010) ? 02000 : 0);
        if (mode & clear) {
            in.valid |= KATTR_MODE;
            in.mode = mode & ~clear;
        }
    }
    if (valid & KATTR_MODE)
        in.mode = (v->mode & S_IFMT) | (attr->mode & 07777);
    if (valid & KATTR_UID)
        in.uid = attr->uid;
    if (valid & KATTR_GID)
        in.gid = attr->gid;
    if (valid & KATTR_SIZE)
        in.size = attr->size;
    if (valid & KATTR_ATIME) {
        in.atime = attr->atime[0];
        in.atimensec = (uint32_t)attr->atime[1];
    }
    if (valid & KATTR_MTIME) {
        in.mtime = attr->mtime[0];
        in.mtimensec = (uint32_t)attr->mtime[1];
    }
    if (valid & (KATTR_ATIME_NOW | KATTR_MTIME_NOW)) {
        uint64_t ns = clock_ns(CLOCK_REALTIME);
        if (valid & KATTR_ATIME_NOW) {
            in.valid |= KATTR_ATIME;
            in.atime = ns / 1000000000ull;
            in.atimensec = ns % 1000000000ull;
        }
        if (valid & KATTR_MTIME_NOW) {
            in.valid |= KATTR_MTIME;
            in.mtime = ns / 1000000000ull;
            in.mtimensec = ns % 1000000000ull;
        }
    }
    bool resize = (valid & KATTR_SIZE) && v->cache;
    if (resize) {
        uint64_t err = io_begin(n);
        if (err)
            return err;
    }
    uint64_t r = attr_request(n, FUSE_SETATTR, &in, sizeof in, &a);
    if (!r && (valid & KATTR_SIZE))
        invalidate(n, RESIZE, 0, a.size, NULL, 0);
    if (resize)
        io_end(n, false);
    return r;
}

static uint64_t ff_setattr(struct vnode *v, uint64_t valid, const struct kattr *attr)
{
    return ff_setattr_fh(v, valid, attr, false, 0);
}

static uint64_t ff_open_vnode(struct vnode *v, uint64_t flags)
{
    if (flags & O_TRUNC)
        return ff_setattr(v, KATTR_SIZE, &(struct kattr){ .size = 0 });
    return 0;
}

static uint64_t ff_getattr(struct vnode *v, struct kstat *st)
{
    struct fuse_rattr a;
    uint64_t r = node_getattr(fuse_node_of(v), &a);
    if (r != 0)
        return r;
    st->ino = a.ino;
    st->nlink = a.nlink;
    st->mode = (uint32_t)(a.mode & (S_IFMT | 07777));
    st->uid = (uint32_t)a.uid;
    st->gid = (uint32_t)a.gid;
    st->rdev = a.rdev;
    st->size = a.size;
    st->blksize = a.blksize != 0 ? a.blksize : 4096;
    st->blocks = a.blocks;
    st->atime[0] = a.atime; st->atime[1] = a.atimensec;
    st->mtime[0] = a.mtime; st->mtime[1] = a.mtimensec;
    st->ctime[0] = a.ctime; st->ctime[1] = a.ctimensec;
    return 0;
}

static uint64_t ff_readlink(struct vnode *v, char *buf, uint64_t n)
{
    if (v->link == NULL)
        return ERR(EINVAL);
    uint64_t k = v->size < n ? v->size : n;
    memcpy(buf, v->link, k);
    return k;
}

/* --- Open files ------------------------------------------------------ */

/* An open file's own: the daemon's handle, the busy mark (under the
 * file's pos_lock), and a directory's reply buffer. */
#define FOPEN_DIRECT_IO 1
#define FOPEN_KEEP_CACHE 2
struct ffile {
    uint64_t open_flags;
    uint64_t fh;
    uint64_t busy;
    uint8_t *dbuf;
    bool pressure;      /* set under page_lock, read at last close */
};

static struct wchan busy_chan(struct ffile *h)
{
    return (struct wchan){ .a = (uint64_t)h, .b = 0xf5b5 };
}

/* Called with the pos_lock held: the mark taken and the lock
 * released, 0; or ERR(EINTR) for a dying thread, the lock still
 * held and the mark not taken. */
static uint64_t pos_begin(struct file *f, struct ffile *h)
{
    while (h->busy != 0) {
        adaptive_release(&f->pos_lock);
        (void)sleepq_wait(busy_chan(h), &h->busy, 1, FF_SIG_TICKS, SLEEPQ_UNINTERRUPTIBLE);
        adaptive_acquire(&f->pos_lock);
        if (h->busy != 0 && fuse_fatal())
            return ERR(EINTR);
    }
    __atomic_store_n(&h->busy, 1, __ATOMIC_RELEASE);
    adaptive_release(&f->pos_lock);
    return 0;
}

/* The lock taken again and the mark cleared: as the file layer left
 * it at the call. The caller moves the position after this. */
static void pos_end(struct file *f, struct ffile *h)
{
    adaptive_acquire(&f->pos_lock);
    __atomic_store_n(&h->busy, 0, __ATOMIC_RELEASE);
    (void)sleepq_wake(busy_chan(h), UINT64_MAX);
}

#define OPEN_FLAGS(f) ((uint32_t)((f)->flags & 0xffffffffu & ~(uint64_t)(O_CREAT | O_EXCL | O_TRUNC)))

static uint64_t ff_open(struct file *f)
{
    struct fuse_node *n = fuse_node_of(f->v);
    bool dir = S_ISDIR(f->v->mode);
    struct ffile *h = kmalloc(sizeof *h);
    if (h == NULL)
        return ERR(ENOMEM);
    memset(h, 0, sizeof *h);
    if (dir && (h->dbuf = kmalloc(FUSE_DIR_BUF)) == NULL) {
        kfree(h);
        return ERR(ENOMEM);
    }
    struct { uint32_t flags, open_flags; } in = { OPEN_FLAGS(f), 0 };
    uint8_t reply[FUSE_OPEN_OUT_SIZE];
    uint64_t rlen = 0;
    uint64_t r = call(n->fs, dir ? FUSE_OPENDIR : FUSE_OPEN, n->nodeid, &in, sizeof in, reply, sizeof reply, &rlen);
    struct fuse_ropen o;
    if (r == 0 && fuse_reply_open(reply, rlen, &o) != 0)
        r = ERR(EIO);
    if (r != 0) {
        if (h->dbuf != NULL)
            kfree(h->dbuf);
        kfree(h);
        return r;                        /* f->priv stays NULL: the put's release sends nothing */
    }
    h->fh = o.fh;
    h->open_flags = o.open_flags;
    if (!dir && !(o.open_flags & FOPEN_KEEP_CACHE))
        invalidate(n, REOPEN, 0, 0, NULL, 0);
    f->priv = h;
    return 0;
}

/* Empty replies only (cap 0). ENOSYS disables just this opcode on
 * this mount. Concurrent requests already in flight may still finish. */
static uint64_t optional_call(struct fuse_node *n, uint32_t op, uint64_t *disabled,
                              const void *in, uint64_t len)
{
    if (__atomic_load_n(disabled, __ATOMIC_RELAXED))
        return 0;
    uint64_t rlen = 0;
    uint64_t r = call(n->fs, op, n->nodeid, in, len, NULL, 0, &rlen);
    if (r != ERR(ENOSYS))
        return r;
    __atomic_store_n(disabled, 1, __ATOMIC_RELAXED);
    return 0;
}

static uint64_t sync_range(struct file *f, bool datasync, uint64_t lo, uint64_t hi)
{
    struct ffile *h = f->priv;
    struct fuse_node *n = fuse_node_of(f->v);
    struct { uint64_t fh; uint32_t fsync_flags, padding; } in = { h->fh, datasync, 0 };
    if (S_ISDIR(f->v->mode))
        return optional_call(n, FUSE_FSYNCDIR, &n->fs->no_fsyncdir, &in, sizeof in);
    uint64_t r = io_begin(n);
    if (r)
        return r;
    r = writeback(n, f, lo, hi);
    if (!r)
        r = n->error;
    n->error = 0;
    if (!r)
        r = optional_call(n, FUSE_FSYNC, &n->fs->no_fsync, &in, sizeof in);
    io_end(n, false);
    return r;
}

static uint64_t ff_fsync(struct file *f, bool datasync)
{
    return sync_range(f, datasync, 0, UINT64_MAX);
}

static uint64_t ff_sync(struct file *f, uint64_t lo, uint64_t hi)
{
    return sync_range(f, true, lo, hi);
}

/* The last reference to the open file: RELEASE, waited for unless
 * the thread is dying. A dying thread takes its request back
 * (EINTR). If no read of the descriptor had taken it, it is queued
 * again with no reply expected. If one had, the daemon has its
 * RELEASE and frees the handle at it: a second would name a handle
 * already freed. */
static void ff_close(struct file *f)
{
    struct ffile *h = f->priv;
    if (h == NULL)
        return;
    struct fuse_node *n = fuse_node_of(f->v);
    if (S_ISREG(f->v->mode)) {
        if (f->flags & FILE_WRITE)
            drain(n);
        if (h->pressure)
            invalidate(n, TRIM, 0, 0, NULL, 0);
        struct { uint64_t fh; uint32_t unused, padding; uint64_t lock_owner; } flush = { h->fh, 0, 0, 0 };
        /* Even an interrupted FLUSH must leave the handle to RELEASE. */
        (void)optional_call(n, FUSE_FLUSH, &n->fs->no_flush, &flush, sizeof flush);
    }
    struct { uint64_t fh; uint32_t flags, release_flags; uint64_t lock_owner; } in = { h->fh, OPEN_FLAGS(f), 0, 0 };
    uint32_t op = S_ISDIR(f->v->mode) ? FUSE_RELEASEDIR : FUSE_RELEASE;
    struct fuse_req q = { .opcode = op, .nodeid = n->nodeid, .arg = &in, .arglen = sizeof in };
    uint64_t r = fusefs_ready(n->fs);
    if (r == 0)
        r = fuse_request(n->fs->conn, &q);
    if (r == ERR(EINTR) && !q.taken)
        (void)fuse_request_noreply(n->fs->conn, &q);
    f->priv = NULL;
    if (h->dbuf != NULL)
        kfree(h->dbuf);
    kfree(h);
}

struct fuse_read_in {
    uint64_t fh, offset;
    uint32_t size, read_flags;
    uint64_t lock_owner;
    uint32_t flags, padding;
};
_Static_assert(sizeof(struct fuse_read_in) == 40, "struct fuse_read_in");

/* Leave another reserve for the page tables and COW faults of a
 * fork after a long read. A mapping fault can use this headroom. */
#define READ_RESERVE (2 * USER_FRAME_RESERVE)

/* Enter and return holding page_lock. The retained handle, never
 * the lock, crosses READ. A stale result (including an error) asks
 * the caller to retry against its new size and mapping snapshot. */
static uint64_t fetch_page(struct file *f, uint64_t off, struct frame **out, bool *pressure)
{
    struct fuse_node *n = fuse_node_of(f->v);
    struct page_cache *c = &n->cache;
    struct fuse_page *p = *slot(n, off);
    if (cache_action(p != NULL, 1) == 1) {
        uint64_t epoch = c->epoch;
        adaptive_release(c->lock);
        struct fuse_page *fresh = kmalloc(sizeof *fresh);
        struct frame *frame = NULL;
        uint64_t reserve = pressure ? READ_RESERVE : USER_FRAME_RESERVE;
        if (fresh && __atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) > reserve)
            frame = frame_alloc(FRAME_OWNER_FUSE);
        struct page_info info = {0};
        if (!frame && pressure)
            *pressure = true;
        uint64_t err = frame ? f->v->ops->page_read(f->v, f, off, frame, &info) : ERR(ENOMEM);
        adaptive_acquire(c->lock);
        struct fuse_page **link = slot(n, off);
        p = *link;
        if (!cache_publish(epoch, c->epoch, c->invalidating)) {
            err = ERR(EAGAIN);
            p = NULL;
        } else if (!p && !err) {
            uint64_t valid = n->v.size - off;
            if (valid > FRAME_SIZE)
                valid = FRAME_SIZE;
            if (info.valid < valid) {
                err = ERR(EIO);
            } else {
                if (valid < FRAME_SIZE)
                    memset((char *)frame_virt(frame) + valid, 0, FRAME_SIZE - valid);
                *fresh = (struct fuse_page){ .off = off, .frame = frame };
                *link = p = fresh;
                n->resident++;
                adaptive_acquire(&frame_lock);
                queue_node(n);
                adaptive_release(&frame_lock);
                fresh = NULL;
                frame = NULL;
            }
        }
        if (frame)
            frame_drop(frame);
        if (fresh)
            kfree(fresh);
        if (!p)
            return err;
    }
    frame_share(p->frame);
    *out = p->frame;
    return 0;
}

static uint64_t fetch(struct file *f, uint64_t off, struct frame **out)
{
    return fetch_page(f, off, out, NULL);
}

static uint64_t direct_read(struct file *f, void *buf, uint64_t n, uint64_t pos, uint64_t *got)
{
    struct ffile *h = f->priv;
    struct fuse_node *nd = fuse_node_of(f->v);
    struct fuse_read_in in = { .fh = h->fh, .offset = pos, .size = (uint32_t)n, .flags = OPEN_FLAGS(f) };
    uint64_t r = call(nd->fs, FUSE_READ, nd->nodeid, &in, sizeof in, buf, n, got);
    return !r && fuse_reply_read(*got, n) ? ERR(EIO) : r;
}

static uint64_t cached_read(struct file *f, void *buf, uint64_t len, uint64_t pos, uint64_t *done)
{
    struct page_cache *c = f->v->cache;
    struct ffile *h = f->priv;
    while (*done < len) {
        if (fuse_fatal())
            return *done ? 0 : ERR(EINTR);
        cache_enter(c, NULL);
        uint64_t size = f->v->size;
        if (pos >= size) {
            adaptive_release(c->lock);
            break;
        }
        uint64_t delta = pos % FRAME_SIZE, k = FRAME_SIZE - delta;
        if (k > size - pos)
            k = size - pos;
        if (k > len - *done)
            k = len - *done;
        struct frame *frame = NULL;
        uint64_t epoch = c->epoch;
        bool pressure = false;
        uint64_t r = fetch_page(f, pos - delta, &frame, &pressure);
        bool stale = epoch != c->epoch || c->invalidating;
        if (r && pressure && !stale)
            h->pressure = true;
        adaptive_release(c->lock);
        if (stale)
            continue;
        if (r && pressure) {
            /* No builder reservation. Ordinary reads (including exec)
             * hold only the busy mark, pread uses a private offset.
             * Reclaim can therefore scan this node too. */
            if (frame_reclaim(READ_RESERVE, fuse_node_of(f->v)))
                continue;
            if (fuse_fatal())
                return *done ? 0 : ERR(EINTR);
            uint64_t got = 0;
            r = direct_read(f, (char *)buf + *done, k, pos, &got);
            adaptive_acquire(c->lock);
            stale = epoch != c->epoch || c->invalidating;
            adaptive_release(c->lock);
            if (stale)
                continue;
            if (!r && got != k)
                r = ERR(EIO);
        } else if (!r) {
            memcpy((char *)buf + *done, (char *)frame_virt(frame) + delta, k);
            frame_drop(frame);
        }
        if (r)
            return *done ? 0 : r;
        *done += k;
        pos += k;
    }
    return 0;
}

static uint64_t ff_read(struct file *f, void *buf, uint64_t n)
{
    struct ffile *h = f->priv;
    struct fuse_node *nd = fuse_node_of(f->v);
    if (n > nd->fs->max_read)
        n = nd->fs->max_read;
    uint64_t *pos = file_pos_word(f);
    uint64_t r = pos == &f->pos ? pos_begin(f, h) : 0;
    if (r != 0)
        return r;
    uint64_t rlen = 0;
    if (h->open_flags & FOPEN_DIRECT_IO)
        r = direct_read(f, buf, n, *pos, &rlen);
    else
        r = cached_read(f, buf, n, *pos, &rlen);
    if (pos == &f->pos)
        pos_end(f, h);
    if (r != 0)
        return r;
    *pos += rlen;
    return rlen;
}

struct fuse_write_in {
    uint64_t fh, offset;
    uint32_t size, write_flags;
    uint64_t lock_owner;
    uint32_t flags, padding;
};
_Static_assert(sizeof(struct fuse_write_in) == FUSE_WRITE_HEADER, "struct fuse_write_in");
_Static_assert(sizeof(struct fuse_write_in) + SYS_WRITE_MAX <= FUSE_ARG_MAX, "WRITE fits");

/* rw.c stops at a short transfer. Split at the negotiated and transport
 * limits here, stopping at the first short daemon answer (including 0). */
static uint64_t write_chunk(struct file *f, const struct record_msg *m, uint64_t *offset, bool cached)
{
    struct ffile *h = f->priv;
    struct fuse_node *nd = fuse_node_of(f->v);
    uint32_t flags = OPEN_FLAGS(f);
    if (cached)
        flags &= ~O_APPEND; /* FUSE_WRITE_CACHE carries an absolute offset */
    if (flags & O_APPEND) {
        struct fuse_rattr a;
        uint64_t r = node_getattr(nd, &a);
        if (r != 0)
            return r;
        *offset = a.size;
    }
    uint64_t n = m->n;
    if (*offset >= INT64_MAX)
        return ERR(EFBIG);
    if (n > INT64_MAX - *offset)
        n = INT64_MAX - *offset;
    uint64_t limit = nd->fs->max_write;
    uint64_t done = 0, r = 0;
    while (done < n) {
        uint64_t k = n - done < limit ? n - done : limit;
        struct {
            struct fuse_write_in in;
            uint8_t bytes[SYS_WRITE_MAX];
        } arg = { .in = { .fh = h->fh, .offset = *offset + done, .size = (uint32_t)k, .write_flags = cached, .flags = flags } };
        uint8_t reply[FUSE_WRITE_OUT_SIZE];
        uint64_t written;
        struct fuse_req q = { .opcode = FUSE_WRITE, .nodeid = nd->nodeid, .arg = &arg,
                              .arglen = sizeof arg.in, .reply = reply, .cap = sizeof reply };
        if (k <= sizeof arg.bytes) {
            record_msg_copy(arg.bytes, m, done, k);
            q.arglen += k;
        } else {
            q.payload = (struct fuse_payload){ .msg = m, .off = done, .len = k };
        }
        r = fuse_request(nd->fs->conn, &q);
        if (r != 0)
            break;
        if (fuse_reply_write(reply, q.rlen, k, &written) != 0) {
            r = ERR(EIO);
            break;
        }
        if (written && !cached)
            invalidate(nd, WRITE_RANGE, *offset + done, *offset + done + written, m, *offset);
        done += written;
        if (written < k)
            break;
    }
    /* Cached retries resend the whole slot at its absolute offset. */
    if (cached && r)
        return r;
    return done != 0 ? done : r;
}

/* One pass over the slots dirty at entry. Revoking a frame forces
 * subsequent stores back through ff_expose. The frame stays resident
 * during IPC. A racing exposure survives even a successful reply. */
static uint64_t writeback(struct fuse_node *n, struct file *retry, uint64_t lo, uint64_t hi)
{
    struct page_cache *c = &n->cache;
    uint64_t error = 0;
    cache_enter(c, NULL);
    struct file *f = n->writer;
    /* A writable sync can also supply its own handle. */
    if (!f && retry && (retry->flags & FILE_WRITE))
        f = retry;
    if (!n->dirty || !f) {
        uint64_t r = n->dirty ? (n->error ? n->error : ERR(EIO)) : 0;
        adaptive_release(c->lock);
        return r;
    }
    struct fuse_page *batch = NULL;
    for (unsigned i = 0; i < 32; i++)
        for (struct fuse_page *p = n->pages[i]; p; p = p->next)
            if (p->dirty && p->off >= lo && p->off < hi) {
                p->batch = batch;
                batch = p;
            }
    while (batch) {
        struct fuse_page *p = batch;
        batch = p->batch;
        begin_change(c);
        sweep(c, p->off, false, p->frame);
        uint64_t off = p->off, len = n->v.size - off;
        if (len > FRAME_SIZE)
            len = FRAME_SIZE;
        struct record_msg msg = { .n = len, .part = { frame_virt(p->frame) } };
        n->dirty--;
        p->dirty = false;
        p->sending = true;
        finish_change(n);
        uint64_t r = fuse_fatal() ? ERR(EINTR) : write_chunk(f, &msg, &off, true);
        cache_enter(c, NULL);
        p->sending = false;
        if (r != len) {
            if (!p->dirty)
                n->dirty++;
            p->dirty = true;
            if (r == ERR(EINTR)) {
                error = r;
                break;
            }
            if (!error)
                error = IS_ERR(r) ? r : ERR(EIO);
        }
    }
    adaptive_release(c->lock);
    return error;
}

static uint64_t ff_write_msg(struct file *f, const struct record_msg *m)
{
    struct ffile *h = f->priv;
    uint64_t *pos = file_pos_word(f);
    uint64_t r = pos == &f->pos ? pos_begin(f, h) : 0;
    if (r != 0)
        return r;
    uint64_t offset = *pos;
    struct fuse_node *n = fuse_node_of(f->v);
    r = io_begin(n);
    if (!r) {
        r = write_chunk(f, m, &offset, false);
        io_end(n, false);
    }
    if (pos == &f->pos)
        pos_end(f, h);
    if (!IS_ERR(r) && r != 0)
        *pos = offset + r;
    return r;
}

static uint64_t ff_write(struct file *f, const void *buf, uint64_t n)
{
    if (n > SYS_WRITE_MAX)
        panic("ff_write: unstaged write");
    struct record_msg m = { .n = n, .part = { buf } };
    return ff_write_msg(f, &m);
}

static uint64_t read_dirents(struct file *f, void *buf, uint64_t n, struct fuse_rdir *o)
{
    struct ffile *h = f->priv;
    struct fuse_node *nd = fuse_node_of(f->v);
    struct fuse_read_in in = { .fh = h->fh, .offset = f->pos, .size = FUSE_DIR_BUF, .flags = OPEN_FLAGS(f) };
    uint64_t rlen = 0;
    uint64_t r = call(nd->fs, FUSE_READDIR, nd->nodeid, &in, sizeof in, h->dbuf, FUSE_DIR_BUF, &rlen);
    if (r == 0 && fuse_reply_dirents(h->dbuf, rlen, buf, n, f->pos, o) != 0)
        return ERR(EIO);
    return r;
}

/* vfs_path_of asks for one entry at a time, without an open
 * file. Borrow its vnode for a private handle and return only the
 * first validated record, with that record's continuation cookie. */
static uint64_t ff_vnode_readdir(struct vnode *v, uint64_t *pos, struct kdirent *out)
{
    struct file f = { .v = v, .flags = O_DIRECTORY, .pos = *pos };
    uint64_t r = ff_open(&f);
    if (r != 0)
        return r;
    uint8_t buf[sizeof(struct linux_dirent64) + NAME_MAX + 1 + 7];
    struct fuse_rdir o = { 0, *pos, 0 };
    r = read_dirents(&f, buf, sizeof buf, &o);
    ff_close(&f);
    if (o.done == 0)
        return r;
    const struct linux_dirent64 *de = (const void *)buf;
    if ((uint64_t)de->off <= *pos)
        return ERR(EIO);
    *pos = de->off;
    out->ino = de->ino;
    out->type = de->type;
    out->namelen = strlen(de->name);
    memcpy(out->name, de->name, out->namelen + 1);
    return 1;
}

static uint64_t ff_readdir(struct file *f, void *buf, uint64_t n)
{
    struct ffile *h = f->priv;
    uint64_t r = pos_begin(f, h);
    if (r != 0)
        return r;
    file_save_cookie(f); /* after waiting for any earlier position owner */
    struct fuse_rdir o = { 0, f->pos, 0 };
    r = read_dirents(f, buf, n, &o);
    pos_end(f, h);
    if (o.done != 0) {                   /* what was packed is answered, whatever came after it */
        f->pos = o.pos;
        return o.done;
    }
    if (r != 0)
        return r;
    return o.full ? ERR(EINVAL) : 0;     /* the first record must fit, as Linux's getdents64 */
}

static uint64_t ff_lseek(struct file *f, uint64_t off, uint64_t whence)
{
    struct ffile *h = f->priv;
    bool dir = S_ISDIR(f->v->mode);
    if (whence > 2 || (dir && whence == 2))
        return ERR(EINVAL);
    uint64_t r = pos_begin(f, h);
    if (r != 0)
        return r;
    uint64_t base = 0;
    if (whence == 2) {
        struct fuse_rattr a;
        r = node_getattr(fuse_node_of(f->v), &a);
        base = a.size;
    }
    pos_end(f, h);
    if (r != 0)
        return r;
    if (whence == 1)
        base = f->pos;
    uint64_t np = dir && whence == 0 ? off : seek_pos(base, off);
    if (np == UINT64_MAX)
        return ERR(EINVAL);
    f->pos = np;
    return np;
}

static uint64_t ff_read_dir(struct file *f, void *buf, uint64_t n)
{
    (void)f; (void)buf; (void)n;
    return ERR(EISDIR);
}

static uint64_t ff_truncate(struct file *f, uint64_t len)
{
    struct ffile *h = f->priv;
    struct kattr a = { .size = len };
    return ff_setattr_fh(f->v, KATTR_SIZE, &a, true, h->fh);
}

static const struct file_ops fusefs_file_ops = {
    .batch_write = true, .msg_max = FUSE_IO_MAX, .write_msg = ff_write_msg,
    .open = ff_open, .read = ff_read, .write = ff_write, .lseek = ff_lseek, .release = ff_close, .fsync = ff_fsync,
    .truncate = ff_truncate,
};
static const struct file_ops fusefs_dir_ops = {
    .open = ff_open, .read = ff_read_dir, .readdir = ff_readdir, .lseek = ff_lseek, .release = ff_close, .fsync = ff_fsync,
};

static uint64_t ff_page_read(struct vnode *v, struct file *f, uint64_t off,
                               struct frame *dst, struct page_info *info)
{
    uint8_t *buf = frame_virt(dst);
    _Static_assert(FUSE_IO_MAX >= FRAME_SIZE, "one request per page");
    struct ffile *h = f->priv;
    struct fuse_node *nd = fuse_node_of(v);
    struct fuse_read_in in = { .fh = h->fh, .offset = off, .size = FRAME_SIZE, .flags = OPEN_FLAGS(f) };
    uint64_t n = 0;
    uint64_t r = call(nd->fs, FUSE_READ, nd->nodeid, &in, sizeof in, buf, FRAME_SIZE, &n);
    if (r)
        return r;
    if (fuse_reply_read(n, FRAME_SIZE))
        return ERR(EIO);
    if (!n) {
        struct fuse_rattr attr;
        r = node_getattr(nd, &attr);
        if (r)
            return r;
        if (off < attr.size)
            return ERR(EIO);
    }
    memset(buf + n, 0, FRAME_SIZE - n);
    info->valid = n;
    return 0;
}

static uint64_t ff_map(struct file *f, bool shared, bool write)
{
    struct ffile *h = f->priv;
    (void)write;
    if (shared && (h->open_flags & FOPEN_DIRECT_IO))
        return ERR(ENODEV);
    if (h->open_flags & FOPEN_DIRECT_IO)
        invalidate(fuse_node_of(f->v), REOPEN, 0, 0, NULL, 0);
    return 0;
}

const struct vnode_ops fusefs_vops = {
    .page_expose = ff_expose, .page_unmap = ff_unmap, .page_sync = ff_sync,
    .page_fetch = fetch, .page_map = ff_map,
    .page_read = ff_page_read, .page_handle = true,
    .mksock = ff_mksock, .mkfifo = ff_mkfifo,
    .create = ff_create, .mkdir = ff_mkdir, .unlink = ff_unlink, .rmdir = ff_rmdir,
    .rename = ff_rename, .link = ff_link, .symlink = ff_symlink,
    .readdir = ff_vnode_readdir, .lookup = ff_lookup, .getattr = ff_getattr, .readlink = ff_readlink, .release = ff_release,
    .open = ff_open_vnode, .setattr = ff_setattr,
    .reg_fops = &fusefs_file_ops, .dir_fops = &fusefs_dir_ops, .nodev = true,
};

/* --- The filesystem's own requests (u1e2) ---------------------------- */

uint64_t fusefs_statfs(struct vnode *v, struct kstatfs *st)
{
    struct fuse_node *n = fuse_node_of(v);
    struct fusefs *fs = n->fs;
    uint8_t reply[FUSE_STATFS_OUT_SIZE];
    uint64_t rlen = 0;
    uint64_t r = call(fs, FUSE_STATFS, n->nodeid, NULL, 0, reply, sizeof reply, &rlen);
    if (r != 0)
        return r;
    struct fuse_rstatfs o;
    if (fuse_reply_statfs(reply, rlen, &o) != 0)
        return ERR(EIO);
    st->type = FUSE_SUPER_MAGIC;
    st->bsize = o.bsize;
    st->blocks = o.blocks;
    st->bfree = o.bfree;
    st->bavail = o.bavail;
    st->files = o.files;
    st->ffree = o.ffree;
    st->namelen = o.namelen;
    st->frsize = o.frsize;
    st->flags = fs->stflags;            /* fsid 0, as the reference kernel leaves it */
    return 0;
}

void fusefs_destroy(struct fusefs *fs)
{
    if (__atomic_load_n(&fs->init, __ATOMIC_ACQUIRE) != FF_INIT_OK)
        return;                         /* no INIT taken: nothing to destroy (the reference kernel's
                                           rule, fc->conn_init) */
    uint8_t none[1];
    uint64_t rlen = 0;
    (void)call(fs, FUSE_DESTROY, 0, NULL, 0, none, 0, &rlen);
}
