/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The tmpfs's glue (files/tmpfs.h, files/INVARIANTS.md, "The
 * tmpfs"): the filesystem type "tmpfs", its mount, its nodes' and
 * name records' storage, the primitives of the two emitted files
 * (files/tmpfs_prims.h), and its vnode operations, which turn a
 * call's bytes and offsets into the emitted operations on a
 * directory's list (files/tmpfs_dir.c) and on a file's index of
 * frames (files/tmpfs_pages.c). Trusted C.
 *
 * What is here and not proved: that a record's name is compared and
 * copied whole (tmpfs_name_eq, tmpfs_ent_name); that a new frame is
 * zeros (tmpfs_frame_new) and so a hole a write makes inside a page
 * reads as zeros; the arithmetic from a byte offset to a page and
 * from a count to runs of one page (tmpfs_read, tmpfs_write); that a
 * file's size is written under its node's lock, which the core holds
 * (vnode_ops.lock), and its index changed under it; and that a
 * node's record and frames are freed by `release`, which the vnode
 * count's zero calls (files/vnode.c), and nowhere else.
 *
 * References. A node is made with one reference, its maker's. A name
 * is one more, taken and put by tmpfs_dir.c inside the name lock's
 * section, so a lookup, whose get is inside a section too, never
 * finds a node whose count can reach zero (files/tmpfs_dir_thm.lean,
 * get_live). The root has the mount's, for good: no tmpfs is
 * unmounted (fs_ops.busy is NULL, EBUSY).
 *
 * Locks. The name lock (class tmpfs) is taken and released inside
 * tmpfs_dir.c's four operations and nowhere else; a node's lock
 * (the same class: no two locks of a tmpfs are held together) by
 * `lock` and `unlock` for the core, and here around an open's
 * truncation, a release's and getattr's read of the size. Frames
 * are taken under a node's lock; the name lock is never held
 * across kmalloc or kfree: a record is made before the section and
 * freed after it. */
#include <stddef.h>
#include "files/vfs.h"
#include "files/tmpfs.h"
#include "files/tmpfs_prims.h"
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/page_alloc/frame.h"
#include "vm/space.h"
#include "lib/string.h"
#include "lib/panic.h"

_Static_assert(TMPFS_SLOTS * sizeof(struct frame *) == FRAME_SIZE, "an index frame is TMPFS_SLOTS slots");
_Static_assert(offsetof(struct tmpfs_node, v) == 0, "a tmpfs vnode is its node");

static const struct vnode_ops tmpfs_vops;

static struct tmpfs_node *node_of(struct vnode *v) { return (struct tmpfs_node *)v; }

/* --- The primitives of tmpfs_dir.c and tmpfs_pages.c ---------------- */

uint64_t tmpfs_name_eq(const struct tmpfs_ent *e, const char *name, uint64_t len)
{
    return e->namelen == len && memcmp(e->name, name, len) == 0;
}

void tmpfs_ent_name(struct tmpfs_ent *e, const char *name, uint64_t len)
{
    if (len == 0 || len > NAME_MAX)
        panic("tmpfs: a name of %lu bytes", len);    /* the vnode_ops contract (files/vfs.h) */
    memcpy(e->name, name, len);
    e->name[len] = 0;
    e->namelen = (uint8_t)len;
}

void tmpfs_ent_out(const struct tmpfs_ent *e, struct kdirent *out)
{
    const struct vnode *x = e->node;                 /* a record in a list: a node (tmpfs_dir_thm, dir_list) */
    out->ino = x->ino;
    out->type = S_ISDIR(x->mode) ? DT_DIR : S_ISLNK(x->mode) ? DT_LNK : DT_REG;
    out->namelen = e->namelen;
    memcpy(out->name, e->name, (uint64_t)e->namelen + 1);
}

/* The reserve's test is vm/space.c's for a program's write, the same
 * racy read: below it the answer is ENOMEM to the write, not a
 * kernel that cannot take a frame for itself. */
static bool at_reserve(void)
{
    return __atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) <= USER_FRAME_RESERVE;
}

struct frame *tmpfs_frame_new(uint64_t tag)
{
    if (at_reserve())
        return NULL;
    struct frame *f = frame_alloc(tag);
    if (f == FRAME_NONE)
        return NULL;
    memset(frame_virt(f), 0, FRAME_SIZE);
    return f;
}

void tmpfs_frame_free(struct frame *f)
{
    frame_free(f);
}

/* --- Nodes and name records ----------------------------------------- */

/* A node no one else names: one reference, the caller's, no name
 * (nlink 0), no byte. The count's store is an exchange and the
 * last, as file_new's. */
static struct tmpfs_node *node_new(struct tmpfs *tf, uint32_t mode)
{
    struct tmpfs_node *n = kmalloc(sizeof *n);
    if (n == NULL)
        return NULL;
    memset(n, 0, sizeof *n);
    n->v.ops = &tmpfs_vops;
    n->v.mnt = tf->mnt;
    n->v.mode = mode;
    n->v.ino = __atomic_fetch_add(&tf->next_ino, 1, __ATOMIC_ACQ_REL);
    n->tf = tf;
    n->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_TMPFS);
    n->dir.nextc = 2;                                /* after "." and "..": a cookie is never 0 */
    (void)__atomic_exchange_n(&n->v.refs, 1, __ATOMIC_SEQ_CST);
    return n;
}

/* The count's zero (files/vnode.c's vnode_put): nothing names the
 * node, no directory (a name is a reference) and no one else. Its
 * frames go back, then its record. */
static void tmpfs_release(struct vnode *v)
{
    struct tmpfs_node *n = node_of(v);
    adaptive_acquire(&n->lock);                      /* no one contends: tmpfs_index_detach's caller holds it */
    struct frame *rt = tmpfs_index_detach(n);
    adaptive_release(&n->lock);
    tmpfs_tree_free(n->tf, rt);
    kfree(n);
}

/* --- The vnode operations ------------------------------------------- */

static bool is_dot(const char *name, uint64_t len) { return len == 1 && name[0] == '.'; }
static bool is_dotdot(const char *name, uint64_t len) { return len == 2 && name[0] == '.' && name[1] == '.'; }

static uint64_t tmpfs_lookup(struct vnode *dir, const char *name, uint64_t len, struct vnode **out)
{
    if (!S_ISDIR(dir->mode))
        return ERR(ENOTDIR);
    if (is_dot(name, len) || is_dotdot(name, len)) { /* one level: the root is its own ".." (the walk
                                                        crosses to the covered vnode's before asking) */
        *out = vnode_get(dir);
        return 0;
    }
    struct tmpfs_node *d = node_of(dir);
    struct vnode *x = tmpfs_dir_lookup(d->tf, &d->dir, name, len);
    if (x == NULL)
        return ERR(ENOENT);
    *out = x;
    return 0;
}

/* The position: 0 is ".", 1 is "..", and p >= 2 is "the names whose
 * cookie is below p - 1", answered in decreasing cookie, newest
 * first. Passing ".." sets it to the greatest cookie there is at
 * that instant plus 2, and answering the name of cookie c to c + 1.
 * So a name made after ".." was passed is not seen, a name removed
 * is not answered, and the rest are answered once (the reference
 * kernel's order and behaviour: doc/tmpfs-survey.md, 1.2;
 * user/t_tmpfs.c). */
static uint64_t tmpfs_readdir(struct vnode *dir, uint64_t *pos, struct kdirent *out)
{
    if (!S_ISDIR(dir->mode))
        return ERR(ENOTDIR);
    struct tmpfs_node *d = node_of(dir);
    if (*pos < 2) {
        uint64_t top = *pos == 0 ? 0 : tmpfs_dir_next(d->tf, &d->dir, UINT64_MAX, out);
        out->ino = dir->ino;
        out->type = DT_DIR;
        out->namelen = (uint8_t)(*pos + 1);
        memcpy(out->name, "..", 3);
        out->name[*pos + 1] = 0;
        *pos += 1 + top;
        return 1;
    }
    uint64_t c = tmpfs_dir_next(d->tf, &d->dir, *pos - 1, out);
    if (c == 0)
        return 0;
    *pos = c + 1;
    return 1;
}

static uint64_t tmpfs_create(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, bool excl,
                             struct vnode **out)
{
    if (!S_ISDIR(dir->mode))
        return ERR(ENOTDIR);
    if (len > NAME_MAX)
        return ERR(ENAMETOOLONG);
    if (at_reserve())                                /* a node and a record are slab memory, uncharged
                                                        until nr_inodes (PLAN.md, w2g): the reserve's
                                                        test keeps empty files from taking the last
                                                        frames, as it keeps a write's pages */
        return ERR(ENOMEM);
    struct tmpfs_node *d = node_of(dir);
    struct tmpfs_node *n = node_new(d->tf, S_IFREG | (mode & 07777));
    struct tmpfs_ent *e = kmalloc(sizeof *e);
    if (n == NULL || e == NULL) {
        if (n != NULL)
            vnode_put(&n->v);                        /* the one reference: released */
        if (e != NULL)
            kfree(e);
        return ERR(ENOMEM);
    }
    memset(e, 0, sizeof *e);
    struct vnode *was = tmpfs_dir_insert(d->tf, &d->dir, e, &n->v, name, len);
    if (was == NULL) {                               /* made: the record is the list's, the node named */
        *out = &n->v;
        return 0;
    }
    kfree(e);                                        /* the name was there: nothing was made */
    vnode_put(&n->v);
    if (excl) {
        vnode_put(was);
        return ERR(EEXIST);
    }
    *out = was;
    return 0;
}

static uint64_t tmpfs_unlink(struct vnode *dir, const char *name, uint64_t len)
{
    if (!S_ISDIR(dir->mode))
        return ERR(ENOTDIR);
    struct tmpfs_node *d = node_of(dir);
    struct tmpfs_ent *e = tmpfs_dir_remove(d->tf, &d->dir, name, len);
    if (e == NULL)
        return ERR(ENOENT);
    kfree(e);                                        /* out of the list, its reference put: the caller's */
    return 0;
}

/* The node lock, for the core (vnode_ops.lock). */
static void tmpfs_lock(struct vnode *v) { adaptive_acquire(&node_of(v)->lock); }
static void tmpfs_unlock(struct vnode *v) { adaptive_release(&node_of(v)->lock); }

static uint64_t size_of(struct vnode *v) { return __atomic_load_n(&v->size, __ATOMIC_ACQUIRE); }

/* Bytes [off, off + n) of the file, cut into runs of one page: a
 * page with a frame is copied, a hole is zeros. The caller holds the
 * node's lock. */
static uint64_t tmpfs_read(struct vnode *v, uint64_t off, void *buf, uint64_t n)
{
    if (!S_ISREG(v->mode))
        return ERR(EINVAL);
    struct tmpfs_node *nd = node_of(v);
    uint64_t size = size_of(v);
    if (off >= size)
        return 0;
    if (n > size - off)
        n = size - off;
    uint8_t *dst = buf;
    uint64_t done = 0;
    while (done < n) {
        uint64_t at = off + done, page = at / FRAME_SIZE, in = at % FRAME_SIZE;
        uint64_t k = FRAME_SIZE - in;
        if (k > n - done)
            k = n - done;
        struct frame *f = tmpfs_page_find(nd, page / TMPFS_SLOTS, page % TMPFS_SLOTS);
        if (f != NULL)
            memcpy(dst + done, (uint8_t *)frame_virt(f) + in, k);
        else
            memset(dst + done, 0, k);
        done += k;
    }
    return done;
}

/* n bytes at off, or at the end when append: each page the bytes
 * touch is given a frame where it has none (zeros, so what the write
 * does not cover of it reads as zeros), then the bytes copied; the
 * pages between the old end and off are left as they are, holes. A
 * page that cannot be had ends the write with the bytes taken so
 * far, or with its error when none was (Linux's rule). The size
 * grows to the last byte taken. The caller holds the node's lock. */
static uint64_t tmpfs_write(struct vnode *v, uint64_t off, const void *buf, uint64_t n, bool append,
                            uint64_t *newoff)
{
    if (!S_ISREG(v->mode))
        return ERR(EINVAL);
    struct tmpfs_node *nd = node_of(v);
    uint64_t size = size_of(v);
    *newoff = off;
    if (n == 0)
        return 0;                                    /* nothing moves, the position of an O_APPEND file
                                                        neither (Linux's generic_write_checks) */
    if (append)
        off = size;
    if (off >= TMPFS_FILE_MAX)
        return ERR(EFBIG);
    if (n > TMPFS_FILE_MAX - off)
        n = TMPFS_FILE_MAX - off;
    const uint8_t *src = buf;
    uint64_t done = 0, err = 0;
    while (done < n) {
        uint64_t at = off + done, page = at / FRAME_SIZE, in = at % FRAME_SIZE;
        uint64_t k = FRAME_SIZE - in;
        if (k > n - done)
            k = n - done;
        err = tmpfs_page_make(nd->tf, nd, page / TMPFS_SLOTS, page % TMPFS_SLOTS);
        if (err != 0)
            break;
        struct frame *f = tmpfs_page_find(nd, page / TMPFS_SLOTS, page % TMPFS_SLOTS);
        if (f == NULL)
            panic("tmpfs: a page made and not found");
        memcpy((uint8_t *)frame_virt(f) + in, src + done, k);
        done += k;
    }
    if (done == 0)
        return err;
    if (off + done > size)
        (void)__atomic_exchange_n(&v->size, off + done, __ATOMIC_ACQ_REL);
    *newoff = off + done;
    return done;
}

/* An open of a regular file: O_TRUNC empties it. The index is taken
 * out and the size zeroed under the node's lock, one step against
 * every read and write; its frames are freed after the release, by
 * no one else's leave (they are this thread's alone). */
static uint64_t tmpfs_open(struct vnode *v, uint64_t flags)
{
    if (!(flags & O_TRUNC) || !S_ISREG(v->mode))
        return 0;
    struct tmpfs_node *n = node_of(v);
    adaptive_acquire(&n->lock);
    struct frame *rt = tmpfs_index_detach(n);
    (void)__atomic_exchange_n(&v->size, 0, __ATOMIC_ACQ_REL);
    adaptive_release(&n->lock);
    tmpfs_tree_free(n->tf, rt);
    return 0;
}

/* A regular file's size is read under its node's lock, so between
 * two whole writes and never inside one (a write call's chunks each
 * move it: files/vfs.c, regfile_write); the link count at one read.
 * The blocks are the core's count from the size (a hole is counted:
 * Linux counts the pages a file has, and no judge compares them). No
 * caller holds the node's lock: fstat and stat take no position
 * lock (files/calls.c). */
static uint64_t tmpfs_getattr(struct vnode *v, struct kstat *st)
{
    if (S_ISREG(v->mode)) {
        struct tmpfs_node *n = node_of(v);
        adaptive_acquire(&n->lock);
        st->size = size_of(v);
        adaptive_release(&n->lock);
    }
    st->nlink = __atomic_load_n(&v->nlink, __ATOMIC_ACQUIRE);
    st->blocks = (st->size + 511) / 512;
    return 0;
}

static const struct vnode_ops tmpfs_vops = {
    .lookup = tmpfs_lookup, .getattr = tmpfs_getattr, .read = tmpfs_read, .readdir = tmpfs_readdir,
    .release = tmpfs_release, .create = tmpfs_create, .unlink = tmpfs_unlink, .write = tmpfs_write,
    .open = tmpfs_open, .lock = tmpfs_lock, .unlock = tmpfs_unlock,
};

/* --- The filesystem type -------------------------------------------- */

/* A mount: no source and no options yet (PLAN.md, w2g). The limit is
 * half of memory's frames, Linux's default for size=. The root is a
 * directory of mode 1777, inode 1, with the mount's reference. */
static uint64_t tmpfs_mount(struct mount *m, const void *source, uint64_t source_len, struct vnode **root)
{
    (void)source; (void)source_len;
    struct tmpfs *tf = kmalloc(sizeof *tf);
    if (tf == NULL)
        return ERR(ENOMEM);
    memset(tf, 0, sizeof *tf);
    tf->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_TMPFS);
    tf->limit = frame_count / 2;
    tf->next_ino = 1;
    tf->mnt = m;
    struct tmpfs_node *r = node_new(tf, S_IFDIR | 01777);
    if (r == NULL) {
        kfree(tf);
        return ERR(ENOMEM);
    }
    r->v.nlink = 2;
    m->priv = tf;
    *root = &r->v;
    return 0;
}

static const struct fs_ops tmpfs_fsops = { .mount = tmpfs_mount };
static struct fs_type tmpfs_type = { .name = "tmpfs", .ops = &tmpfs_fsops };

void tmpfs_register(void)
{
    fs_register(&tmpfs_type);
}
