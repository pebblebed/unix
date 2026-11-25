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
 * count's zero calls (files/vnode.c), and nowhere else; the
 * attributes (times, owner, group, permission bits, st_blocks) and
 * the rules by which each call sets the times (doc/tmpfs-survey.md,
 * section 3, and the reference kernel's tmpfs as user/t_tmpfs.c
 * measures it); that a truncation to a size that is not 0 asks the
 * emitted cut for the right pages (the arithmetic from the size to
 * (hi, lo) and z, tmpfs_truncate).
 *
 * References. A node is made with one reference, its maker's. A name
 * is one more, taken and put by tmpfs_dir.c inside the name lock's
 * section, so a lookup, whose get is inside a section too, never
 * finds a node whose count can reach zero (files/tmpfs_dir_thm.lean,
 * get_live). The root has the mount's and its parent word's, its
 * own. An unmount asks busy, which counts every reference against
 * these (held_beyond), and frees the tree (tmpfs_unmount).
 *
 * Counts. `used` is the pages charged, moved by the emitted
 * tmpfs_page_make and tmpfs_tree_free under `limit`; `nodes` the
 * nodes made and not released, moved here (node_charge at a node's
 * making; node_uncharge in its release, before the parent's put),
 * the root among them; `charged` nr_inodes' count, under `nlimit`
 * when it is not 0 (ENOSPC): the nodes, and one more for each name
 * of a node past its first (a hard link: charged by tmpfs_link before
 * the name is published, counted in the node's xnames, and given
 * back by an unlink of a name or at the release; PLAN.md, w2f).
 *
 * Links (w2f). A symbolic link is a node whose text is copied into
 * kernel memory and set, with its size, before the insert publishes
 * its name, and freed at its release (files/vfs.h's rule for
 * vnode.link: the walk reads it with no lock). A hard link is one more
 * record naming a node, by the insert that names a new file.
 *
 * Locks. The name lock (class tmpfs) is taken and released inside
 * tmpfs_dir.c's seven operations and here by held_beyond (an
 * unmount's busy, under the mount lock, and MNT_EXPIRE's test); a
 * node's lock (the same class: no two locks of a tmpfs are held
 * together) by `lock` and `unlock` for the core, and here around an
 * open's truncation, a release's, getattr's read of the size and the
 * attributes, setattr, the times a create or an unlink sets on its
 * directory and its node, and an unmount's detach of each index.
 * Frames are taken under a node's lock; the name lock is never held
 * across kmalloc or kfree: a record is made before the section and
 * freed after it. */
#include <stddef.h>
#include "files/vfs.h"
#include "files/tmpfs.h"
#include "files/tmpfs_prims.h"
#include "files/tmpfs_opts.h"
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/page_alloc/frame.h"
#include "vm/space.h"
#include "proc/proc.h"
#include "lib/string.h"
#include "lib/panic.h"

_Static_assert(TMPFS_SLOTS * sizeof(struct frame *) == FRAME_SIZE, "an index frame is TMPFS_SLOTS slots");
_Static_assert(offsetof(struct tmpfs_node, v) == 0, "a tmpfs vnode is its node");

static const struct vnode_ops tmpfs_vops;

static struct tmpfs_node *node_of(struct vnode *v) { return tmpfs_nd(v); }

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

void tmpfs_frame_zero(struct frame *f, uint64_t z)
{
    if (z > FRAME_SIZE)
        panic("tmpfs: a page zeroed from %lu", z);    /* tmpfs_truncate's arithmetic */
    memset((uint8_t *)frame_virt(f) + z, 0, FRAME_SIZE - z);
}

/* --- Times ---------------------------------------------------------- */

/* The clock's now, CLOCK_REALTIME at tick resolution (proc/proc.h):
 * every time a tmpfs node holds is one of these or one utimensat
 * gave. A time is (seconds, nanoseconds), the two words of a
 * timespec. */
static void now(uint64_t t[2])
{
    uint64_t ns = clock_ns(CLOCK_REALTIME);
    t[0] = ns / 1000000000ull;
    t[1] = ns % 1000000000ull;
}

static void tset(uint64_t dst[2], const uint64_t src[2])
{
    dst[0] = src[0];
    dst[1] = src[1];
}

/* a <= b, the seconds compared as Linux's time64_t, signed. */
static bool tle(const uint64_t a[2], const uint64_t b[2])
{
    return (int64_t)a[0] < (int64_t)b[0] || (a[0] == b[0] && a[1] <= b[1]);
}

/* mtime and ctime to now: a change of the node's bytes or of a
 * directory's names. The caller holds the node's lock. */
static void touch_mc(struct tmpfs_node *n)
{
    uint64_t t[2];
    now(t);
    tset(n->mtime, t);
    tset(n->ctime, t);
}

/* A directory's names changed (a create, an unlink): its mtime and
 * ctime, under its node's lock, after the name lock's section. */
static void dir_changed(struct tmpfs_node *d)
{
    adaptive_acquire(&d->lock);
    touch_mc(d);
    adaptive_release(&d->lock);
}

/* A read's atime, by relatime's rule (Linux's default for a mount,
 * and the reference kernel's for a tmpfs mounted on /tmp): updated
 * when it is not after the mtime or the ctime, or is a day old; never
 * on a read-only mount (Linux's atime_needs_update). The caller holds
 * the node's lock. */
static void accessed(struct tmpfs_node *n)
{
    if (vnode_rdonly(&n->v))
        return;
    uint64_t t[2];
    now(t);
    uint64_t day[2] = { n->atime[0] + 24 * 3600, n->atime[1] };
    if (tle(n->atime, n->mtime) || tle(n->atime, n->ctime) || tle(day, t))
        tset(n->atime, t);
}

/* --- Nodes and name records ----------------------------------------- */

/* nr_inodes' count (`charged`), one more below its limit (none with
 * nlimit 0): false at the limit (ENOSPC). A node is charged one, and
 * each name of a node past its first one more, as the reference
 * kernel's shmem_link reserves an inode for each hard link and its
 * unlink of a name that is not the last gives one back (measured:
 * user/t_tmplink.c, a link at the limit ENOSPC). */
static bool name_charge(struct tmpfs *tf)
{
    uint64_t c = __atomic_load_n(&tf->charged, __ATOMIC_ACQUIRE);
    for (;;) {
        if (tf->nlimit != 0 && c >= tf->nlimit)
            return false;
        if (__atomic_compare_exchange_n(&tf->charged, &c, c + 1, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
            return true;
    }
}

static void names_uncharge(struct tmpfs *tf, uint64_t k)
{
    if (k != 0)
        (void)__atomic_fetch_sub(&tf->charged, k, __ATOMIC_ACQ_REL);
}

/* A node's charge, and one more node made: the count of nodes is
 * busy's (held_beyond, which counts the nodes it reaches against
 * it). Given back by node_uncharge at a node's release after its last
 * use of the mount but the parent's put, so an unmount's busy sees a
 * release in flight as a node held (the parent then still has the
 * orphan's reference, or is counted). */
static bool node_charge(struct tmpfs *tf)
{
    if (!name_charge(tf))
        return false;
    (void)__atomic_fetch_add(&tf->nodes, 1, __ATOMIC_ACQ_REL);
    return true;
}

static void node_uncharge(struct tmpfs *tf)
{
    (void)__atomic_fetch_sub(&tf->nodes, 1, __ATOMIC_ACQ_REL);
    names_uncharge(tf, 1);
}

/* One of the names a link charged (xnames) given back, where one is
 * left: an unlink of a name, a link that made none. Each link's
 * charge is counted in xnames before its name is published and taken
 * out once, here or at the release, so the count is the charges
 * whatever the order of a link and an unlink of one node. */
static void xname_giveback(struct tmpfs_node *n)
{
    uint64_t c = __atomic_load_n(&n->xnames, __ATOMIC_ACQUIRE);
    while (c != 0) {
        if (__atomic_compare_exchange_n(&n->xnames, &c, c - 1, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            names_uncharge(n->tf, 1);
            return;
        }
    }
}

/* A node no one else names: one reference, the caller's, no name
 * (nlink 0), no byte, charged to the mount's count of nodes. NULL
 * with *err ENOSPC at the node limit or ENOMEM. The count's store is
 * an exchange and the last, as file_new's. */
static struct tmpfs_node *node_new(struct tmpfs *tf, uint32_t mode, uint64_t *err)
{
    if (!node_charge(tf)) {
        *err = ERR(ENOSPC);
        return NULL;
    }
    struct tmpfs_node *n = kmalloc(sizeof *n);
    if (n == NULL) {
        node_uncharge(tf);
        *err = ERR(ENOMEM);
        return NULL;
    }
    memset(n, 0, sizeof *n);
    n->v.ops = &tmpfs_vops;
    n->v.mnt = tf->mnt;
    n->v.mode = mode;
    n->v.ino = __atomic_fetch_add(&tf->next_ino, 1, __ATOMIC_ACQ_REL);
    n->tf = tf;
    n->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_TMPFS);
    n->dir.nextc = 2;                                /* after "." and "..": a cookie is never 0 */
    now(n->atime);                                   /* made: the three times now, owner and group
                                                        root's (every caller is uid 0) */
    tset(n->mtime, n->atime);
    tset(n->ctime, n->atime);
    (void)__atomic_exchange_n(&n->v.refs, 1, __ATOMIC_SEQ_CST);
    return n;
}

/* The count's zero (files/vnode.c's vnode_put): nothing names the
 * node, no directory (a name is a reference) and no one else. Its
 * frames go back, a link's text, the names a link charged that no
 * unlink gave back, then its record. */
static void tmpfs_release(struct vnode *v)
{
    struct tmpfs_node *n = node_of(v);
    struct tmpfs *tf = n->tf;
    struct vnode *parent = tmpfs_dir_orphan(tf, v);
    adaptive_acquire(&n->lock);                      /* no one contends: tmpfs_index_detach's caller holds it */
    struct frame *rt = tmpfs_index_detach(n);
    adaptive_release(&n->lock);
    tmpfs_tree_free(tf, rt);
    if (v->link != NULL)
        kfree((void *)v->link);                      /* a link's text, the node's own */
    names_uncharge(tf, __atomic_exchange_n(&n->xnames, 0, __ATOMIC_ACQ_REL));
    kfree(n);
    node_uncharge(tf);                               /* the last of this node's touches of the mount; the
                                                        parent's put after it touches only a node still
                                                        held or counted, so busy sees it held */
    if (parent != NULL)
        vnode_put(parent);                          /* the orphan's reference, with neither lock held: last,
                                                        a tail call, so a chain of orphans released one by
                                                        one (256 deep in t_tmpfs) uses no stack */
}

/* The name's reference still holds the exact node removed, including
 * when another CPU replaced the name after a caller's earlier lookup.
 * The directory program calls this only after releasing the name lock.
 * A name a link charged is given back while the name's reference still
 * holds the node (a directory has none: a link of one is EPERM). */
void tmpfs_unlinked(struct vnode *v)
{
    struct tmpfs_node *n = node_of(v);
    adaptive_acquire(&n->lock);
    uint64_t t[2];
    now(t);
    tset(n->ctime, t);
    adaptive_release(&n->lock);
    xname_giveback(n);
    vnode_put(v);
}

/* --- The vnode operations ------------------------------------------- */

static bool is_dot(const char *name, uint64_t len) { return len == 1 && name[0] == '.'; }
static bool is_dotdot(const char *name, uint64_t len) { return len == 2 && name[0] == '.' && name[1] == '.'; }

static uint64_t tmpfs_lookup(struct vnode *dir, const char *name, uint64_t len, struct vnode **out)
{
    if (!S_ISDIR(dir->mode))
        return ERR(ENOTDIR);
    struct tmpfs_node *d = node_of(dir);
    struct vnode *x;
    if (is_dot(name, len))
        x = vnode_get(dir);
    else if (is_dotdot(name, len))                   /* the parent word's node, a root's itself (the walk
                                                        crosses to the covered vnode's before asking) */
        x = tmpfs_dir_parent(d->tf, dir);
    else
        x = tmpfs_dir_lookup(d->tf, dir, name, len);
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
    if (__atomic_load_n(&d->state, __ATOMIC_ACQUIRE) != TMPFS_LIVE)
        return 0;                                   /* an open removed directory lists no dots either */
    if (*pos < 2) {
        uint64_t top = *pos == 0 ? 0 : tmpfs_dir_next(d->tf, dir, UINT64_MAX, out);
        struct vnode *p = *pos == 0 ? vnode_get(dir) : tmpfs_dir_parent(d->tf, dir);
        out->ino = p != NULL ? p->ino : dir->ino;
        if (p != NULL)
            vnode_put(p);
        out->type = DT_DIR;
        out->namelen = (uint8_t)(*pos + 1);
        memcpy(out->name, "..", 3);
        out->name[*pos + 1] = 0;
        *pos += 1 + top;
        return 1;
    }
    uint64_t c = tmpfs_dir_next(d->tf, dir, *pos - 1, out);
    if (c == 0)
        return 0;
    *pos = c + 1;
    return 1;
}

/* A new node of type `kind` (S_IFREG, S_IFDIR, or S_IFLNK with its
 * text, tlen bytes at text) under the name, or the node the name
 * names where it is there and excl is false. A link's text is copied
 * into the node and its size set before the insert publishes the name
 * (files/vfs.h: written before the vnode is reachable, never after);
 * its mode is 0777 whatever is asked (Linux's, measured: a link's
 * permission bits are not the umask's). */
static uint64_t tmpfs_make(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, bool excl,
                             uint32_t kind, const char *text, uint64_t tlen,
                             struct vnode **out)
{
    bool directory = kind == S_IFDIR;
    if (!S_ISDIR(dir->mode))
        return ERR(ENOTDIR);
    if (len > NAME_MAX)
        return ERR(ENAMETOOLONG);
    if (kind == S_IFLNK && (tlen == 0 || tlen > PATH_MAX_KERNEL - 1))
        return ERR(ENAMETOOLONG);                    /* the core copies at most PATH_MAX_KERNEL - 1 */
    if (at_reserve())                                /* a node and a record are slab memory, charged
                                                        to nr_inodes as a count, not as frames: the
                                                        reserve's test keeps empty files from taking
                                                        the last frames, as it keeps a write's pages */
        return ERR(ENOMEM);
    struct tmpfs_node *d = node_of(dir);
    uint32_t bits = kind == S_IFLNK ? 0777 : mode & (directory ? 01777 : 07777), gid = 0;
    uint64_t err = 0;
    adaptive_acquire(&d->lock);
    if (dir->mode & 02000) {                         /* a setgid parent supplies the group; a subdirectory
                                                        inherits its setgid bit, never the caller's */
        gid = d->gid;
        if (directory)
            bits |= 02000;
    }
    adaptive_release(&d->lock);
    struct tmpfs_node *n = node_new(d->tf, kind | bits, &err);
    if (n == NULL && err == ERR(ENOSPC)) {           /* at the node limit: a name that is there is still
                                                        answered, as the reference kernel's lookup comes
                                                        before its charge (EEXIST, or the node) */
        struct vnode *x = tmpfs_dir_lookup(d->tf, dir, name, len);
        if (x == NULL)
            return err;
        if (excl) {
            vnode_put(x);
            return ERR(EEXIST);
        }
        *out = x;
        return 0;
    }
    struct tmpfs_ent *e = kmalloc(sizeof *e);
    char *t = kind == S_IFLNK && n != NULL ? kmalloc(tlen + 1) : NULL;
    if (n == NULL || e == NULL || (kind == S_IFLNK && t == NULL)) {
        if (n != NULL)
            vnode_put(&n->v);                        /* the one reference: released */
        if (e != NULL)
            kfree(e);
        if (t != NULL)
            kfree(t);
        return ERR(ENOMEM);
    }
    memset(e, 0, sizeof *e);
    n->gid = gid;                                   /* private until the insert publishes the name */
    if (t != NULL) {
        memcpy(t, text, tlen);
        t[tlen] = 0;
        n->v.link = t;                               /* the release frees it */
        n->v.size = tlen;
    }
    struct vnode *was = tmpfs_dir_insert(d->tf, dir, e, &n->v, directory, name, len, &err);
    if (was == NULL && err == 0) {                   /* made: the record is the list's, the node named */
        dir_changed(d);
        *out = &n->v;
        return 0;
    }
    kfree(e);                                        /* the name was there, or the directory was
                                                        removed: nothing was made */
    vnode_put(&n->v);
    if (was == NULL)
        return err;
    if (excl) {
        vnode_put(was);
        return ERR(EEXIST);
    }
    *out = was;
    return 0;
}

static uint64_t tmpfs_create(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, bool excl,
                            struct vnode **out)
{
    return tmpfs_make(dir, name, len, mode, excl, S_IFREG, NULL, 0, out);
}

static uint64_t tmpfs_mkdir(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, struct vnode **out)
{
    return tmpfs_make(dir, name, len, mode, true, S_IFDIR, NULL, 0, out);
}

/* A symbolic link (PLAN.md, w2f): a node of its own, its text
 * written before its name is, by the insert that creates a file. */
static uint64_t tmpfs_symlink(struct vnode *dir, const char *name, uint64_t len, const char *text, uint64_t tlen,
                              struct vnode **out)
{
    return tmpfs_make(dir, name, len, 0777, true, S_IFLNK, text, tlen, out);
}

/* A hard link (PLAN.md, w2f): one more record naming v, by the insert
 * that names a new file, handed v (files/tmpfs_dir.lean's test inserts
 * any node, one with names among them; link_count: nlink is the
 * records naming it). The core has refused a directory (EPERM) and a
 * node of another mount (EXDEV); refused again here, as the contract
 * has them. The name is charged to nr_inodes as the reference kernel
 * charges it, before it is published (xnames), and given back where
 * none was made. A node with no name left is ENOENT, read before the
 * insert with no lock: a link racing the node's last unlink can name
 * it again where Linux, which reads the count under the node's lock,
 * answers ENOENT (syscall/ABI.md). */
static uint64_t tmpfs_link(struct vnode *v, struct vnode *dir, const char *name, uint64_t len)
{
    if (!S_ISDIR(dir->mode))
        return ERR(ENOTDIR);
    if (len > NAME_MAX)
        return ERR(ENAMETOOLONG);
    struct tmpfs_node *d = node_of(dir), *n = node_of(v);
    if (v->ops != &tmpfs_vops || n->tf != d->tf)
        return ERR(EXDEV);
    if (S_ISDIR(v->mode))
        return ERR(EPERM);
    if (__atomic_load_n(&v->nlink, __ATOMIC_ACQUIRE) == 0)
        return ERR(ENOENT);
    if (at_reserve())
        return ERR(ENOMEM);
    if (!name_charge(d->tf)) {                       /* at the node limit: a name that is there is EEXIST,
                                                        as the reference kernel's lookup is first */
        struct vnode *x = tmpfs_dir_lookup(d->tf, dir, name, len);
        if (x == NULL)
            return ERR(ENOSPC);
        vnode_put(x);
        return ERR(EEXIST);
    }
    (void)__atomic_fetch_add(&n->xnames, 1, __ATOMIC_ACQ_REL);
    struct tmpfs_ent *e = kmalloc(sizeof *e);
    if (e == NULL) {
        xname_giveback(n);
        return ERR(ENOMEM);
    }
    memset(e, 0, sizeof *e);
    uint64_t err = 0;
    struct vnode *was = tmpfs_dir_insert(d->tf, dir, e, v, 0, name, len, &err);
    if (was == NULL && err == 0) {                   /* named: the node's ctime, the directory's times */
        adaptive_acquire(&n->lock);
        uint64_t t[2];
        now(t);
        tset(n->ctime, t);
        adaptive_release(&n->lock);
        dir_changed(d);
        return 0;
    }
    kfree(e);
    xname_giveback(n);
    if (was == NULL)
        return err;                                  /* the directory was removed: ENOENT */
    vnode_put(was);
    return ERR(EEXIST);
}

/* A link's text (vnode_ops.readlink): at most n bytes of it, no NUL;
 * the atime by relatime's rule, as a read's (Linux's readlink touches
 * it; a walk through the link does not here: syscall/ABI.md). */
static uint64_t tmpfs_readlink(struct vnode *v, char *buf, uint64_t n)
{
    if (v->link == NULL)
        return ERR(EINVAL);
    uint64_t k = v->size < n ? v->size : n;
    memcpy(buf, v->link, k);
    struct tmpfs_node *x = node_of(v);
    adaptive_acquire(&x->lock);
    accessed(x);
    adaptive_release(&x->lock);
    return k;
}

/* The emitted remove checks the kind and emptiness atomically under
 * the name lock; tmpfs_unlinked sets the exact node's ctime before
 * putting the name's reference. Only the detached record is ours. */
static uint64_t tmpfs_remove(struct vnode *dir, const char *name, uint64_t len, bool directory)
{
    if (!S_ISDIR(dir->mode))
        return ERR(ENOTDIR);
    struct tmpfs_node *d = node_of(dir);
    uint64_t err = 0;
    struct tmpfs_ent *e = tmpfs_dir_remove(d->tf, dir, directory, name, len, &err);
    if (e == NULL)
        return err != 0 ? err : ERR(ENOENT);
    kfree(e);                                        /* out of the list, its reference put: the caller's */
    dir_changed(d);
    return 0;
}

static uint64_t tmpfs_unlink(struct vnode *dir, const char *name, uint64_t len)
{
    return tmpfs_remove(dir, name, len, false);
}

static uint64_t tmpfs_rmdir(struct vnode *dir, const char *name, uint64_t len)
{
    return tmpfs_remove(dir, name, len, true);
}

/* The node lock, for the core (vnode_ops.lock). */
static void tmpfs_lock(struct vnode *v) { adaptive_acquire(&node_of(v)->lock); }
static void tmpfs_unlock(struct vnode *v) { adaptive_release(&node_of(v)->lock); }

static uint64_t size_of(struct vnode *v) { return __atomic_load_n(&v->size, __ATOMIC_ACQUIRE); }

/* Bytes [off, off + n) of the file, cut into runs of one page: a
 * page with a frame is copied, a hole is zeros; the atime by
 * relatime's rule. The caller holds the node's lock (the core's
 * read and pread64, files/calls.c; exec's image_read). */
static uint64_t tmpfs_read(struct vnode *v, uint64_t off, void *buf, uint64_t n)
{
    if (!S_ISREG(v->mode))
        return ERR(EINVAL);
    struct tmpfs_node *nd = node_of(v);
    uint64_t size = size_of(v);
    accessed(nd);                                    /* as Linux's file_accessed: at the end of the
                                                        file too */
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
 * grows to the last byte taken; mtime and ctime are now's when a
 * byte was. The caller holds the node's lock. */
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
        bool hole = tmpfs_page_find(nd, page / TMPFS_SLOTS, page % TMPFS_SLOTS) == NULL;
        err = tmpfs_page_make(nd->tf, nd, page / TMPFS_SLOTS, page % TMPFS_SLOTS);
        if (err != 0)
            break;
        if (hole)
            nd->pages++;                             /* st_blocks: a frame more */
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
    touch_mc(nd);                                    /* bytes taken: mtime and ctime */
    *newoff = off + done;
    return done;
}

/* A truncation to ns, ns at most TMPFS_FILE_MAX, under the node's
 * lock, which the caller holds: the frames wholly at or past ns out
 * of the index, the tail of the page that holds ns zeroed from ns
 * (so an extension reads zeros there), and the size stored last.
 * Answers the detached tree, the caller's to free after the release
 * (tmpfs_tree_free: no section grows with the file's size). To 0,
 * the whole index (tmpfs_index_detach, as O_TRUNC's); to a size that
 * is not 0, the emitted cut (files/tmpfs_pages.lean): page pg - 1
 * zeroed from ns % FRAME_SIZE where that is not 0, pg the first page
 * wholly at or past ns, then every page from pg out of the index:
 * in the section, a page zeroed and at most 3 * TMPFS_SLOTS frames
 * freed or slots moved. A larger size takes no frame: every frame's
 * bytes at or past the size are zeros already. mtime and ctime are
 * now's (Linux's, even to the size it was). */
static struct frame *tmpfs_truncate(struct tmpfs_node *n, uint64_t ns)
{
    struct frame *rt = NULL;
    uint64_t size = size_of(&n->v);
    if (ns == 0) {
        rt = tmpfs_index_detach(n);
        n->pages = 0;
    } else if (ns < size) {
        uint64_t pg = (ns + FRAME_SIZE - 1) / FRAME_SIZE;
        if (ns % FRAME_SIZE != 0)
            tmpfs_page_zero(n, (pg - 1) / TMPFS_SLOTS, (pg - 1) % TMPFS_SLOTS, ns % FRAME_SIZE);
        if (pg < (uint64_t)TMPFS_SLOTS * TMPFS_SLOTS)
            rt = tmpfs_index_cut(n->tf, n, pg / TMPFS_SLOTS, pg % TMPFS_SLOTS);
        if (n->pages > pg)
            n->pages = pg;                           /* an upper bound: tmpfs.h */
    }
    (void)__atomic_exchange_n(&n->v.size, ns, __ATOMIC_ACQ_REL);
    touch_mc(n);
    return rt;
}

/* An open of a regular file: O_TRUNC empties it, and sets its mtime
 * and ctime though it was empty (as measured). The index is taken
 * out and the size zeroed under the node's lock, one step against
 * every read and write; its frames are freed after the release, by
 * no one else's leave (they are this thread's alone). */
static uint64_t tmpfs_open(struct vnode *v, uint64_t flags)
{
    if (!(flags & O_TRUNC) || !S_ISREG(v->mode))
        return 0;
    struct tmpfs_node *n = node_of(v);
    adaptive_acquire(&n->lock);
    struct frame *rt = tmpfs_truncate(n, 0);
    adaptive_release(&n->lock);
    tmpfs_tree_free(n->tf, rt);
    return 0;
}

/* The attributes `valid` names (files/vfs.h, KATTR_*), in one
 * section of the node's lock, and the ctime now's: Linux's
 * notify_change for chmod, chown, utimensat and truncate. The size
 * of a regular file only (the core refuses the rest first); EFBIG
 * past TMPFS_FILE_MAX, nothing changed. The frames a truncation
 * detached are freed after the release. */
static uint64_t tmpfs_setattr(struct vnode *v, uint64_t valid, const struct kattr *a)
{
    struct tmpfs_node *n = node_of(v);
    if ((valid & KATTR_SIZE) && (!S_ISREG(v->mode) || a->size > TMPFS_FILE_MAX))
        return S_ISREG(v->mode) ? ERR(EFBIG) : ERR(EINVAL);
    struct frame *rt = NULL;
    uint64_t t[2];
    adaptive_acquire(&n->lock);
    now(t);
    if (valid & KATTR_SIZE)
        rt = tmpfs_truncate(n, a->size);
    uint32_t mode = __atomic_load_n(&v->mode, __ATOMIC_RELAXED);
    if (valid & KATTR_MODE)
        mode = (mode & S_IFMT) | (a->mode & 07777);
    if (valid & KATTR_UID)
        n->uid = a->uid;
    if (valid & KATTR_GID)
        n->gid = a->gid;
    if ((valid & KATTR_KILL_SUIDGID) && !S_ISDIR(mode)) {
        mode &= ~(uint32_t)04000;                    /* S_ISUID */
        if (mode & 00010)                            /* S_IXGRP: a group that may execute */
            mode &= ~(uint32_t)02000;                /* S_ISGID */
    }
    __atomic_store_n(&v->mode, mode, __ATOMIC_RELEASE);   /* the type bits as they were */
    if (valid & KATTR_ATIME_NOW)
        tset(n->atime, t);
    else if (valid & KATTR_ATIME)
        tset(n->atime, a->atime);
    if (valid & KATTR_MTIME_NOW)
        tset(n->mtime, t);
    else if (valid & KATTR_MTIME)
        tset(n->mtime, a->mtime);
    tset(n->ctime, t);
    adaptive_release(&n->lock);
    tmpfs_tree_free(n->tf, rt);
    return 0;
}

/* Nothing backs a tmpfs's bytes but its frames. */
static uint64_t tmpfs_fsync(struct vnode *v)
{
    (void)v;
    return 0;
}

/* A node's attributes are read under its node's lock, so a regular
 * file's size between two whole writes and never inside one (a
 * write call's chunks each move it: files/vfs.c, regfile_write), and
 * the times, owner, group and mode as one setattr left them; the
 * link count at one read. The blocks are Linux's: the frames the
 * file holds, eight 512-byte blocks each (`pages`, tmpfs.h), 0 for a
 * directory. No caller holds the node's lock: fstat and stat take no
 * position lock (files/calls.c). */
static uint64_t tmpfs_getattr(struct vnode *v, struct kstat *st)
{
    struct tmpfs_node *n = node_of(v);
    adaptive_acquire(&n->lock);
    if (S_ISREG(v->mode))
        st->size = size_of(v);
    st->mode = __atomic_load_n(&v->mode, __ATOMIC_RELAXED);
    st->uid = n->uid;
    st->gid = n->gid;
    st->blocks = n->pages * (FRAME_SIZE / 512);
    if (S_ISLNK(v->mode) && v->size >= TMPFS_SHORT_LINK)
        st->blocks = FRAME_SIZE / 512;               /* the reference kernel keeps a longer text in a page */
    st->atime[0] = n->atime[0];
    st->atime[1] = n->atime[1];
    st->mtime[0] = n->mtime[0];
    st->mtime[1] = n->mtime[1];
    st->ctime[0] = n->ctime[0];
    st->ctime[1] = n->ctime[1];
    adaptive_release(&n->lock);
    st->nlink = __atomic_load_n(&v->nlink, __ATOMIC_ACQUIRE);
    return 0;
}

static const struct vnode_ops tmpfs_vops = {
    .lookup = tmpfs_lookup, .getattr = tmpfs_getattr, .read = tmpfs_read, .readdir = tmpfs_readdir,
    .release = tmpfs_release, .create = tmpfs_create, .unlink = tmpfs_unlink, .write = tmpfs_write,
    .open = tmpfs_open, .lock = tmpfs_lock, .unlock = tmpfs_unlock, .setattr = tmpfs_setattr,
    .fsync = tmpfs_fsync, .mkdir = tmpfs_mkdir, .rmdir = tmpfs_rmdir, .link = tmpfs_link,
    .symlink = tmpfs_symlink, .readlink = tmpfs_readlink,
};

/* --- The filesystem type -------------------------------------------- */

/* The data string's options as a mount's arguments. The parser
 * (files/tmpfs_opts.c, emitted and proved: it reads inside the string
 * and ends) answers what the reference kernel refuses; here only the
 * arithmetic from its numbers to pages, shmem_parse_one's: bytes
 * rounded up to a page; a percentage p of memory's pages as
 * DIV_ROUND_UP((p << PAGE_SHIFT) * pages / 100, PAGE_SIZE), the
 * product's 4096 * A / 100 written 40 * A + 96 * A / 100 so that with
 * p at most TMPFS_PCT_MAX nothing passes 64 bits. Memory's pages are
 * frame_count, the frames the allocator was given (the reference
 * kernel's totalram_pages). */
uint64_t tmpfs_args_of(const char *s, uint64_t len, uint64_t src0, uint64_t stflags, struct tmpfs_args *a)
{
    struct tmpfs_opts o;
    memset(&o, 0, sizeof o);
    if (tmpfs_opts_parse(s, len, src0, &o) != 0)
        return ERR(EINVAL);
    a->pages = frame_count / 2;
    a->inodes = frame_count / 2;
    if (o.bk == 1)
        a->pages = (o.bv + FRAME_SIZE - 1) / FRAME_SIZE;
    else if (o.bk == 2) {
        uint64_t prod = o.bv * frame_count;          /* at most 2^20 * frame_count; 96 times
                                                        that below 2^64 while frame_count is
                                                        below 2^37 */
        uint64_t bytes = 40 * prod + 96 * prod / 100;
        a->pages = (bytes + FRAME_SIZE - 1) / FRAME_SIZE;
    } else if (o.bk == 3)
        a->pages = o.bv;
    if (o.ino_set)
        a->inodes = o.ino;
    a->mode = o.mode_set ? (uint32_t)o.mode : 01777;
    a->uid = o.uid_set ? (uint32_t)o.uid : 0;        /* every caller is uid 0 */
    a->gid = o.gid_set ? (uint32_t)o.gid : 0;
    /* The data's superblock flags, the last of each pair: ro makes
     * the mount read-only, rw does not undo MS_RDONLY (the reference
     * kernel's mount flag beside its superblock's); sync and async,
     * mand and nomand set and clear the bit mount(2)'s flag set. */
    if (o.sbro == 1)
        stflags |= ST_RDONLY;
    if (o.sbsync != 0)
        stflags = o.sbsync == 1 ? stflags | ST_SYNCHRONOUS : stflags & ~(uint64_t)ST_SYNCHRONOUS;
    if (o.sbmand != 0)
        stflags = o.sbmand == 1 ? stflags | ST_MANDLOCK : stflags & ~(uint64_t)ST_MANDLOCK;
    a->stflags = stflags;
    return 0;
}

/* A mount: its arguments are a struct tmpfs_args (tmpfs_args_of's).
 * The size limit in pages, none being all of memory's frames (the
 * reserve's test stops a write first), the node limit, the root a
 * directory of the mode, owner and group asked, inode 1, with the
 * mount's reference and its parent word's, its own, charged as the
 * first node (the reference kernel's root counts against
 * nr_inodes); read-only (mount.rdonly) where its f_flags say so. */
static uint64_t tmpfs_mount(struct mount *m, const void *source, uint64_t source_len, struct vnode **root)
{
    if (source == NULL || source_len != sizeof(struct tmpfs_args))
        return ERR(EINVAL);
    const struct tmpfs_args *a = source;
    struct tmpfs *tf = kmalloc(sizeof *tf);
    if (tf == NULL)
        return ERR(ENOMEM);
    memset(tf, 0, sizeof *tf);
    tf->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_TMPFS);
    tf->limit = a->pages != 0 ? a->pages : frame_count;
    tf->bnone = a->pages == 0;
    tf->nlimit = a->inodes;
    tf->stflags = a->stflags;
    tf->next_ino = 1;
    tf->mnt = m;
    uint64_t err = 0;
    struct tmpfs_node *r = node_new(tf, S_IFDIR | (a->mode & 07777), &err);
    if (r == NULL) {
        kfree(tf);
        return err;                                  /* ENOMEM: nr_inodes is at least the root's */
    }
    r->uid = a->uid;
    r->gid = a->gid;
    tf->rootn = r;
    tmpfs_dir_root(tf, &r->v);                       /* a live directory, its own parent, nlink 2 */
    m->priv = tf;
    m->rdonly = (a->stflags & ST_RDONLY) != 0;      /* before the record is published (vfs.h) */
    *root = &r->v;
    return 0;
}

/* statfs(2) of a vnode of the mount: the reference kernel's
 * shmem_statfs as measured (doc/tmpfs-survey.md, 1.2; user/
 * t_tmpmount.c): TMPFS_MAGIC, a page as the block, the limit as the
 * blocks and what is not charged as the free ones, the node limit as
 * the files and what is not charged as the free ones (the root is one
 * made; a name past a node's first is one more, as the reference
 * kernel's), each 0 where the mount has no limit, NAME_MAX, the
 * mount's flags. `used` and `charged` are read with no lock, one
 * instant's each. */
static uint64_t tmpfs_statfs(struct vnode *v, struct kstatfs *st)
{
    struct tmpfs *tf = node_of(v)->tf;
    uint64_t used = __atomic_load_n(&tf->used, __ATOMIC_ACQUIRE);
    uint64_t nodes = __atomic_load_n(&tf->charged, __ATOMIC_ACQUIRE);
    st->type = TMPFS_MAGIC;
    st->bsize = FRAME_SIZE;
    if (!tf->bnone) {
        st->blocks = tf->limit;
        st->bfree = st->bavail = tf->limit - used;
    }
    if (tf->nlimit != 0) {
        st->files = tf->nlimit;
        st->ffree = tf->nlimit - nodes;
    }
    st->namelen = NAME_MAX;
    st->fsid[0] = (uint32_t)v->mnt->dev;
    st->fsid[1] = (uint32_t)(v->mnt->dev >> 32);
    st->flags = tf->stflags;
    return 0;
}

/* Whether a vnode of the mount is held beyond the filesystem's own
 * references and `extra` to the root (an unmount's: the mount's and
 * the unmounter's), read under the name lock, so exact against the
 * lookups (tmpfs_dir.c's and ".."'s gets are inside its sections,
 * and a get outside one is of a vnode already held). The filesystem's
 * own: a name's one to its node (so a file of several names, a hard
 * link's, has its nlink: the records naming it, files/tmpfs_dir_thm's
 * link_names, exact under the lock), a directory's parent word's one
 * to its parent (so each directory under a node, one each), the
 * root's word to itself. A node no name reaches (an unlinked file
 * open, a removed directory held, a release not yet done) is seen as
 * `nodes` more than the nodes reached; a node of several names is
 * counted once, at the first of its records the walk meets (`seen`,
 * this walk's mark). The walk goes down the lists by each
 * directory's `scan` and up by the parent words; its section is two
 * passes of every list, at most the mount's charged names (LOCKORDER,
 * tmpfs). */
static uint64_t kids(struct tmpfs_node *d)
{
    uint64_t k = 0;
    for (struct tmpfs_ent *e = d->dir.head; e != NULL; e = e->next)
        if (S_ISDIR(e->node->mode))
            k++;
    return k;
}

static bool held_beyond(struct tmpfs *tf, struct tmpfs_node *rt, uint64_t extra)
{
    bool held = false;
    uint64_t reached = 1;
    adaptive_acquire(&tf->lock);
    uint64_t pass = ++tf->pass;
    struct tmpfs_node *x = rt;
    if (__atomic_load_n(&rt->v.refs, __ATOMIC_ACQUIRE) != 1 + extra + kids(rt))
        held = true;
    x->scan = x->dir.head;
    while (!held) {
        struct tmpfs_ent *e = x->scan;
        if (e == NULL) {
            if (x == rt)
                break;
            x = node_of(x->parent);
            continue;
        }
        x->scan = e->next;
        struct tmpfs_node *c = node_of(e->node);
        bool dir = S_ISDIR(c->v.mode);
        if (c->seen != pass) {
            c->seen = pass;
            reached++;
        }
        if (__atomic_load_n(&c->v.refs, __ATOMIC_ACQUIRE) !=
            (dir ? 1 + kids(c) : __atomic_load_n(&c->v.nlink, __ATOMIC_ACQUIRE)))
            held = true;
        else if (dir) {
            c->scan = c->dir.head;
            x = c;
        }
    }
    if (!held && reached != __atomic_load_n(&tf->nodes, __ATOMIC_ACQUIRE))
        held = true;
    adaptive_release(&tf->lock);
    return held;
}

static uint64_t tmpfs_busy(struct mount *m)
{
    struct tmpfs *tf = m->priv;
    return held_beyond(tf, tf->rootn, 2) ? 1 : 0;
}

/* After an unmount's busy said no vnode is held and the mount is
 * unpublished: every record, node and frame freed, the tree walked
 * as busy walks it, each directory freed after its names, a file of
 * several names at its last record (its nlink, counted down here).
 * Nothing but this thread can reach the mount, so no lock is
 * contended; the node locks are taken around the index's detach as
 * the release takes them. */
static void node_free(struct tmpfs *tf, struct tmpfs_node *n)
{
    adaptive_acquire(&n->lock);
    struct frame *rt = tmpfs_index_detach(n);
    adaptive_release(&n->lock);
    tmpfs_tree_free(tf, rt);
    if (n->v.link != NULL)
        kfree((void *)n->v.link);
    names_uncharge(tf, n->xnames);
    kfree(n);
    node_uncharge(tf);
}

static void tmpfs_unmount(struct mount *m)
{
    struct tmpfs *tf = m->priv;
    struct tmpfs_node *x = tf->rootn;
    x->scan = x->dir.head;
    for (;;) {
        struct tmpfs_ent *e = x->scan;
        if (e == NULL) {
            struct tmpfs_node *p = x == tf->rootn ? NULL : node_of(x->parent);
            node_free(tf, x);
            if (p == NULL)
                break;
            x = p;
            continue;
        }
        x->scan = e->next;
        struct tmpfs_node *c = node_of(e->node);
        kfree(e);
        if (S_ISDIR(c->v.mode)) {
            c->scan = c->dir.head;
            x = c;
        } else if (--c->v.nlink == 0)
            node_free(tf, c);
    }
    if (tf->nodes != 0 || tf->charged != 0 || tf->used != 0)
        panic("tmpfs: an unmount left %lu nodes, %lu names and %lu pages", tf->nodes, tf->charged, tf->used);
    m->priv = NULL;
    kfree(tf);
}

static const struct fs_ops tmpfs_fsops = {
    .mount = tmpfs_mount, .busy = tmpfs_busy, .unmount = tmpfs_unmount, .statfs = tmpfs_statfs,
};
static struct fs_type tmpfs_type = { .name = "tmpfs", .ops = &tmpfs_fsops };

bool tmpfs_owns(struct mount *m)
{
    return m->fs == &tmpfs_type;
}

uint64_t tmpfs_expire(struct mount *m)
{
    struct tmpfs *tf = m->priv;
    if (held_beyond(tf, tf->rootn, 2))
        return ERR(EBUSY);
    return __atomic_exchange_n(&tf->expire, 1, __ATOMIC_ACQ_REL) != 0 ? 0 : ERR(EAGAIN);
}

void tmpfs_register(void)
{
    fs_register(&tmpfs_type);
}
