/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The initramfs: a read-only filesystem over a cpio archive in newc
 * form, the archive the boot loader placed in memory as a multiboot
 * module (tools/mkinitrd.py writes it; the reference Linux kernel
 * boots the same file). The first implementation of fs_ops and
 * vnode_ops (files/INVARIANTS.md). Trusted C.
 *
 * The archive is parsed once at mount into a tree of nodes, each a
 * vnode with the entry's mode, size and rdev and a pointer to its
 * bytes in the archive, which stay where the loader put them (the
 * boot allocator reserved the module's pages). Directories hold
 * their children in a list in archive order; an entry whose parent
 * directories are not in the archive gets them made. The tree never
 * changes after the mount, so lookups take no lock, and a vnode's
 * release does nothing: the filesystem owns its nodes for the
 * kernel's life. Hard links are the archive's: entries that share
 * an inode number with a link count above one are one file under
 * several names, the data on the last of them (the convention cpio
 * and the reference kernel follow), so when that entry arrives
 * every node of the inode made so far takes its bytes and size,
 * and each reports the count as its nlink; the nodes stay
 * separate (no inode object of its own: the archive never changes).
 * A symbolic link's target, the entry's data, is copied at mount to a
 * NUL-terminated string the node keeps for the kernel's life (vfs.h's
 * link, as Linux's i_link), its size the target's length; readlink
 * copies it out. The walk does not follow links yet (PLAN.md, F4d):
 * a link in the middle of a path is a non-directory. */
#include <stddef.h>
#include "files/vfs.h"
#include "files/reclaim.h"
#include "vm/space.h"
#include "memory_management/page_alloc/frame.h"
#include "syscall/syscall.h"
#include "memory_management/slab_alloc/slab.h"
#include "devices/console/console.h"
#include "lib/string.h"
#include "lib/panic.h"
#include "files/ifs_prims.h"
#include "files/pack_prims.h"
#include "arch/x86_64/hal/page.h"

static const struct vnode_ops initramfs_vops;

static struct inode *node_of(struct vnode *v) { return (struct inode *)v; }

static uint8_t dtype_of(uint32_t mode)
{
    switch (mode & S_IFMT) {
    case S_IFDIR: return DT_DIR;
    case S_IFBLK: return DT_BLK;
    case S_IFCHR: return DT_CHR;
    case S_IFREG: return DT_REG;
    case S_IFLNK: return DT_LNK;
    case S_IFIFO: return DT_FIFO;
    default: return DT_UNKNOWN;
    }
}

static struct inode *node_new(struct mount *m, struct inode *parent, const char *name, uint64_t len,
                              uint32_t mode, uint64_t ino)
{
    struct inode *n = kmalloc(sizeof *n);
    if (n == NULL)
        return NULL;
    memset(n, 0, sizeof *n);
    n->v.ops = &initramfs_vops;
    n->page_lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_TMPNODE);
    if (S_ISREG(mode)) {
        n->canonical = n;
        cache_init(&n->v, &n->cache, &n->page_lock);
    }
    n->v.mnt = m;
    n->v.mode = mode;
    n->v.ino = ino;
    n->v.nlink = S_ISDIR(mode) ? 2 : 1;
    n->v.refs = 1;                                   /* the filesystem's own, never dropped */
    n->parent = parent;
    memcpy(n->name, name, len);
    n->name[len] = 0;
    n->namelen = (uint8_t)len;
    if (parent != NULL) {
        struct inode **pp = &parent->children;       /* appended: archive order */
        while (*pp != NULL)
            pp = &(*pp)->next;
        *pp = n;
        if (S_ISDIR(mode))
            parent->v.nlink++;
    }
    return n;
}

/* The data entry of a hard-linked inode has arrived: every node of
 * the archive inode made before it takes the bytes. */
static struct inode *prior_link(struct inode *dir, struct inode *node, uint64_t ino)
{
    for (struct inode *c = dir->children; c; c = c->next) {
        if (c != node && S_ISREG(c->v.mode) && c->v.nlink > 1 && c->aino == ino)
            return c->canonical;
        if (S_ISDIR(c->v.mode)) {
            struct inode *p = prior_link(c, node, ino);
            if (p)
                return p;
        }
    }
    return NULL;
}

static void link_fill(struct inode *d, uint64_t aino, const uint8_t *data, uint64_t size)
{
    for (struct inode *c = d->children; c != NULL; c = c->next) {
        if (S_ISREG(c->v.mode) && c->aino == aino && c->v.size == 0) {
            c->data = data;
            c->v.size = size;
        }
        if (S_ISDIR(c->v.mode))
            link_fill(c, aino, data, size);
    }
}

/* A child by name, for building the tree at mount (dir_for, below).
 * A lookup after mount is files/ifs.c's ifs_find. */
static struct inode *child_find(struct inode *dir, const char *name, uint64_t len)
{
    for (struct inode *c = dir->children; c != NULL; c = c->next)
        if (c->namelen == len && memcmp(c->name, name, len) == 0)
            return c;
    return NULL;
}

/* --- vnode_ops ------------------------------------------------------ */

static uint64_t ifs_lookup(struct vnode *dir, const char *name, uint64_t len, struct vnode **out)
{
    struct vnode *w = ifs_find(dir, name, len);      /* files/ifs.c: the parent for "..", or the child */
    if (w == NULL)
        return ERR(ENOENT);
    *out = vnode_get(w);
    return 0;
}

static uint64_t ifs_read(struct vnode *v, uint64_t off, void *buf, uint64_t n, bool noatime)
{
    (void)noatime;
    struct inode *f = node_of(v);
    uint64_t k = span_len(v->size, off, n);          /* files/pack.c: at most n, and off + k within size */
    if (k != 0)
        memcpy(buf, f->data + off, k);
    return k;
}

/* Entries by index: 0 is ".", 1 is "..", then the children. */
static uint64_t ifs_readdir(struct vnode *dir, uint64_t *pos, struct kdirent *out)
{
    struct inode *d = node_of(dir);
    uint64_t i = *pos;
    if (i == 0 || i == 1) {
        struct inode *target = i == 0 || d->parent == NULL ? d : d->parent;
        out->ino = target->v.ino;
        out->type = DT_DIR;
        out->namelen = (uint8_t)(i + 1);
        out->name[0] = '.';
        out->name[1] = '.';
        out->name[i + 1] = 0;
        *pos = i + 1;
        return 1;
    }
    struct inode *c = node_of(ifs_child_at(dir, i));
    if (c == NULL)
        return 0;
    out->ino = c->v.ino;
    out->type = dtype_of(c->v.mode);
    out->namelen = c->namelen;
    memcpy(out->name, c->name, c->namelen + 1);
    *pos = i + 1;
    return 1;
}

/* At most n bytes of the link's target, no NUL (Linux's readlink). */
static uint64_t ifs_readlink(struct vnode *v, char *buf, uint64_t n)
{
    uint64_t k = v->size < n ? v->size : n;
    memcpy(buf, v->link, k);
    return k;
}

static void ifs_release(struct vnode *v)
{
    (void)v;                                         /* the tree lives as long as the kernel */
}

static uint64_t ifs_page_read(struct vnode *v, struct file *f, uint64_t off,
                               struct frame *dst, struct page_info *info)
{
    uint8_t *buf = frame_virt(dst);
    (void)f;
    uint64_t n = ifs_read(v, off, buf, FRAME_SIZE, false);
    memset(buf + n, 0, FRAME_SIZE - n);
    info->valid = n;
    return 0;
}

/* Permanent archive nodes own their clean slots. Fill is a bounded
 * memory copy under the object lock, so there is no loser allocation. */
struct clean_page {
    uint64_t off;
    struct frame *frame;
    struct clean_page *next;
    struct clean_page **prev;   /* backlink in the object's hash bucket */
    struct inode *node;
    struct clean_page *queued;
};

/* A slot is on this FIFO or belongs to exactly one scanner. Only the
 * scanner can unlink it. The permanent canonical node and cache hold
 * keep the dequeued pointer valid until we can take the object lock.
 * frame_lock protects only the constant-time queue operations here. */
static struct clean_page *clean_head, **clean_tail = &clean_head;

static void enqueue(struct clean_page *p)
{
    adaptive_acquire(&frame_lock);
    p->queued = NULL;
    *clean_tail = p;
    clean_tail = &p->queued;
    adaptive_release(&frame_lock);
}

static bool immutable(struct inode *n, struct frame *f)
{
    return n->v.ops == &initramfs_vops && n->canonical == n && S_ISREG(n->v.mode) &&
           f->owner == FRAME_OWNER_USER;
}

enum reclaim_result initramfs_reclaim_one(void)
{
    adaptive_acquire(&frame_lock);
    struct clean_page *p = clean_head;
    if (p) {
        clean_head = p->queued;
        if (!clean_head)
            clean_tail = &clean_head;
    }
    adaptive_release(&frame_lock);
    if (!p)
        return RECLAIM_EMPTY;

    struct inode *n = p->node;
    struct page_cache *c = &n->cache;
    struct frame *f = p->frame;
    adaptive_acquire(c->lock);
    if (!reclaim_isolate(immutable(n, f), c->intent || c->invalidating ||
                         c->pending || c->epoch == UINT64_MAX, c->builders)) {
        enqueue(p);
        adaptive_release(c->lock);
        return RECLAIM_SKIP;
    }
    vnode_get(&n->v);
    frame_share(f);
    c->intent = c->invalidating = true;
    c->epoch++;
    c->pending = c->live;
    c->live = NULL;
    adaptive_release(c->lock);

    /* The tail operation matches just this frame, including at offset
     * zero. A private copy at the same file offset must survive. */
    cache_sweep(c, p->off, false, f);

    adaptive_acquire(c->lock);
    bool valid = reclaim_recheck(*p->prev == p && p->frame == f, immutable(n, f));
    uint64_t d = __atomic_load_n(&f->dropped, __ATOMIC_ACQUIRE);
    uint64_t s = __atomic_load_n(&f->shared, __ATOMIC_ACQUIRE);
    bool drop = reclaim_drop(valid, s, d);
    if (drop) {
        *p->prev = p->next;
        if (p->next)
            p->next->prev = p->prev;
    } else {
        enqueue(p);
    }
    c->intent = c->invalidating = false;
    cache_changed(c);
    adaptive_release(c->lock);
    cache_wake(c);
    frame_drop(f);
    if (drop) {
        frame_drop(f);
        kfree(p);
    }
    vnode_put(&n->v);
    return drop ? RECLAIM_FREED : RECLAIM_SKIP;
}

static uint64_t ifs_page_get(struct vnode *v, uint64_t off, bool shared, struct frame **out)
{
    (void)shared;
    struct inode *n = node_of(v)->canonical;
    struct clean_page **head = &n->pages[(off / FRAME_SIZE) % 32], *p = *head;
    while (p && p->off != off)
        p = p->next;
    if (cache_action(p != NULL, 1) == 1) {
        if (__atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) <= USER_FRAME_RESERVE ||
            !(p = kmalloc(sizeof *p)))
            return ERR(ENOMEM);
        p->frame = frame_alloc(FRAME_OWNER_USER);
        if (!p->frame) {
            kfree(p);
            return ERR(ENOMEM);
        }
        struct page_info info;
        ifs_page_read(v, NULL, off, p->frame, &info);
        p->off = off;
        p->next = *head;
        p->node = n;
        p->prev = head;
        if (*head)
            (*head)->prev = &p->next;
        *head = p;
        enqueue(p);
    }
    frame_share(p->frame);
    *out = p->frame;
    return 0;
}

static const struct vnode_ops initramfs_vops = {
    .page_get = ifs_page_get,
    .page_read = ifs_page_read,
    .lookup = ifs_lookup, .read = ifs_read, .readdir = ifs_readdir, .readlink = ifs_readlink,
    .release = ifs_release,
};

/* --- The archive ---------------------------------------------------- */

/* newc: a 110-byte ASCII header of 13 eight-digit hex fields after
 * the magic, the name (NUL included) padded to four bytes, the data
 * padded to four bytes. */
struct newc {
    char magic[6];
    char ino[8], mode[8], uid[8], gid[8], nlink[8], mtime[8], filesize[8];
    char devmajor[8], devminor[8], rdevmajor[8], rdevminor[8], namesize[8], check[8];
};
_Static_assert(sizeof(struct newc) == 110, "a newc header is 110 bytes");

static bool hex(const char *s, uint64_t *out)
{
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) {
        char c = s[i];
        uint64_t d;
        if (c >= '0' && c <= '9') d = (uint64_t)(c - '0');
        else if (c >= 'a' && c <= 'f') d = (uint64_t)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') d = (uint64_t)(c - 'A' + 10);
        else return false;
        v = v * 16 + d;
    }
    *out = v;
    return true;
}

static uint64_t pad4(uint64_t x) { return (x + 3) & ~(uint64_t)3; }

/* A link's target, the entry's size bytes at data, kept as a string
 * for the kernel's life: EINVAL for an empty target or one of
 * PATH_MAX_KERNEL bytes or more (tools/mkinitrd.py refuses both). */
static uint64_t link_set(struct inode *n, const uint8_t *data, uint64_t size)
{
    if (size == 0 || size > PATH_MAX_KERNEL - 1)
        return ERR(EINVAL);
    char *t = kmalloc(size + 1);
    if (t == NULL)
        return ERR(ENOMEM);
    memcpy(t, data, size);
    t[size] = 0;
    n->v.link = t;
    n->v.size = size;
    return 0;
}

/* The directory for the path's leading components, made as needed
 * (an archive may list "a/b" before "a"), and the final component. */
static struct inode *dir_for(struct mount *m, struct inode *root, const char *path, uint64_t len,
                             const char **last, uint64_t *lastlen, uint64_t *next_ino)
{
    struct inode *d = root;
    const char *p = path, *end = path + len;
    for (;;) {
        const char *q = p;
        while (q < end && *q != '/')
            q++;
        if (q == end) {
            *last = p;
            *lastlen = (uint64_t)(q - p);
            return d;
        }
        uint64_t clen = (uint64_t)(q - p);
        if (clen > NAME_MAX)
            return NULL;
        struct inode *c = clen == 0 ? d : child_find(d, p, clen);
        if (c == NULL) {
            c = node_new(m, d, p, clen, S_IFDIR | 0755, (*next_ino)++);
            if (c == NULL)
                return NULL;
        }
        d = c;
        p = q + 1;
    }
}

static uint64_t ifs_mount(struct mount *m, const void *source, uint64_t len, struct vnode **root_out)
{
    const uint8_t *a = source;
    struct inode *root = node_new(m, NULL, "", 0, S_IFDIR | 0755, 1);
    if (root == NULL)
        return ERR(ENOMEM);
    uint64_t next_ino = 2, off = 0, files = 0;
    for (;;) {
        if (off + sizeof(struct newc) > len)
            return ERR(EINVAL);
        const struct newc *h = (const struct newc *)(a + off);
        if (memcmp(h->magic, "070701", 6) != 0)
            return ERR(EINVAL);
        uint64_t mode, size, namesize, rmaj, rmin, aino, nlink;
        if (!hex(h->mode, &mode) || !hex(h->filesize, &size) || !hex(h->namesize, &namesize) ||
            !hex(h->rdevmajor, &rmaj) || !hex(h->rdevminor, &rmin) || !hex(h->ino, &aino) ||
            !hex(h->nlink, &nlink))
            return ERR(EINVAL);
        uint64_t name_off = off + sizeof(struct newc);
        if (namesize == 0 || name_off + namesize > len)
            return ERR(EINVAL);
        const char *name = (const char *)(a + name_off);
        uint64_t data_off = pad4(name_off + namesize);
        if (data_off + size > len)
            return ERR(EINVAL);
        if (namesize == 11 && memcmp(name, "TRAILER!!!", 11) == 0)
            break;
        uint64_t nlen = namesize - 1;                /* without the NUL */
        while (nlen > 0 && name[0] == '/') {         /* "/bin" and "bin" name the same */
            name++;
            nlen--;
        }
        if (!(nlen == 1 && name[0] == '.') && nlen != 0) {
            const char *last;
            uint64_t lastlen;
            struct inode *d = dir_for(m, root, name, nlen, &last, &lastlen, &next_ino);
            if (d == NULL || lastlen > NAME_MAX)
                return ERR(ENOMEM);
            struct inode *n = lastlen == 0 ? d : child_find(d, last, lastlen);
            if (n == NULL) {
                n = node_new(m, d, last, lastlen, (uint32_t)mode, next_ino++);
                if (n == NULL)
                    return ERR(ENOMEM);
            } else {
                n->v.mode = (uint32_t)mode;          /* a directory listed after its children */
            }
            if (S_ISREG(mode)) {
                n->data = a + data_off;
                n->v.size = size;
                if (nlink > 1) {                     /* a hard link: one of several names */
                    n->v.nlink = nlink;
                    n->aino = aino;
                    struct inode *p = prior_link(root, n, aino);
                    if (p) {
                        n->canonical = p;
                        n->v.obj_id = p->v.obj_id;
                        n->v.cache = p->v.cache;
                        if (!size) {
                            n->data = p->data;
                            n->v.size = p->v.size;
                        }
                    }
                    if (size > 0)
                        link_fill(root, aino, n->data, size);
                }
            }
            if (S_ISLNK(mode)) {
                uint64_t e = link_set(n, a + data_off, size);
                if (IS_ERR(e))
                    return e;
            }
            if (S_ISCHR(mode) || S_ISBLK(mode))
                n->v.rdev = makedev(rmaj, rmin);
            files++;
        }
        off = pad4(data_off + size);
    }
    printk("initramfs: %lu entries, %lu bytes\n", files, len);
    *root_out = &root->v;                            /* the filesystem's own reference is the mount's */
    return 0;
}

/* statfs(2): ramfs's answer, as the reference kernel's simple_statfs
 * gives it (the type, a page as the block, NAME_MAX, no counts) and
 * its fsid, the mount's st_dev. The reference kernel's initramfs is
 * a tmpfs, whose type and counts differ (syscall/ABI.md, statfs). */
static uint64_t ifs_statfs(struct vnode *v, struct kstatfs *st)
{
    st->type = RAMFS_MAGIC;
    st->bsize = PAGE_SIZE;
    st->namelen = NAME_MAX;
    st->fsid[0] = (uint32_t)v->mnt->dev;
    st->fsid[1] = (uint32_t)(v->mnt->dev >> 32);
    return 0;
}

static const struct fs_ops initramfs_ops = { .mount = ifs_mount, .statfs = ifs_statfs };
static struct fs_type initramfs_type = { .name = "initramfs", .ops = &initramfs_ops };

void initramfs_register(void)
{
    fs_register(&initramfs_type);
}
