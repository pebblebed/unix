/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A live directory over the shared PTY table. A slave vnode holds
 * the mount root and records the generation observed by lookup. */
#include <stddef.h>
#include "files/devpts.h"
#include "files/vfs.h"
#include "devices/tty/pty.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"

struct root {
    struct vnode v;
    uint64_t flags, mode;
};
struct child {
    struct vnode v;
    uint64_t owner;
};

static uint64_t getattr(struct vnode *v, struct kstat *st)
{
    if (S_ISCHR(v->mode)) {
        uint64_t owner = ((struct child *)v)->owner;
        st->uid = (uint32_t)owner;
        st->gid = owner >> 32;
    }
    return 0;
}

static const struct vnode_ops ops;

static void release(struct vnode *v)
{
    if (S_ISCHR(v->mode))
        vnode_put(v->mnt->root);
    kfree(v);
}

static uint64_t lookup(struct vnode *dir, const char *s, uint64_t len, struct vnode **out)
{
    if (len == 2 && !memcmp(s, "..", 2)) {
        *out = vnode_get(dir);
        return 0;
    }
    bool clone = len == 4 && !memcmp(s, "ptmx", 4);
    uint64_t i = 0, g = 0, owner = 0;
    if (!clone) {
        if (!len || len > 2 || (len > 1 && *s == '0'))
            return ERR(ENOENT);
        for (uint64_t j = 0; j < len; j++) {
            if (s[j] < '0' || s[j] > '9')
                return ERR(ENOENT);
            i = i * 10 + s[j] - '0';
        }
        if (i >= PTY_MAX)
            return ERR(ENOENT);
        do {
            g = pty_generation(i);
            if (!g)
                return ERR(ENOENT);
            owner = pty_owner(i);
        } while (g != pty_generation(i));
    }
    struct child *node = kmalloc(sizeof *node);
    if (!node)
        return ERR(ENOMEM);
    vnode_get(dir);
    node->owner = owner;
    struct vnode *v = &node->v;
    *v = (struct vnode){ .ops = &ops, .mnt = dir->mnt, .refs = 1, .nlink = 1,
        .ino = clone ? 2 : i + 3, .priv = (void *)g,
        .mode = S_IFCHR | (clone ? 0 : ((struct root *)dir)->mode),
        .rdev = clone ? makedev(5, 2) : makedev(PTY_MAJOR, i) };
    *out = v;
    return 0;
}

static uint64_t readdir(struct vnode *v, uint64_t *pos, struct kdirent *de)
{
    (void)v;
    while (*pos < PTY_MAX + 3) {
        uint64_t k = (*pos)++;
        if (k < 3) {
            const char *s = k == 0 ? "." : k == 1 ? ".." : "ptmx";
            de->ino = k == 2 ? 2 : 1;
            de->type = k == 2 ? DT_CHR : DT_DIR;
            de->namelen = strlen(s);
            memcpy(de->name, s, de->namelen + 1);
        } else {
            uint64_t i = k - 3;
            if (!pty_generation(i))
                continue;
            de->ino = k;
            de->type = DT_CHR;
            de->namelen = i >= 10 ? 2 : 1;
            de->name[0] = '0' + i / 10;
            de->name[de->namelen - 1] = '0' + i % 10;
            de->name[de->namelen] = 0;
        }
        return 1;
    }
    return 0;
}

static uint64_t create(struct vnode *v, const char *s, uint64_t n, uint32_t mode,
                       bool excl, struct vnode **out)
{
    (void)v; (void)s; (void)n; (void)mode; (void)excl; (void)out;
    return ERR(EACCES);
}

static uint64_t unlink(struct vnode *v, const char *s, uint64_t n)
{
    (void)v; (void)s; (void)n;
    return ERR(EPERM);
}

static const struct vnode_ops ops = {
    .lookup = lookup, .readdir = readdir, .release = release,
    .create = create, .unlink = unlink, .getattr = getattr,
};

static uint64_t mount_pts(struct mount *m, const void *src, uint64_t len, struct vnode **out)
{
    if (len != sizeof(struct mount_options))
        return ERR(EINVAL);
    const struct mount_options *o = src;
    uint64_t mode = 0600;
    for (uint64_t i = 0; i < o->len; ) {
        uint64_t start = i;
        while (i < o->len && o->data[i] != ',')
            i++;
        if (i - start >= 5 && !memcmp(o->data + start, "mode=", 5)) {
            mode = 0;
            for (uint64_t j = start + 5; j < i; j++) {
                char c = o->data[j];
                if (c < '0' || c > '7' || mode > 077)
                    return ERR(EINVAL);
                mode = mode * 8 + c - '0';
            }
        }
        i++;
    }
    struct root *d = kmalloc(sizeof *d);
    if (!d)
        return ERR(ENOMEM);
    *d = (struct root){ .flags = o->stflags, .mode = mode,
        .v = { .ops = &ops, .mnt = m, .mode = S_IFDIR | 0755, .ino = 1, .refs = 1, .nlink = 2 } };
    *out = &d->v;
    return 0;
}

static uint64_t busy(struct mount *m)
{
    return __atomic_load_n(&m->root->refs, __ATOMIC_ACQUIRE) != 2;
}

static uint64_t statfs(struct vnode *v, struct kstatfs *st)
{
    st->type = DEVPTS_SUPER_MAGIC;
    st->bsize = 1024;
    st->namelen = NAME_MAX;
    st->flags = ((struct root *)v->mnt->root)->flags;
    return 0;
}

static uint64_t user_mount(struct vnode *at, const struct mount_options *opts)
{
    return S_ISDIR(at->mode) ? vfs_mount("devpts", opts, sizeof *opts, at) : ERR(ENOTDIR);
}

void devpts_register(void)
{
    static const struct fs_ops operations = {
        .user_mount = user_mount, .mount = mount_pts, .busy = busy, .statfs = statfs,
    };
    static struct fs_type type = { .name = "devpts", .ops = &operations, .no_cover = true };
    fs_register(&type);
}
