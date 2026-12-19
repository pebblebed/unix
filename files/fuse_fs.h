/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The filesystem "fuse" from the inside (PLAN.md, u1e): what
 * files/fuse_mount.c (the type and an instance's life) and
 * files/fuse_vnops.c (the operations) share. Trusted C; the replies
 * are read by files/fuse_reply.c, emitted. */
#pragma once
#include <stdint.h>
#include "concurrency/adaptive.h"
#include "files/vfs.h"
#include "files/fuse.h"
#include "files/fuse_reply.h"

/* The opcodes this kernel sends (Linux 6.12's include/uapi/linux/
 * fuse.h). No other is sent: no INTERRUPT or POLL.
 * DESTROY is sent at an unmount (u1e2), where the
 * reference kernel sends it for fuseblk only. */
#define FUSE_LOOKUP     1
#define FUSE_FORGET     2
#define FUSE_GETATTR    3
#define FUSE_SETATTR    4
#define FUSE_READLINK   5
#define FUSE_SYMLINK    6
#define FUSE_MKNOD      8
#define FUSE_MKDIR      9
#define FUSE_UNLINK     10
#define FUSE_RMDIR      11
#define FUSE_RENAME     12
#define FUSE_LINK       13
#define FUSE_OPEN       14
#define FUSE_READ       15
#define FUSE_STATFS     17
#define FUSE_RELEASE    18
#define FUSE_FSYNC      20
#define FUSE_FLUSH      25
#define FUSE_OPENDIR    27
#define FUSE_READDIR    28
#define FUSE_RELEASEDIR 29
#define FUSE_FSYNCDIR   30
#define FUSE_DESTROY    38
#define FUSE_RENAME2    45

struct fuse_mknod_in { uint32_t mode, rdev, umask, padding; };
struct fuse_mkdir_in { uint32_t mode, umask; };
struct fuse_rename_in { uint64_t newdir; };
struct fuse_rename2_in { uint64_t newdir; uint32_t flags, padding; };
_Static_assert(sizeof(struct fuse_rename_in) == 8, "struct fuse_rename_in");
_Static_assert(sizeof(struct fuse_rename2_in) == 16, "struct fuse_rename2_in");
struct fuse_link_in { uint64_t oldnodeid; };
_Static_assert(sizeof(struct fuse_mknod_in) == 16, "struct fuse_mknod_in");
_Static_assert(sizeof(struct fuse_mkdir_in) == 8, "struct fuse_mkdir_in");
_Static_assert(sizeof(struct fuse_link_in) == 8, "struct fuse_link_in");

#define FUSE_MINOR_OFFERED 31           /* INIT offers 7.31, and no flag */
#define FUSE_NODES_MAX  1024              /* the vnodes of one mount besides its root, at one time */
#define FUSE_DIR_BUF    2048            /* a READDIR's size: KMALLOC_MAX, at most FUSE_IO_MAX */

/* A FUSE vnode: the daemon's node `nodeid`, looked up in `parent`
 * (NULL for the root), held by reference. A directory move transfers
 * that reference under the node table lock, also taken for "..".
 * `v.priv` is the node. */
struct fuse_node {
    struct vnode v;
    uint64_t resident, version;
    struct file *writer;
    uint64_t writing, dirty, error;
    bool drain, wb_queued;
    struct fuse_node *wb_next;
    struct adaptive page_lock;
    struct page_cache cache;
    struct fuse_page *pages[32];
    struct fuse_node *next, **prev; /* reclaim FIFO under frame_lock */
    bool scanning, retired;
    unsigned cursor;
    struct fusefs *fs;
    uint64_t nodeid;
    uint64_t children;                  /* scratch for fusefs_held under the table lock */
    uint64_t forgotten;                 /* rejected table hits already given back, atomic */
    struct fuse_node *parent;
    char *text;                         /* a symbolic link's target (v.link), kmalloc'd */
};

/* The table holds one reference per occupied slot. Blocks are
 * allocated before publication and stay put through the final drain.
 * The emitted operations and fusefs_held share the table lock. */
struct fuse_node_slot {
    uint64_t nid;                       /* daemon's node id, zero when free */
    struct vnode *nvn;                  /* NULL when free */
    uint64_t cnt;                       /* entry replies, including rejected hits */
};

#define FUSE_NODE_BLK 64
#define FUSE_NODE_BLOCKS (FUSE_NODES_MAX / FUSE_NODE_BLK)
struct fuse_nodes {
    struct adaptive lock;
    struct fuse_node_slot *blk[FUSE_NODE_BLOCKS];
};

static inline struct fuse_node_slot *fnode_slot(struct fuse_nodes *t, uint64_t i)
{
    return &t->blk[i / FUSE_NODE_BLK][i % FUSE_NODE_BLK];
}

/* INIT's state: asked and not answered; answered and taken; refused,
 * or the connection ended first. */
#define FF_INIT_WAIT 0
#define FF_INIT_OK   1
#define FF_INIT_DEAD 2                  /* the connection ended before an answer */
#define FF_INIT_REFUSED 3               /* an answer that is no fuse_init_out of major 7, minor 23 or more */

struct fusefs {
    uint64_t wb_count; /* queued or active, through vnode_put */
    uint64_t changes; /* atomic clock for attribute replies */
    struct fuse_node root;              /* node 1 */
    struct fuse_conn *conn;             /* one reference, the instance's */
    struct fuse_nodes *nodes;
    uint32_t uid, gid;
    uint64_t max_read, flags;
    uint64_t init;                      /* FF_INIT_*: stored once by the INIT thread, release */
    uint64_t init_gone;                 /* 1 when the INIT thread will touch the instance no more */
    uint64_t minor, max_write;          /* INIT's answer */
    uint64_t no_flush, no_fsync, no_fsyncdir;  /* atomic, set once on ENOSYS */
    uint64_t stflags;                   /* statfs's f_flags of the mount (ST_*), from mount(2)'s */
    uint64_t destroy;                   /* 1 once busy has said 0: the unmount is an unmount, so
                                           DESTROY is sent (vfs_mount's refusal sends none) */
};

void fusewb(void *arg);
void fusefs_sync(struct mount *m);

extern const struct vnode_ops fusefs_vops;

static inline struct fuse_node *fuse_node_of(const struct vnode *v) { return v->priv; }

/* An eviction returns the nonzero node id and the count taken
 * by fnode_get. Subtract the vnode's forgotten count for FORGET. */
struct fuse_evicted {
    uint64_t nodeid, count;
};

/* files/fuse_node.c, emitted from files/fuse_node.lean with its
 * proofs (fuse_node_inv, fuse_node_step, fuse_node_thm): the node
 * table's two operations. */
/* nodeid's vnode, nodeid not 0, with a reference for the caller: the
 * one in the table, its count one more; or nv, a vnode the caller
 * made and alone holds, with its one reference, put in with count 1
 * and a second reference, the table's; or NULL when the table is
 * full and nodeid is not in it. */
struct vnode *fnode_get(struct fuse_nodes *t, uint64_t nodeid, struct vnode *nv);
/* A vnode nothing holds but the table, taken out of it: the table's
 * reference is the caller's, *o its id and entry count. NULL when every
 * vnode in the table is held. */
struct vnode *fnode_evict(struct fuse_nodes *t, struct fuse_evicted *o);
/* files/fuse_vnops.c. */
/* Whether a vnode of the instance is held beyond the references the
 * instance itself accounts for, `root_extra` being the root's beyond
 * its children's. Takes the table's lock. */
uint64_t fusefs_held(struct fusefs *fs, uint64_t root_extra);
/* Every vnode out of the table and freed, no FORGET sent: the
 * unmount's, when nothing holds any. */
void fusefs_drain(struct fusefs *fs);
/* STATFS for statfs(2) of v, a vnode of the instance the caller
 * holds: 0 with *st filled (FUSE_SUPER_MAGIC, the reply's numbers,
 * the mount's flags), or the error (EIO for a reply that is not 80
 * bytes). files/vfs.h's fs_ops.statfs. */
uint64_t fusefs_statfs(struct vnode *v, struct kstatfs *st);
/* DESTROY, at an unmount, when INIT was answered and taken: sent and
 * waited for as any request, so the wait ends at the answer (any:
 * an error, or a body, which is EIO, is the same as none), the
 * connection's end (the daemon's last close) or the unmounter's
 * death, whichever comes first. No lock is held, and the mount is
 * unpublished: nothing else waits on it. */
void fusefs_destroy(struct fusefs *fs);
/* 0 once INIT is answered and taken; ERR(ECONNREFUSED) when the
 * answer was refused (the reference kernel's answer on a connection
 * whose INIT failed); ERR(ENOTCONN) when the connection ended first;
 * ERR(EINTR) for a dying thread. Sleeps until one of them. */
uint64_t fusefs_ready(struct fusefs *fs);
