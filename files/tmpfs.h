/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The tmpfs (files/INVARIANTS.md, "The tmpfs"; doc/tmpfs-survey.md):
 * a filesystem whose names and bytes are kernel memory. Its
 * structures, which the emitted files/tmpfs_dir.c (a directory's
 * list of names, from files/tmpfs_dir.lean) and files/tmpfs_pages.c
 * (a file's index of its frames, from files/tmpfs_pages.lean) read
 * and write, and files/tmpfs.c, trusted, makes and frees.
 *
 * One mount is one struct tmpfs. Its `lock` (class tmpfs) is the
 * name lock: every search of a directory's list and every change of
 * it is one section of it, and a name is the filesystem's reference
 * to its node, taken and dropped inside that section. `used` is the
 * pages of its files' bytes, never more than `limit`, moved by
 * locked operations through the pool of free units, `room`.
 *
 * A node is two (PLAN.md, x-tmpfs-busy and x-tmpfs-held-emit;
 * files/INVARIANTS.md, "A tmpfs's busy answer is a count"): the
 * storage node, the filesystem's own record, which happens to reside
 * in memory and has a vnode's layout (`own`), and the vnode (`v`,
 * first), the ordinary in-memory vnode of a file in active use. The
 * vnode is the only one the core is ever handed, so every reference
 * its count holds is from outside the filesystem (an open file, a
 * filesystem context's root or cwd, a walk, a mount's record), taken
 * and put by the emitted vnode_get and vnode_put; it is in use while
 * that count is not zero. The storage node's count is the
 * filesystem's: a name's reference, a directory's parent word's and
 * one unit for each use, where a use is the stretch from the vnode's
 * count leaving zero (tmpfs_hand_out, under the name lock) to the end
 * of the release its next zero calls. The mount's `held` counts the
 * nodes in use, so an unmount's busy answer is two loads (held is 1,
 * the root's; the root vnode's count is 2, the record's and the
 * unmounter's) and no walk. tmpfs_dir.c's programs are handed
 * storage nodes only, and tmpfs_nd finds the node from one.
 *
 * A node is its vnode with its tmpfs part after it. A regular
 * file's bytes are in frames (owner FRAME_OWNER_TMPFS) found through
 * a two-level index: `root`, a frame of TMPFS_SLOTS slots, each NULL
 * or a frame of TMPFS_SLOTS slots, each NULL (a hole, read as zeros)
 * or the frame of that page (the index's frames: owner
 * FRAME_OWNER_TMPFS_INDEX). The index and the vnode's size are read
 * and written under the node's `lock` (class tmpfs too), which the
 * core holds across one whole read, write or lseek of an open file
 * (vnode_ops.lock). A directory's names are `dir`; `state` says
 * whether the node is a directory that takes names (TMPFS_LIVE, from
 * its making to its rmdir), one removed (TMPFS_DEAD: it lists
 * nothing and takes no name, while a cwd or an open file may still
 * hold it) or neither (0: a file, or a directory not yet made one),
 * and `parent` is its current directory, a root's its own:
 * what ".." answers, with a reference the word holds from the
 * directory's making until tmpfs_dir_orphan takes it, after the last
 * reference to the node is gone. Both are written under the tmpfs's
 * lock, by files/tmpfs_dir.c and nothing else. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "concurrency/adaptive.h"
#include "files/vfs.h"
#include "memory_management/page_alloc/frame.h"

#define TMPFS_RESIZE_TRIES 8                         /* room CAS attempts before one exchange */
#define TMPFS_SLOTS    512                           /* FRAME_SIZE / 8: the slots of one frame of an index */
#define TMPFS_FILE_MAX ((uint64_t)TMPFS_SLOTS * TMPFS_SLOTS * FRAME_SIZE)   /* a file's bytes: EFBIG past it */
#define TMPFS_LIVE     1                             /* tmpfs_node::state: a directory that takes names */
#define TMPFS_DEAD     2                             /* one removed */
#define TMPFS_SHORT_LINK 128                         /* a link's text of this many bytes or more is a
                                                        page's st_blocks (Linux's SHORT_SYMLINK_LEN, its
                                                        NUL counted: measured, user/t_tmplink.c) */

struct tmpfs_ent;
struct tmpfs_node;

struct tmpfs {
    struct adaptive lock;           /* class tmpfs: the names of every directory of the mount */
    uint64_t used;                  /* pages charged, including charges in flight */
    uint64_t room;                  /* capacity available for charges or shrinking */
    uint64_t limit;                 /* used + room + private balances, changed by tmpfs_resize */
    uint64_t next_ino;              /* the next inode number, never reused; RMW */
    struct mount *mnt;
    uint64_t nodes;                 /* nodes made and not yet released, the root among them; RMW */
    uint64_t charged;               /* nr_inodes' count: the nodes, and a name more for each name of a
                                       node past its first (a hard link: Linux's shmem_reserve_inode at
                                       each link). Add under the name lock, give back by locked subtract */
    uint64_t nlimit;                /* 0 none. Finite limits cover charged, changed under the name lock */
    uint64_t held;                  /* the nodes in use: those whose vnode's count is not zero, and
                                       the releases not yet ended; one more under the name lock where
                                       a vnode's count leaves zero, one fewer at a release's end; RMW
                                       (files/tmpfs_held.c). Busy reads it under the name lock */
    uint64_t wopen;                 /* the files open for writing on the mount: one more at a writing
                                       open's tmpfs_open (a locked add, then the mount's rdonly word
                                       read under the protocol of files/INVARIANTS.md, "A tmpfs's
                                       remount"), one fewer at the file's release
                                       (tmpfs_file_release), at the file's last reference. A remount
                                       read-only stores the word first and then reads this under the
                                       mount lock, and answers EBUSY on a count not zero */
    uint64_t bnone;                 /* 1: no size limit (size=0), `limit` all of memory; written at
                                       mount and by a remount's size=0, after the limit it goes with */
    uint64_t stflags;               /* statfs's f_flags of the mount (ST_*); written at mount and by a
                                       remount (tmpfs_remount, under the mount lock) */
    struct tmpfs_node *rootn;       /* the root, from the mount to the unmount's teardown */
};

/* A mount's arguments (fs_ops.mount's source, files/tmpfs.c): the
 * limit in pages (0 none), the node limit (0 none), the root's
 * permission bits, owner and group, and statfs's f_flags (ST_RDONLY
 * among them: a mount that refuses every change, mount.rdonly). Made by
 * tmpfs_args_of from a data string, for mount(2) and for the boot's
 * mount of /tmp alike. */
struct tmpfs_args {
    uint64_t pages;
    uint64_t inodes;
    uint32_t mode, uid, gid;
    uint64_t stflags;
};

/* The data string's len bytes at s read (files/tmpfs_opts.c, with
 * src0 1 when the call has a source) and turned into *a: the limits
 * not given half of memory's frames each (the reference kernel's
 * defaults), the root 1777 and root's; f_flags stflags (mount(2)'s
 * flags as mount_stflags turns them) with the data's ro, sync and
 * mand kept as the reference kernel keeps them. 0, or ERR(EINVAL) for a
 * string the reference kernel refuses (and the larger numbers
 * syscall/ABI.md names). */
uint64_t tmpfs_args_of(const char *s, uint64_t len, uint64_t src0, uint64_t stflags, struct tmpfs_args *a);
/* Whether m is a tmpfs's mount; MNT_EXPIRE of one (umount2): EBUSY
 * while a vnode of it is held beyond the mount's and the caller's
 * reference to its root, else EAGAIN the first time and 0 (unmount)
 * the next if unused. */
bool tmpfs_owns(struct mount *m);
uint64_t tmpfs_expire(struct mount *m);
/* A remount of m (mount(2) with MS_REMOUNT, files/mountcall.c): the
 * data string's len bytes at s read as at a mount's (files/tmpfs_opts.c;
 * an option not given keeps the mount's limit; uid=, gid= and mode=
 * parsed and not applied), stflags mount(2)'s flags as for a mount's.
 * Under the mount lock; the read-only word is written by the protocol
 * of files/INVARIANTS.md, "A tmpfs's remount". 0, or EINVAL for a
 * string or limit refused, or EBUSY for a read-only remount with a file open
 * for writing. */
uint64_t tmpfs_remount(struct mount *m, const char *s, uint64_t len, uint64_t src0, uint64_t stflags);

/* A directory's names: a list of records, newest first, and the
 * cookie the next record gets (from 2, never reused). Both under the
 * tmpfs's lock. */
struct tmpfs_dir {
    struct tmpfs_ent *head;
    uint64_t nextc;
};

/* One name. `next`, `node` and `cookie` are written under the
 * tmpfs's lock (tmpfs_dir.c); the name's bytes are written by
 * tmpfs_ent_name under that lock, before the record is in the list. */
struct tmpfs_ent {
    struct tmpfs_ent *next;
    struct vnode *node;             /* the node named, by its storage node; the record holds one
                                       reference on it while it is in a list */
    uint64_t cookie;
    uint8_t namelen;
    char name[NAME_MAX + 1];
};

/* A node's attributes beyond the vnode's: its three times (seconds,
 * nanoseconds; CLOCK_REALTIME, proc/proc.h's clock_ns, at tick
 * resolution), its owner and group, and `pages`, the frames of bytes
 * its index holds as far as tmpfs.c counts them (st_blocks: one more
 * at each page a write gives a frame, none after a truncation to
 * nothing, and cut to the pages below the end by a truncation to
 * less: an upper bound, exact but where the pages cut held holes).
 * Each is read and written under the node's `lock`, as are the
 * permission bits of v.mode (whose type bits are never written
 * after the node is made, and are read with no lock). */
struct tmpfs_node {
    /* For S_IFSOCK this public vnode identifies the binding.
     * All endpoint state lives in the socket layer. */
    struct vnode v;                 /* first: the vnode, the core's; its count is the references
                                       from outside the filesystem; in use while it is not zero */
    struct page_cache cache;
    struct pipe *fifo;              /* fifo.c, under fifo_lock */
    bool wake_growth;
    bool exposed;                  /* writable aliases may dirty the tail */
    struct vnode own;               /* the storage node, the filesystem's own record in a vnode's
                                       layout: its count is the names, the parent words and the uses'
                                       units; its nlink the records naming the node. What tmpfs_dir.c
                                       is handed, and what a record and a parent word name */
    struct tmpfs *tf;
    struct adaptive lock;           /* class tmpfs: a regular file's index and size; every node's
                                       attributes below */
    struct frame *root;             /* a regular file's index; NULL: every page a hole */
    struct tmpfs_dir dir;           /* a directory's names */
    uint64_t atime[2];
    uint64_t mtime[2];
    uint64_t ctime[2];
    uint32_t uid;
    uint32_t gid;
    uint64_t pages;
    uint64_t state;                 /* 0, TMPFS_LIVE or TMPFS_DEAD; under the tmpfs's lock */
    struct vnode *parent;           /* a directory's parent's storage node, a root's its own; one
                                       reference; under the lock */
    struct tmpfs_ent *scan;         /* an unmount's place in the directory's list (files/tmpfs.c's
                                       teardown, which nothing else can reach) */
    uint64_t xnames;                /* the names past the first charged to the mount (`charged`), each
                                       given back by an unlink or at the release; RMW */
};

/* The node of a storage node: what tmpfs_dir.c's programs call on
 * the records they are handed. (The node of a vnode is the vnode's
 * own address: files/tmpfs.c's node_of, which asserts the offset.) */
static inline struct tmpfs_node *tmpfs_nd(struct vnode *x)
{
    return (struct tmpfs_node *)((char *)x - __builtin_offsetof(struct tmpfs_node, own));
}

/* files/tmpfs_held.c, generated from files/tmpfs_held.lean: the
 * count of the nodes in use (files/INVARIANTS.md, "A tmpfs's busy
 * answer is a count"; files/tmpfs_held_thm.lean).
 * tmpfs_hand_out: the caller's reference on n's storage node becomes
 *   one on its vnode (&n->v). Called with no lock; it takes tf->lock
 *   where the vnode's count is zero.
 * tmpfs_held_release: what the vnode's release calls at its count's
 *   zero: the use's unit put, which may free n, then tf->held one
 *   fewer. tf is the node's mount, read by the caller.
 * tmpfs_held_busy: not 0 while a node of the mount is in use beyond
 *   the record's reference to the root and the caller's; one section
 *   of tf->lock. */
void tmpfs_hand_out(struct tmpfs *tf, struct tmpfs_node *n);
void tmpfs_held_release(struct tmpfs *tf, struct tmpfs_node *n);
uint64_t tmpfs_held_busy(struct tmpfs *tf);

/* files/tmpfs_dir.c, generated from files/tmpfs_dir.lean. Each is
 * one section of tf->lock. Every vnode here is a node's storage node
 * (tmpfs_node::own), and every reference a reference on it; a
 * directory `d` is its node's.
 * tmpfs_dir_lookup: the node `name` names in d with a reference for
 *   the caller, taken inside the section; NULL when no record has
 *   the name (so always in a directory that was removed).
 * tmpfs_dir_insert: where no record of d has the name, d is a live
 *   directory, and either nw is not 0 (x is a newly made private node)
 *   or x's nlink is not 0, the caller's record e, with the name, the
 *   next cookie and x as its node, at the list's head, x's nlink one
 *   more and one more reference to x, the name's: NULL and *err 0;
 *   with kd not 0 and x no directory yet, x is made a live directory
 *   in the same section, its parent word d with a reference to d, its
 *   nlink and d's one more each. Where a record has the name: its
 *   node with a reference for the caller, *err 0, and nothing
 *   changed. Where none has and either d is not a live directory (it
 *   was removed) or nw is 0 and x's nlink is 0: NULL and *err
 *   ERR(ENOENT), nothing changed. e is still the caller's in both.
 * tmpfs_dir_remove: the record of d with the name, out of the list,
 *   its node's nlink one fewer and, after the release, the name's
 *   reference put: the record, the caller's to free, and *err 0.
 *   With wd 0 the node must be no directory (*err ERR(EISDIR)); with
 *   wd not 0 it must be a live directory (ERR(ENOTDIR)) that lists
 *   nothing (ERR(ENOTEMPTY)), and it is made a dead one in the same
 *   section, its nlink and its parent's one fewer each. NULL and the
 *   error with nothing changed; NULL and *err 0 when no record has
 *   the name.
 * tmpfs_dir_rename: move sn to dn, replacing at most one record.
 *   Both names are checked under the lock, slash set if either path
 *   has trailing slashes. No extra references passed to the caller.
 * tmpfs_dir_next: the record of d with the greatest cookie below
 *   pos, reported into *out inside the section: its cookie. 0 when
 *   there is none.
 * tmpfs_dir_root: x, no directory yet, made a live directory that is
 *   its own parent (a mount's root), with a reference to itself for
 *   the word; its nlink two more.
 * tmpfs_dir_parent: x's parent word's node with a reference for the
 *   caller, taken inside the section; NULL where x has none (a file,
 *   or a node whose word tmpfs_dir_orphan took).
 * tmpfs_dir_orphan: where x is a dead directory whose count is zero
 *   (release calls it: nothing references x), its parent word taken
 *   out, x no directory any more: the word's node, whose reference
 *   is now the caller's to put. NULL otherwise, nothing changed. */
struct vnode *tmpfs_dir_lookup(struct tmpfs *tf, struct vnode *d, const char *name, uint64_t len);
struct vnode *tmpfs_dir_insert(struct tmpfs *tf, struct vnode *d, struct tmpfs_ent *e, struct vnode *x, uint64_t kd,
                               uint64_t nw, const char *name, uint64_t len, uint64_t *err);
struct tmpfs_ent *tmpfs_dir_remove(struct tmpfs *tf, struct vnode *d, uint64_t wd, const char *name, uint64_t len,
                                   uint64_t *err);
uint64_t tmpfs_dir_rename(struct tmpfs *tf, struct vnode *sd, const char *sn, uint64_t sl,
                          struct vnode *dd, const char *dn, uint64_t dl, uint64_t noreplace, uint64_t slash);
uint64_t tmpfs_dir_next(struct tmpfs *tf, struct vnode *d, uint64_t pos, struct kdirent *out);
void tmpfs_dir_root(struct tmpfs *tf, struct vnode *x);
struct vnode *tmpfs_dir_parent(struct tmpfs *tf, struct vnode *x);
struct vnode *tmpfs_dir_orphan(struct tmpfs *tf, struct vnode *x);

/* files/tmpfs_pages.c, generated from files/tmpfs_pages.lean. A page
 * is (hi, lo): byte offset (hi * TMPFS_SLOTS + lo) * FRAME_SIZE. The
 * caller of the first three holds n->lock.
 * tmpfs_page_find: the frame of page (hi, lo) of n; NULL for a hole
 *   or a page past TMPFS_FILE_MAX.
 * tmpfs_page_make: page (hi, lo) of n has a frame after it, zeros
 *   when new, charged to tf: 0. ERR(EFBIG) past TMPFS_FILE_MAX,
 *   ERR(ENOSPC) with no room, ERR(ENOMEM) when no frame is to be
 *   had; nothing is charged then, and an index frame made on the way
 *   stays in the index.
 * tmpfs_index_detach: n's index out of n, the caller's: every page of
 *   n is a hole after it.
 * tmpfs_tree_free: every frame of a detached index freed, and tf's
 *   charge for each frame of bytes given back. No lock.
 * The caller of tmpfs_page_zero and tmpfs_index_cut holds n->lock
 * too (a truncation to a size that is not 0: files/tmpfs.c,
 * tmpfs_setattr). */
struct frame *tmpfs_page_find(struct tmpfs_node *n, uint64_t hi, uint64_t lo);
uint64_t tmpfs_page_make(struct tmpfs *tf, struct tmpfs_node *n, uint64_t hi, uint64_t lo);
struct frame *tmpfs_index_detach(struct tmpfs_node *n);
void tmpfs_tree_free(struct tmpfs *tf, struct frame *rt);
/* tmpfs_page_zero: the bytes of page (hi, lo) of n from byte z to
 *   the page's end zeroed, where the page has a frame. */
void tmpfs_page_zero(struct tmpfs_node *n, uint64_t hi, uint64_t lo, uint64_t z);
/* tmpfs_index_cut: every page of n at or past (hi, lo) out of its
 *   index, (hi, lo) not (0, 0): the frames of the leaf that holds
 *   (hi, lo) freed in the section and the leaves wholly past it
 *   moved into a tree of their own, returned for tmpfs_tree_free
 *   after the release (NULL when there is none). */
struct frame *tmpfs_index_cut(struct tmpfs *tf, struct tmpfs_node *n, uint64_t hi, uint64_t lo);
/* Under mount_lock, after all other validation. EINVAL leaves the
 * limit unchanged and gives all reservations back. */
uint64_t tmpfs_resize(struct tmpfs *tf, uint64_t goal);
