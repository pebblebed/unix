/* Copyright 2026 Pebblebed Management Company, LLC. */
/* mount(2) and umount2(2) (PLAN.md, u1d; syscall/ABI.md): the
 * primitives the proved dispatcher calls once it has checked and
 * copied the call's strings (syscall/dispatch.lean, `mount` and
 * `umount2`): the type into the thread's chunk buffer, the source
 * into its path buffer and then the target over it, the data string
 * into its scratch area. Nothing here follows a user pointer. The
 * data string is read by files/fuse_opts.c for "fuse" and by
 * files/tmpfs_opts.c for "tmpfs" (through tmpfs_args_of), each
 * emitted and proved (files/fuse_opts_run.lean, tmpfs_opts_run.lean).
 * Trusted C (arch/x86_64/INVARIANTS.md).
 *
 * The answers and their order are the reference kernel's for the
 * filesystem types "fuse" and "tmpfs", measured (user/t_fusemount.c,
 * user/t_tmpmount.c): the target's walk first; then the flags; then
 * the type (NULL EINVAL, "fuse." with no subtype EINVAL, any type
 * but "fuse", "fuse.NAME", "tmpfs" and "proc" ENODEV). A MS_REMOUNT call is
 * an exception to all of it but the walk, measured (user/t_tmpmount.c):
 * the remount branch runs before the flags' and the type's checks, so
 * MS_BIND or MS_MOVE beside it is ignored, and the type string is
 * ignored; the target must be a mount's root (EINVAL for no mount's
 * root, ENOENT for a missing one), and only a tmpfs is remounted here
 * (a FUSE mount's is refused, out of scope); its data is the
 * filesystem's to parse. For "tmpfs" then the
 * data string (none is the empty one; an option refused EINVAL), a
 * target that is no directory ENOTDIR, and the mount. For "fuse" then
 * the data string (no string, an option refused, fd, rootmode, user_id
 * or group_id missing: EINVAL); then the descriptor (none open, not a
 * /dev/fuse, an O_PATH one: EINVAL, as that kernel answers each); then
 * a connection mounted before (ENOTCONN once it has ended, as there);
 * then a target or a root that is no directory, ENOTDIR, the
 * connection spent as that kernel spends it. Where this kernel
 * refuses what that one does (syscall/ABI.md, mount): the flags that
 * ask for a bind, move or propagation change, EINVAL; a
 * connection mounted and live, EINVAL (that kernel mounts its
 * filesystem again); a target that is a mount's root or is covered,
 * EBUSY (that kernel stacks the mounts); a FUSE mount's remount. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fuse.h"
#include "files/fuse_mount.h"
#include "files/fuse_opts.h"
#include "files/tmpfs.h"
#include "files/fdcall_prims.h"
#include "files/vnode_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "syscall/ucopy_prims.h"
#include "lib/string.h"

/* --- The copies the dispatcher's sites call ------------------------ */

uint64_t mount_type_in(uint64_t p)
{
    uint64_t r = copy_in_str((char *)ucopy_chunk(), p, EXEC_STR_MAX);
    if (r == ERR(E2BIG)) {               /* no type is that long: an empty one, which no filesystem is */
        ucopy_chunk()[0] = 0;
        return 0;
    }
    return r;
}

uint64_t mount_data_in(uint64_t p)
{
    uint64_t r = copy_in_str((char *)ucopy_scratch(), p, SCRATCH_LEN);
    return r == ERR(E2BIG) ? ERR(EINVAL) : r;   /* no FUSE option string is that long */
}

/* --- mount ---------------------------------------------------------- */

enum { TYPE_NONE, TYPE_FUSE, TYPE_FUSE_SUB, TYPE_FUSE_EMPTY, TYPE_TMPFS, TYPE_PROC, TYPE_OTHER };

static uint64_t type_kind(bool have_type)
{
    const char *t = (const char *)ucopy_chunk();
    if (!have_type)
        return TYPE_NONE;
    if (memcmp(t, "fuse", 5) == 0)
        return TYPE_FUSE;
    if (memcmp(t, "fuse.", 5) == 0)
        return t[5] == 0 ? TYPE_FUSE_EMPTY : TYPE_FUSE_SUB;
    if (memcmp(t, "tmpfs", 6) == 0)
        return TYPE_TMPFS;
    if (memcmp(t, "proc", 5) == 0)
        return TYPE_PROC;
    return TYPE_OTHER;
}

#define MS_RELATIME (1u << 21)

/* statfs's f_flags of a new mount with mount(2)'s flags, as the
 * reference kernel's path_mount turns them into the mount's flags
 * (relatime unless MS_NOATIME or MS_STRICTATIME) and flags_by_mnt
 * and flags_by_sb turn those into ST_*.
 * ST_VALID is vfs_statfs's. */
static uint64_t mount_stflags(uint64_t flags)
{
    uint64_t st = 0;
    if (flags & MS_RDONLY)
        st |= ST_RDONLY;
    if (flags & MS_NOSUID)
        st |= ST_NOSUID;
    if (flags & MS_NODEV)
        st |= ST_NODEV;
    if (flags & MS_NOEXEC)
        st |= ST_NOEXEC;
    if (flags & MS_SYNCHRONOUS)
        st |= ST_SYNCHRONOUS;
    if (flags & MS_MANDLOCK)
        st |= ST_MANDLOCK;
    /* Strict wins even when MS_NOATIME is also given. A remount
     * with no atime flags keeps all three bits under mount_lock. */
    if ((flags & MS_REMOUNT) &&
        !(flags & (MS_NOATIME | MS_NODIRATIME | MS_RELATIME | MS_STRICTATIME)))
        st |= TMPFS_KEEP_ATIME;
    else if (!(flags & MS_STRICTATIME))
        st |= flags & MS_NOATIME ? ST_NOATIME : ST_RELATIME;
    if (flags & MS_NODIRATIME)
        st |= ST_NODIRATIME;
    if (flags & MS_NOSYMFOLLOW)
        st |= ST_NOSYMFOLLOW;
    return st;
}

#define MS_REFUSED (MS_BIND | MS_MOVE | MS_UNBINDABLE | MS_PRIVATE | MS_SLAVE | MS_SHARED | MS_NOUSER)

uint64_t sys_mount(bool have_src, bool have_type, uint64_t flags, bool have_data)
{
    /* What the call's buffers hold, read before the walk uses the thread. */
    uint64_t kind = type_kind(have_type);
    struct fuse_opts o;
    memset(&o, 0, sizeof o);
    uint64_t refused = 1;
    if (have_data && (kind == TYPE_FUSE || kind == TYPE_FUSE_SUB)) {
        const char *d = (const char *)ucopy_scratch();
        refused = fuse_opts_parse(d, strlen(d), have_src, kind == TYPE_FUSE_SUB, &o);
    }
    struct tmpfs_args ta;
    memset(&ta, 0, sizeof ta);
    uint64_t trefused = 0;
    if (kind == TYPE_TMPFS) {                /* no data string is the empty one: every default;
                                                f_flags mount(2)'s with the data's ro, sync, mand */
        const char *d = have_data ? (const char *)ucopy_scratch() : "";
        trefused = tmpfs_args_of(d, strlen(d), have_src, mount_stflags(flags), &ta) != 0;
    }

    struct vnode *at = NULL;
    uint64_t r = vfs_lookup(NULL, ucopy_path(), true, &at);
    if (IS_ERR(r))
        return r;
    if ((flags & MS_MGC_MSK) == MS_MGC_VAL)
        flags &= ~(uint64_t)MS_MGC_MSK;
    if (flags & MS_REMOUNT) {
        /* A remount: the target walked first (ENOENT for a missing
         * one), then the mount it names. The type string is ignored,
         * as the reference kernel ignores it (measured), and MS_BIND
         * or MS_MOVE beside MS_REMOUNT (measured). Only a tmpfs is
         * remounted here: a FUSE mount's remount is refused (out of
         * scope, syscall/ABI.md), and so is any other mount's. The
         * data is the filesystem's to parse. */
        struct mount *m = mount_rooted_at(at);
        if (m == NULL || !tmpfs_owns(m))
            r = ERR(EINVAL);
        else
            r = tmpfs_remount(m, have_data ? (const char *)ucopy_scratch() : "",
                              have_data ? strlen((const char *)ucopy_scratch()) : 0, have_src,
                              mount_stflags(flags));
        vnode_put(at);
        return r;
    }
    if (flags & MS_REFUSED)
        r = ERR(EINVAL);
    else if (kind == TYPE_NONE || kind == TYPE_FUSE_EMPTY)
        r = ERR(EINVAL);
    else if (kind == TYPE_OTHER)
        r = ERR(ENODEV);
    else if (S_ISDIR(at->mode) && !strncmp(at->mnt->fs->name, "proc", 5))
        /* Generated directories have no stable vnode to cover. */
        r = ERR(EBUSY);
    else if (kind == TYPE_PROC) {
        uint64_t st = mount_stflags(flags);
        r = S_ISDIR(at->mode) ? vfs_mount("proc", &st, sizeof st, at) : ERR(ENOTDIR);
        vnode_put(at);
        return r;
    } else if (kind == TYPE_TMPFS) {
        /* A tmpfs: the options refused EINVAL, then a target that is
         * no directory ENOTDIR (the reference kernel's graft_tree,
         * after the filesystem is made), then vfs_mount's EBUSY,
         * ENOSPC and ENOMEM. */
        if (trefused)
            r = ERR(EINVAL);
        else if (!S_ISDIR(at->mode))
            r = ERR(ENOTDIR);
        else
            r = vfs_mount("tmpfs", &ta, sizeof ta, at);
        vnode_put(at);
        return r;
    } else if (refused || !o.fd_set || !o.rmode_set || !o.uid_set || !o.gid_set)
        r = ERR(EINVAL);
    if (r != 0) {
        vnode_put(at);
        return r;
    }

    struct file *f = fd_file(o.fd);
    struct fuse_conn *c = NULL;
    if (f != NULL) {
        if (!file_is_path(f))
            c = fuse_file_conn(f);
        file_put(f);
    }
    if (c == NULL) {
        vnode_put(at);
        return ERR(EINVAL);
    }
    bool dirs = S_ISDIR(at->mode) && S_ISDIR(o.rmode);
    if (dirs && (mount_rooted_at(at) != NULL || __atomic_load_n(&at->mounted, __ATOMIC_ACQUIRE) != 0))
        r = ERR(EBUSY);                  /* a hint, before the connection is spent: vfs_mount asks again */
    else if (fuse_mount(c) != 0)
        r = fuse_conn_dead(c) ? ERR(ENOTCONN) : ERR(EINVAL);   /* mounted already: ended, or live */
    else if (!dirs) {
        fuse_abort(c);                   /* the reference kernel makes the filesystem, then finds the
                                            types differ and ends it with the connection */
        r = ERR(ENOTDIR);
    } else {
        struct fuse_mount_args a = {
            .conn = c, .rootmode = (uint32_t)o.rmode, .uid = (uint32_t)o.uid, .gid = (uint32_t)o.gid,
            .max_read = o.mread, .flags = (o.dperm ? 1 : 0) | (o.aother ? 2 : 0),
            .stflags = mount_stflags(flags),
        };
        r = vfs_mount("fuse", &a, sizeof a, at);
        if (r != 0)
            fuse_abort(c);               /* mounted and then refused: the connection is spent, as a
                                            refused mount's is on the reference kernel */
    }
    fuse_conn_put(c);
    vnode_put(at);
    return r;
}

/* --- umount2 -------------------------------------------------------- */

uint64_t sys_umount2_flags(uint64_t flags)
{
    return (flags & ~(uint64_t)(MNT_FORCE | MNT_DETACH | MNT_EXPIRE | UMOUNT_NOFOLLOW)) != 0 ? ERR(EINVAL) : 0;
}

uint64_t sys_umount2(uint64_t flags)
{
    struct vnode *v = NULL;
    uint64_t r = vfs_lookup_umount(ucopy_path(), (flags & UMOUNT_NOFOLLOW) == 0, &v);
    if (IS_ERR(r))
        return r;
    struct mount *m = mount_rooted_at(v);    /* the walk holds v, so a mount rooted at it stays */
    if (m != NULL && fusefs_owns(m)) {
        if (flags & MNT_EXPIRE) {
            r = (flags & (MNT_FORCE | MNT_DETACH)) ? ERR(EINVAL) : fusefs_expire(m);
            if (r != 0) {
                vnode_put(v);
                return r;
            }
        }
        if (flags & MNT_FORCE)
            fusefs_force(m);
    } else if (m != NULL && tmpfs_owns(m) && (flags & MNT_EXPIRE)) {
        r = (flags & (MNT_FORCE | MNT_DETACH)) ? ERR(EINVAL) : tmpfs_expire(m);
        if (r != 0) {
            vnode_put(v);
            return r;
        }
    }
    /* MNT_DETACH: an unmount now when nothing holds the mount, EBUSY
     * when something does (no lazy unmount: PLAN.md, u1h). */
    return vfs_umount(v);                /* EINVAL for no mount's root and for the root mount's */
}
