/* Copyright 2026 Pebblebed Management Company, LLC. */
/* mount(2) and umount2(2) (PLAN.md, u1d; syscall/ABI.md): the
 * primitives the proved dispatcher calls once it has checked and
 * copied the call's strings (syscall/dispatch.lean, `mount` and
 * `umount2`): the type into the thread's chunk buffer, the source
 * into its path buffer and then the target over it, the data string
 * into its scratch area. Nothing here follows a user pointer.
 * Trusted C (arch/x86_64/INVARIANTS.md). */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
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
    return r == ERR(E2BIG) ? ERR(EINVAL) : r;
}

/* --- mount ---------------------------------------------------------- */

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
    if (sys_geteuid())
        return ERR(EPERM);
    /* The walk can reuse both thread buffers. Save the data even
     * for a remount, whose parser is chosen by the walk itself. */
    if ((flags & MS_MGC_MSK) == MS_MGC_VAL)
        flags &= ~(uint64_t)MS_MGC_MSK;
    char data[SCRATCH_LEN];
    const char *options = have_data ? (const char *)ucopy_scratch() : "";
    struct mount_options opts = {
        .data = data, .len = strlen(options), .have_src = have_src, .stflags = mount_stflags(flags),
    };
    memcpy(data, options, opts.len + 1);
    const struct fs_type *fs = NULL;
    uint64_t type_err = 0;
    if (!(flags & MS_REMOUNT))
        type_err = fs_find_user(have_type ? (const char *)ucopy_chunk() : NULL, &fs, &opts.subtype);

    /* The target's error wins. Remount ignores both the type and
     * refused flags beside MS_REMOUNT (measured by t_tmpmount). */
    struct vnode *at = NULL;
    uint64_t r = vfs_lookup(NULL, ucopy_path(), true, &at);
    if (IS_ERR(r))
        return r;
    if (flags & MS_REMOUNT) {
        struct mount *m = mount_rooted_at(at);
        r = m && m->fs->ops->remount ? m->fs->ops->remount(m, &opts) : ERR(EINVAL);
    } else if (flags & MS_REFUSED)
        r = ERR(EINVAL);
    else if (type_err)
        r = type_err;
    else if (S_ISDIR(at->mode) && at->mnt->fs->no_cover)
        r = ERR(EBUSY);
    else {
        r = fs->ops->user_mount(at, &opts);
        if (!r)
            mount_remember(at, ucopy_path());
    }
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
    if (sys_geteuid())
        return ERR(EPERM);
    struct vnode *v = NULL;
    uint64_t r = vfs_lookup_umount(ucopy_path(), (flags & UMOUNT_NOFOLLOW) == 0, &v);
    if (IS_ERR(r))
        return r;
    struct mount *m = mount_rooted_at(v);    /* the walk holds v, so a mount rooted at it stays */
    if (m != NULL) {
        const struct fs_ops *ops = m->fs->ops;
        if ((flags & MNT_EXPIRE) && ops->expire) {
            r = (flags & (MNT_FORCE | MNT_DETACH)) ? ERR(EINVAL) : ops->expire(m);
            if (r != 0) {
                vnode_put(v);
                return r;
            }
        }
        if ((flags & MNT_FORCE) && ops->force_unmount)
            ops->force_unmount(m);
        if (ops->sync)
            ops->sync(m);
    }
    /* MNT_DETACH: an unmount now when nothing holds the mount, EBUSY
     * when something does (no lazy unmount: PLAN.md, u1h). */
    return vfs_umount(v);                /* EINVAL for no mount's root and for the root mount's */
}
