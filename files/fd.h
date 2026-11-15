/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Descriptor tables and filesystem contexts: two of the shareable
 * resources of proc/INVARIANTS.md, each counted, shared by clone
 * with CLONE_FILES or CLONE_FS and copied otherwise (files/
 * INVARIANTS.md, "Descriptors"). The tables' operations are fd.c,
 * generated from files/fd.lean, which proves the open-file count (a
 * file's count is the slots naming it across every table plus the
 * references callers hold, so it is freed exactly when the last
 * reference goes) and that the last put closes a table alone
 * (files/fd_inv.lean); a table is made and freed by fd_alloc.c,
 * trusted: pages of the kernel virtual area, mapped from frames. The contexts' operations are fscontext.c, generated from
 * files/fscontext.lean in the same shape, which proves the vnode
 * count (a vnode's count is the contexts' root and current-directory
 * words naming it plus the references callers hold) and that the
 * last put drops a context's vnodes alone (files/fscontext_inv.lean);
 * a context is made and freed by fscontext_alloc.c, trusted. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "concurrency/adaptive.h"

struct file;
struct vnode;

/* Descriptors per table. prlimit64 reports it as RLIMIT_NOFILE, by
 * this name (proc/sys.c), so a descriptor below the limit a program
 * is told is a slot of its table. files/fd.lean's FDMAX is the same
 * value; a table is larger than a frame, so its storage is a run of
 * the kernel virtual area (fd_alloc.c). */
#define FD_MAX 1024

struct fdtable {
    struct adaptive lock;           /* class fd: the slots and the close-on-exec flags */
    uint64_t refs;                  /* groups sharing the table; RMW */
    struct file *fd[FD_MAX];        /* each a reference to its file */
    uint8_t cloexec[FD_MAX];        /* 1: closed by exec */
    uint8_t reserved[FD_MAX];       /* 1: reserved, fd[] still NULL */
};

struct fscontext {
    struct adaptive lock;           /* class fs: root and cwd */
    uint64_t refs;                  /* groups sharing the context; RMW */
    struct vnode *root;             /* one reference each */
    struct vnode *cwd;
    uint64_t umask;
};

/* Tables. A new table is empty with one share (fd_alloc.c, trusted:
 * the allocation, the zeroing and the lock's initialisation); a copy
 * holds the same files, each with one more reference; a put drops a
 * group's share and, at zero, closes every file and frees the table
 * (fdtable_free, fd_alloc.c). */
struct fdtable *fdtable_new(void);
void fdtable_free(struct fdtable *t);
/* Boot CPU, once, after kva_region_init and before any fdtable_new:
 * the tables' slot arena (fd_alloc.c), FDT_SLOTS slots, a table for
 * each process with a thread that has its place and one for the bare
 * threads (vm/INVARIANTS.md, "The runs out at once"; THREADS_MAX is
 * threads/thread.h's). Its slots out, now and at most so far, for the
 * boot's line. */
#define FDT_SLOTS (THREADS_MAX + 1)
void fdtable_init(void);
extern uint64_t fdtable_slots_out, fdtable_slots_high;
struct fdtable *fdtable_copy(struct fdtable *t);
struct fdtable *fdtable_get(struct fdtable *t);
void fdtable_put(struct fdtable *t);
/* exec: close the descriptors marked close-on-exec, one per section
 * of the lock, each file put with no lock held (as Linux's
 * do_close_on_exec drops its lock between closes). */
void fdtable_close_exec(struct fdtable *t);

/* Install f (the caller's reference, which the table takes over) in
 * the lowest slot at or above minfd that is empty and not reserved:
 * the descriptor, or ERR(EMFILE) with the reference still the
 * caller's. */
uint64_t fd_install(struct fdtable *t, struct file *f, bool cloexec, uint64_t minfd);
/* Descriptors reserved before they are installed (Linux's
 * get_unused_fd_flags, fd_install, put_unused_fd). fd_reserve marks
 * the lowest slot at or above minfd that is empty and not reserved
 * and answers its number, or ERR(EMFILE): the slot is the caller's
 * until it commits or gives it back, names no file meanwhile (a
 * lookup or a close of it finds nothing, EBADF; a dup2 onto it is
 * EBUSY) and holds no reference; no other call is handed it.
 * fd_commit puts f (the caller's reference, which the table takes
 * over) in a slot the caller reserved; fd_unreserve gives such a
 * slot back, empty. Both must be given a slot of this table that the
 * caller reserved and has neither committed nor given back, and
 * neither fails (files/fd_inv.lean, reserved_empty, reserved_alone). */
uint64_t fd_reserve(struct fdtable *t, uint64_t minfd);
void fd_commit(struct fdtable *t, uint64_t fd, struct file *f, bool cloexec);
void fd_unreserve(struct fdtable *t, uint64_t fd);
/* The file a descriptor names, with a reference for the caller, or
 * NULL. */
struct file *fd_lookup(struct fdtable *t, uint64_t fd);
/* Close a descriptor: 0, or ERR(EBADF). */
uint64_t fd_close(struct fdtable *t, uint64_t fd);
/* dup2 and dup3: newfd names oldfd's file (closing what it named),
 * returning newfd; oldfd == newfd is EINVAL for dup3 and a no-op for
 * dup2 (the caller says which); a newfd another thread has reserved
 * is ERR(EBUSY), as on Linux. */
uint64_t fd_dup2(struct fdtable *t, uint64_t oldfd, uint64_t newfd, bool cloexec);
/* The close-on-exec bit of a descriptor: read (0 or 1, or ERR(EBADF))
 * and set. */
uint64_t fd_get_cloexec(struct fdtable *t, uint64_t fd);
uint64_t fd_set_cloexec(struct fdtable *t, uint64_t fd, bool on);

/* Contexts (fscontext.c, generated). A new context has `root` as
 * its root and its current directory, a reference each of its own
 * (the caller keeps the one it came with), and umask 022; a copy
 * names the same two vnodes, each with one more reference; a put
 * drops a group's share and, at zero, the two vnodes and the
 * context. fscontext_alloc and fscontext_free are the storage
 * (fscontext_alloc.c, trusted). */
struct fscontext *fscontext_alloc(void);
void fscontext_free(struct fscontext *c);
struct fscontext *fscontext_new(struct vnode *root);
struct fscontext *fscontext_copy(struct fscontext *c);
struct fscontext *fscontext_get(struct fscontext *c);
void fscontext_put(struct fscontext *c);
/* The current directory with a reference; set it (taking over the
 * caller's reference to the new one). */
struct vnode *fscontext_cwd(struct fscontext *c);
struct vnode *fscontext_root(struct fscontext *c);
void fscontext_set_cwd(struct fscontext *c, struct vnode *v);
