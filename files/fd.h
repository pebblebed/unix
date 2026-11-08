/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Descriptor tables and filesystem contexts: two of the shareable
 * resources of proc/INVARIANTS.md, each counted, shared by clone
 * with CLONE_FILES or CLONE_FS and copied otherwise (files/
 * INVARIANTS.md, "Descriptors"). Trusted C (fd.c), written in the
 * shape to be emitted: every operation is one section of the
 * table's lock with the file's count moved by a read-modify-write,
 * so the open-file count theorem (a file is freed exactly when the
 * last descriptor naming it closes) has a program to be proved of
 * (PLAN.md, proof backlog). */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "concurrency/adaptive.h"

struct file;
struct vnode;

#define FD_MAX 128                  /* descriptors per table; RLIMIT_NOFILE reports it */

struct fdtable {
    struct adaptive lock;           /* class fd: the slots and the close-on-exec bits */
    uint64_t refs;                  /* groups sharing the table; RMW */
    struct file *fd[FD_MAX];        /* each a reference to its file */
    uint64_t cloexec[FD_MAX / 64];  /* bit set: closed by exec */
};

struct fscontext {
    struct adaptive lock;           /* class fs: root and cwd */
    uint64_t refs;                  /* groups sharing the context; RMW */
    struct vnode *root;             /* one reference each */
    struct vnode *cwd;
    uint64_t umask;
};

/* Tables. A new table is empty; a copy holds the same files, each
 * with one more reference; a put drops a group's share and, at zero,
 * closes every file and frees the table. */
struct fdtable *fdtable_new(void);
struct fdtable *fdtable_copy(struct fdtable *t);
struct fdtable *fdtable_get(struct fdtable *t);
void fdtable_put(struct fdtable *t);
/* exec: close the descriptors marked close-on-exec. */
void fdtable_close_exec(struct fdtable *t);

/* Install f (the caller's reference, which the table takes over) in
 * the lowest free slot at or above minfd: the descriptor, or
 * ERR(EMFILE) with the reference still the caller's. */
uint64_t fd_install(struct fdtable *t, struct file *f, bool cloexec, uint64_t minfd);
/* The file a descriptor names, with a reference for the caller, or
 * NULL. */
struct file *fd_lookup(struct fdtable *t, uint64_t fd);
/* Close a descriptor: 0, or ERR(EBADF). */
uint64_t fd_close(struct fdtable *t, uint64_t fd);
/* dup2 and dup3: newfd names oldfd's file (closing what it named),
 * returning newfd; oldfd == newfd is EINVAL for dup3 and a no-op for
 * dup2 (the caller says which). */
uint64_t fd_dup2(struct fdtable *t, uint64_t oldfd, uint64_t newfd, bool cloexec);
/* The close-on-exec bit of a descriptor: read (0 or 1, or ERR(EBADF))
 * and set. */
uint64_t fd_get_cloexec(struct fdtable *t, uint64_t fd);
uint64_t fd_set_cloexec(struct fdtable *t, uint64_t fd, bool on);

/* Contexts. */
struct fscontext *fscontext_new(struct vnode *root);
struct fscontext *fscontext_copy(struct fscontext *c);
struct fscontext *fscontext_get(struct fscontext *c);
void fscontext_put(struct fscontext *c);
/* The current directory with a reference; set it (taking over the
 * caller's reference to the new one). */
struct vnode *fscontext_cwd(struct fscontext *c);
struct vnode *fscontext_root(struct fscontext *c);
void fscontext_set_cwd(struct fscontext *c, struct vnode *v);
