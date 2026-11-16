/* Copyright 2026 Pebblebed Management Company, LLC. */
/* mount(2)'s data string for the filesystem type "fuse", read
 * (files/fuse_opts.c, emitted from files/fuse_opts.lean, which says
 * what is taken and what refused, as the reference kernel does; the
 * proofs are files/fuse_opts_run.lean's). */
#pragma once
#include <stdint.h>

/* The options read: each `_set` 1 when its option was given (the
 * last of a key given twice is kept); `mread` max_read, 0 if not
 * given; `dperm`, `aother` default_permissions and allow_other;
 * `nsub`, `nsrc` 1 when a subtype or a source is had (the caller's
 * own counted). */
struct fuse_opts {
    uint64_t fd, fd_set;
    uint64_t rmode, rmode_set;
    uint64_t uid, uid_set;
    uint64_t gid, gid_set;
    uint64_t mread;
    uint64_t dperm, aother;
    uint64_t nsub, nsrc;
};

/* Read the len bytes at s (no NUL needed; none past s + len is read),
 * with src0 and sub0 1 when the call already has a source or a
 * subtype: 0, the options in *o; or 1, refused (EINVAL), *o then
 * meaningless. Takes no lock, touches nothing but *o. */
uint64_t fuse_opts_parse(const char *s, uint64_t len, uint64_t src0, uint64_t sub0, struct fuse_opts *o);
