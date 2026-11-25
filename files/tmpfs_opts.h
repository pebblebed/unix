/* Copyright 2026 Pebblebed Management Company, LLC. */
/* mount(2)'s data string for the filesystem type "tmpfs", read
 * (files/tmpfs_opts.c, emitted from files/tmpfs_opts.lean, which says
 * what is taken and what refused, as the reference kernel does; the
 * proofs are files/tmpfs_opts_run.lean's). */
#pragma once
#include <stdint.h>

#define TMPFS_END 256                        /* the byte past the string: no byte is it */
#define TMPFS_OPT_MAX 4503599627370496ull    /* 2^52: the largest size, page or node count */
#define TMPFS_PCT_MAX 1048576                /* 2^20: the largest percentage */

/* The options read: `bk` the limit's kind (0 not given, 1 `bv`
 * bytes, 2 `bv` percent of memory's pages, 3 `bv` pages), the last of
 * size= and nr_blocks= given; `ino` the node limit when `ino_set`;
 * `mode` the root's permission bits (12), `uid` and `gid` its owner
 * and group, each when its `_set` is 1 (the last of a key given twice
 * is kept); `nsrc` 1 when a source is had (the caller's own counted);
 * `sbro`, `sbsync` and `sbmand` the superblock flags ro and rw, sync
 * and async, mand and nomand, each 1 for the first of its pair, 2 for
 * the second, the last given, 0 for neither. A limit of 0 is none, as
 * the reference kernel's. */
struct tmpfs_opts {
    uint64_t bk, bv;
    uint64_t ino, ino_set;
    uint64_t mode, mode_set;
    uint64_t uid, uid_set;
    uint64_t gid, gid_set;
    uint64_t nsrc;
    uint64_t sbro, sbsync, sbmand;
};

/* Read the len bytes at s (no NUL needed; none past s + len is read),
 * with src0 1 when the call already has a source: 0, the options in
 * *o; or 1, refused (EINVAL), *o then meaningless. Takes no lock,
 * touches nothing but *o. */
uint64_t tmpfs_opts_parse(const char *s, uint64_t len, uint64_t src0, struct tmpfs_opts *o);
