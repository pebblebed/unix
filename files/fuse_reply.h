/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A FUSE daemon's replies, read (files/fuse_reply.c, emitted from
 * files/fuse_reply.lean; the proofs are files/fuse_reply_run.lean's).
 * Every byte of a reply the kernel looks at is looked at by one of
 * these functions, each given the buffer the connection copied the
 * reply into and the count it gave (files/fuse.h, fuse_req.rlen).
 * Each answers 0, the reply taken into *o, or 1, the reply refused
 * (EIO to the caller). On refusal only an exact-length entry's
 * nodeid is defined, for FORGET. None reads outside
 * the len bytes at p, takes a lock or touches anything but *o (and,
 * the directory walk, the caller's getdents64 buffer through
 * dirent_pack). */
#pragma once
#include <stdint.h>

/* The sizes of Linux 6.12's include/uapi/linux/fuse.h, protocol
 * 7.31: the Lean file's offsets are these structures'. */
#define FUSE_ENTRY_OUT_SIZE 128         /* struct fuse_entry_out */
#define FUSE_ATTR_OUT_SIZE  104         /* struct fuse_attr_out */
#define FUSE_WRITE_OUT_SIZE 8           /* struct fuse_write_out */
#define FUSE_OPEN_OUT_SIZE  16          /* struct fuse_open_out */
#define FUSE_INIT_OUT_SIZE  64          /* struct fuse_init_out, minor 23 and later */
#define FUSE_STATFS_OUT_SIZE 80         /* struct fuse_statfs_out */
#define FUSE_DIRENT_HDR     24          /* struct fuse_dirent before its name */
#define FUSE_ROOT_ID        1
#define FUSE_KERNEL_VERSION 7
#define FUSE_MINOR_MIN      23          /* the first minor whose fuse_init_out is the 64 bytes */
#define FUSE_SIZE_LIMIT     (UINT64_C(1) << 63)     /* a size is below this: at most INT64_MAX */

/* A node's attributes (struct fuse_attr), and for LOOKUP's reply the
 * node id before them: 0 there is "no such name", and nothing else
 * of *o is then written. */
struct fuse_rattr {
    uint64_t nodeid;
    uint64_t ino, size, blocks;
    uint64_t atime, mtime, ctime;
    uint64_t atimensec, mtimensec, ctimensec;
    uint64_t mode, nlink, uid, gid, rdev, blksize;
};
struct fuse_ropen {
    uint64_t fh, open_flags;
};
struct fuse_rinit {
    uint64_t major, minor, max_write;
};
/* STATFS's answer (struct fuse_kstatfs, but its padding and spare
 * words). */
struct fuse_rstatfs {
    uint64_t blocks, bfree, bavail, files, ffree;
    uint64_t bsize, namelen, frsize;
};
/* What a directory walk did: `done` bytes of linux_dirent64 records
 * packed, `pos` the directory position after the last one packed
 * (the position given, if none was), `full` 1 when a record did not
 * fit the caller's buffer and the walk stopped at it. */
struct fuse_rdir {
    uint64_t done, pos, full;
};

/* LOOKUP: 128 bytes, a node id that is not the root's, and
 * attributes whose file type is one of the seven and whose size is
 * below FUSE_SIZE_LIMIT; or a node id of 0 and anything after it. */
uint64_t fuse_reply_entry(const uint8_t *p, uint64_t len, struct fuse_rattr *o);
/* GETATTR: 104 bytes, the attributes as LOOKUP's. o->nodeid is not
 * written. */
uint64_t fuse_reply_attr(const uint8_t *p, uint64_t len, struct fuse_rattr *o);
/* OPEN, OPENDIR: 16 bytes. */
uint64_t fuse_reply_open(const uint8_t *p, uint64_t len, struct fuse_ropen *o);
/* INIT: 64 bytes, major FUSE_KERNEL_VERSION, minor FUSE_MINOR_MIN or
 * more. */
uint64_t fuse_reply_init(const uint8_t *p, uint64_t len, struct fuse_rinit *o);
/* STATFS: 80 bytes, every number taken as it is. */
uint64_t fuse_reply_statfs(const uint8_t *p, uint64_t len, struct fuse_rstatfs *o);
/* WRITE: 8 bytes, *written no more than the n sent. */
uint64_t fuse_reply_write(const uint8_t *p, uint64_t len, uint64_t n, uint64_t *written);
/* READ: len bytes came for n asked: 0 exactly when len <= n. */
uint64_t fuse_reply_read(uint64_t len, uint64_t n);
/* READDIR: the len bytes at p are whole struct fuse_dirent records,
 * each with a name of 1 to NAME_MAX bytes holding no '/' and no NUL
 * and padded to a multiple of 8, with no byte left over; each is
 * packed into the n bytes at buf (dirent_pack, files/pack_prims.h)
 * until one does not fit. pos is the position the request was made
 * at. A refusal after some records were packed still reports them
 * in *o: the caller answers them (the reference kernel does). */
uint64_t fuse_reply_dirents(const uint8_t *p, uint64_t len, void *buf, uint64_t n, uint64_t pos,
                            struct fuse_rdir *o);
