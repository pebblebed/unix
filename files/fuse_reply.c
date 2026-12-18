/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fuse_reply.lean by `lake build fuse_reply_gen`.
 * Do not edit. The Lean files hold the reading of a FUSE daemon's
 * replies, one function a reply shape; the proofs
 * (files/fuse_reply_run.lean: every read is inside the reply's
 * length, a reply of another length than its shape's is refused
 * whole, and the walk over a directory's records ends within a
 * bound linear in the length); and the printer that produced this
 * text.
 */
#include <stdint.h>
#include "files/vfs.h"
#include "files/pack_prims.h"
#include "files/fuse_reply.h"
#include "files/fuse_reply_prims.h"

uint64_t fuse_reply_entry(const uint8_t *p, uint64_t len, struct fuse_rattr *o);
uint64_t fuse_reply_attr(const uint8_t *p, uint64_t len, struct fuse_rattr *o);
uint64_t fuse_reply_open(const uint8_t *p, uint64_t len, struct fuse_ropen *o);
uint64_t fuse_reply_init(const uint8_t *p, uint64_t len, struct fuse_rinit *o);
uint64_t fuse_reply_statfs(const uint8_t *p, uint64_t len, struct fuse_rstatfs *o);
uint64_t fuse_reply_write(const uint8_t *p, uint64_t len, uint64_t n, uint64_t *written);
uint64_t fuse_reply_read(uint64_t len, uint64_t n);
uint64_t fuse_reply_dirents(const uint8_t *p, uint64_t len, void *buf, uint64_t n, uint64_t pos, struct fuse_rdir *o);

uint64_t fuse_reply_entry(const uint8_t *p, uint64_t len, struct fuse_rattr *o)
{
    uint64_t err;
    uint64_t nodeid;
    uint64_t ino;
    uint64_t size;
    uint64_t blocks;
    uint64_t atime;
    uint64_t mtime;
    uint64_t ctime;
    uint64_t atimensec;
    uint64_t mtimensec;
    uint64_t ctimensec;
    uint64_t mode;
    uint64_t nlink;
    uint64_t uid;
    uint64_t gid;
    uint64_t rdev;
    uint64_t blksize;
    uint64_t ft;
    err = 1;
    if (len == FUSE_ENTRY_OUT_SIZE) {
        nodeid = fuse_rd64(p + 0);
        o->nodeid = nodeid;
        if (nodeid == 0) {
            err = 0;
            return err;
        }
        if (nodeid == FUSE_ROOT_ID) {
            return err;
        }
        ino = fuse_rd64(p + 40);
        size = fuse_rd64(p + 48);
        blocks = fuse_rd64(p + 56);
        atime = fuse_rd64(p + 64);
        mtime = fuse_rd64(p + 72);
        ctime = fuse_rd64(p + 80);
        atimensec = fuse_rd32(p + 88);
        mtimensec = fuse_rd32(p + 92);
        ctimensec = fuse_rd32(p + 96);
        mode = fuse_rd32(p + 100);
        nlink = fuse_rd32(p + 104);
        uid = fuse_rd32(p + 108);
        gid = fuse_rd32(p + 112);
        rdev = fuse_rd32(p + 116);
        blksize = fuse_rd32(p + 120);
        ft = (mode) % (65536) - (mode) % (4096);
        if (ft == 49152 || ft == 32768 || ft == 16384 || ft == 40960 || ft == 8192 || ft == 24576 || ft == 4096) {
        } else {
            return err;
        }
        if (size < FUSE_SIZE_LIMIT) {
        } else {
            return err;
        }
        o->ino = ino;
        o->size = size;
        o->blocks = blocks;
        o->atime = atime;
        o->mtime = mtime;
        o->ctime = ctime;
        o->atimensec = atimensec;
        o->mtimensec = mtimensec;
        o->ctimensec = ctimensec;
        o->mode = mode;
        o->nlink = nlink;
        o->uid = uid;
        o->gid = gid;
        o->rdev = rdev;
        o->blksize = blksize;
        err = 0;
    }
    return err;
}

uint64_t fuse_reply_attr(const uint8_t *p, uint64_t len, struct fuse_rattr *o)
{
    uint64_t err;
    uint64_t ino;
    uint64_t size;
    uint64_t blocks;
    uint64_t atime;
    uint64_t mtime;
    uint64_t ctime;
    uint64_t atimensec;
    uint64_t mtimensec;
    uint64_t ctimensec;
    uint64_t mode;
    uint64_t nlink;
    uint64_t uid;
    uint64_t gid;
    uint64_t rdev;
    uint64_t blksize;
    uint64_t ft;
    err = 1;
    if (len == FUSE_ATTR_OUT_SIZE) {
        ino = fuse_rd64(p + 16);
        size = fuse_rd64(p + 24);
        blocks = fuse_rd64(p + 32);
        atime = fuse_rd64(p + 40);
        mtime = fuse_rd64(p + 48);
        ctime = fuse_rd64(p + 56);
        atimensec = fuse_rd32(p + 64);
        mtimensec = fuse_rd32(p + 68);
        ctimensec = fuse_rd32(p + 72);
        mode = fuse_rd32(p + 76);
        nlink = fuse_rd32(p + 80);
        uid = fuse_rd32(p + 84);
        gid = fuse_rd32(p + 88);
        rdev = fuse_rd32(p + 92);
        blksize = fuse_rd32(p + 96);
        ft = (mode) % (65536) - (mode) % (4096);
        if (ft == 49152 || ft == 32768 || ft == 16384 || ft == 40960 || ft == 8192 || ft == 24576 || ft == 4096) {
        } else {
            return err;
        }
        if (size < FUSE_SIZE_LIMIT) {
        } else {
            return err;
        }
        o->ino = ino;
        o->size = size;
        o->blocks = blocks;
        o->atime = atime;
        o->mtime = mtime;
        o->ctime = ctime;
        o->atimensec = atimensec;
        o->mtimensec = mtimensec;
        o->ctimensec = ctimensec;
        o->mode = mode;
        o->nlink = nlink;
        o->uid = uid;
        o->gid = gid;
        o->rdev = rdev;
        o->blksize = blksize;
        err = 0;
    }
    return err;
}

uint64_t fuse_reply_open(const uint8_t *p, uint64_t len, struct fuse_ropen *o)
{
    uint64_t err;
    uint64_t fh;
    uint64_t open_flags;
    err = 1;
    if (len == FUSE_OPEN_OUT_SIZE) {
        fh = fuse_rd64(p + 0);
        o->fh = fh;
        open_flags = fuse_rd32(p + 8);
        o->open_flags = open_flags;
        err = 0;
    }
    return err;
}

uint64_t fuse_reply_init(const uint8_t *p, uint64_t len, struct fuse_rinit *o)
{
    uint64_t err;
    uint64_t major;
    uint64_t minor;
    uint64_t max_write;
    err = 1;
    if (len == FUSE_INIT_OUT_SIZE) {
        major = fuse_rd32(p + 0);
        minor = fuse_rd32(p + 4);
        max_write = fuse_rd32(p + 20);
        if (major == FUSE_KERNEL_VERSION && FUSE_MINOR_MIN - 1 < minor) {
        } else {
            return err;
        }
        o->major = major;
        o->minor = minor;
        o->max_write = max_write;
        err = 0;
    }
    return err;
}

uint64_t fuse_reply_statfs(const uint8_t *p, uint64_t len, struct fuse_rstatfs *o)
{
    uint64_t err;
    uint64_t blocks;
    uint64_t bfree;
    uint64_t bavail;
    uint64_t files;
    uint64_t ffree;
    uint64_t bsize;
    uint64_t namelen;
    uint64_t frsize;
    err = 1;
    if (len == FUSE_STATFS_OUT_SIZE) {
        blocks = fuse_rd64(p + 0);
        bfree = fuse_rd64(p + 8);
        bavail = fuse_rd64(p + 16);
        files = fuse_rd64(p + 24);
        ffree = fuse_rd64(p + 32);
        bsize = fuse_rd32(p + 40);
        namelen = fuse_rd32(p + 44);
        frsize = fuse_rd32(p + 48);
        o->blocks = blocks;
        o->bfree = bfree;
        o->bavail = bavail;
        o->files = files;
        o->ffree = ffree;
        o->bsize = bsize;
        o->namelen = namelen;
        o->frsize = frsize;
        err = 0;
    }
    return err;
}

uint64_t fuse_reply_write(const uint8_t *p, uint64_t len, uint64_t n, uint64_t *written)
{
    uint64_t err;
    uint64_t size;
    err = 1;
    if (len == FUSE_WRITE_OUT_SIZE) {
        size = fuse_rd32(p + 0);
        if (n < size) {
            return err;
        }
        *written = size;
        err = 0;
    }
    return err;
}

uint64_t fuse_reply_read(uint64_t len, uint64_t n)
{
    uint64_t err;
    if (n < len) {
        err = 1;
    } else {
        err = 0;
    }
    return err;
}

uint64_t fuse_reply_dirents(const uint8_t *p, uint64_t len, void *buf, uint64_t n, uint64_t pos, struct fuse_rdir *o)
{
    uint64_t r;
    uint64_t done;
    uint64_t full;
    uint64_t i;
    uint64_t err;
    uint64_t ino;
    uint64_t off;
    uint64_t nl;
    uint64_t type;
    uint64_t pad;
    uint64_t j;
    uint64_t b;
    done = 0;
    full = 0;
    i = 0;
    while (i < len) {
        if (len - i < FUSE_DIRENT_HDR) {
            err = 1;
            o->done = done;
            o->pos = pos;
            o->full = full;
            return err;
        }
        ino = fuse_rd64(p + i + 0);
        off = fuse_rd64(p + i + 8);
        nl = fuse_rd32(p + i + 16);
        type = fuse_rd32(p + i + 20);
        if (nl == 0 || NAME_MAX < nl) {
            err = 1;
            o->done = done;
            o->pos = pos;
            o->full = full;
            return err;
        }
        pad = nl + 31 - (nl + 31) % (8);
        if (len - i < pad) {
            err = 1;
            o->done = done;
            o->pos = pos;
            o->full = full;
            return err;
        }
        j = 0;
        while (j < nl) {
            b = fuse_rd8(p + i + 24 + j);
            if (b == '/' || b == 0) {
                err = 1;
                o->done = done;
                o->pos = pos;
                o->full = full;
                return err;
            }
            j = j + 1;
        }
        r = dirent_pack(buf, done, n, ino, off, type, (const char *)p + i + FUSE_DIRENT_HDR, nl);
        if (r == 0) {
            full = 1;
            err = 0;
            o->done = done;
            o->pos = pos;
            o->full = full;
            return err;
        }
        done = done + r;
        pos = off;
        i = i + pad;
    }
    err = 0;
    o->done = done;
    o->pos = pos;
    o->full = full;
    return err;
}
