/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pack.lean by `lake build pack_gen`. Do not
 * edit. The Lean file holds the four places where the file layer's
 * core writes kernel memory at an offset it computes: a directory
 * record into a caller's chunk, and a path built from the end of a
 * buffer and handed out; the proofs that every index is inside its
 * array; how much of an object a read may take, a size cut to a
 * bound, and a file position moved by a signed offset; and the
 * printer that produced this text. Their callers are files/vfs.c's
 * dir_readdir, vfs_path_of and regfile_lseek, files/initramfs.c's
 * ifs_read and files/calls.c's sys_getcwd.
 */
#include <stdint.h>
#include "files/vfs.h"
#include "files/pack_prims.h"

uint64_t dirent_pack(void *buf, uint64_t done, uint64_t n, uint64_t ino, uint64_t off, uint64_t type, const char *name, uint64_t namelen);
uint64_t path_prepend(char *tmp, uint64_t end, const char *name, uint64_t namelen);
uint64_t path_root(char *tmp, uint64_t end);
uint64_t path_out(void *buf, uint64_t n, char *tmp, uint64_t end);
uint64_t span_len(uint64_t size, uint64_t off, uint64_t n);
uint64_t clamp_len(uint64_t n, uint64_t lim);
uint64_t seek_pos(uint64_t base, uint64_t off);

uint64_t dirent_pack(void *buf, uint64_t done, uint64_t n, uint64_t ino, uint64_t off, uint64_t type, const char *name, uint64_t namelen)
{
    uint64_t rl;
    uint64_t i;
    uint64_t b;
    rl = namelen + 27 - (namelen + 27) % (8);
    if (n < done + rl) {
        rl = 0;
    } else {
        i = 0;
        while (i < rl) {
            ((uint8_t *)buf)[done + i] = 0;
            i = i + 1;
        }
        ((struct linux_dirent64 *)((uint8_t *)buf + done))->ino = ino;
        ((struct linux_dirent64 *)((uint8_t *)buf + done))->off = off;
        ((struct linux_dirent64 *)((uint8_t *)buf + done))->reclen = rl;
        ((struct linux_dirent64 *)((uint8_t *)buf + done))->type = type;
        i = 0;
        while (i < namelen) {
            b = ((const uint8_t *)name)[i];
            ((uint8_t *)buf)[done + 19 + i] = b;
            i = i + 1;
        }
        ((uint8_t *)buf)[done + 19 + namelen] = 0;
    }
    return rl;
}

uint64_t path_prepend(char *tmp, uint64_t end, const char *name, uint64_t namelen)
{
    uint64_t ne;
    uint64_t i;
    uint64_t b;
    if (end < namelen + 1) {
        ne = UINT64_MAX;
    } else {
        ne = end - namelen;
        i = 0;
        while (i < namelen) {
            b = ((const uint8_t *)name)[i];
            ((uint8_t *)tmp)[ne + i] = b;
            i = i + 1;
        }
        ne = ne - 1;
        ((uint8_t *)tmp)[ne] = '/';
    }
    return ne;
}

uint64_t path_root(char *tmp, uint64_t end)
{
    uint64_t b;
    uint64_t ne;
    b = ((uint8_t *)tmp)[end];
    if (b == 0 && 0 < end) {
        ne = end - 1;
        ((uint8_t *)tmp)[ne] = '/';
    } else {
        ne = end;
    }
    return ne;
}

uint64_t path_out(void *buf, uint64_t n, char *tmp, uint64_t end)
{
    uint64_t len;
    uint64_t i;
    uint64_t b;
    len = PATH_MAX_KERNEL - end;
    if (n < len) {
        len = 0;
    } else {
        i = 0;
        while (i < len) {
            b = ((uint8_t *)tmp)[end + i];
            ((uint8_t *)buf)[i] = b;
            i = i + 1;
        }
    }
    return len;
}

uint64_t span_len(uint64_t size, uint64_t off, uint64_t n)
{
    uint64_t left;
    uint64_t k;
    if (off < size) {
        left = size - off;
        if (left < n) {
            k = left;
        } else {
            k = n;
        }
    } else {
        k = 0;
    }
    return k;
}

uint64_t clamp_len(uint64_t n, uint64_t lim)
{
    uint64_t k;
    if (lim < n) {
        k = lim;
    } else {
        k = n;
    }
    return k;
}

uint64_t seek_pos(uint64_t base, uint64_t off)
{
    uint64_t np;
    uint64_t mag;
    if ((uint64_t)INT64_MAX < base) {
        np = UINT64_MAX;
    } else {
        if (off < ((uint64_t)1 << 63)) {
            if ((uint64_t)INT64_MAX - base < off) {
                np = UINT64_MAX;
            } else {
                np = base + off;
            }
        } else {
            mag = UINT64_MAX - off + 1;
            if (base < mag) {
                np = UINT64_MAX;
            } else {
                np = base - mag;
            }
        }
    }
    return np;
}
