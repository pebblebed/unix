/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pack.lean by `lake build pack_gen`. Do not
 * edit. The Lean file holds the four places where the file layer's
 * core writes kernel memory at an offset it computes: a directory
 * record into a caller's chunk, and a path built from the end of a
 * buffer and handed out; the proofs that every index is inside its
 * array; and the printer that produced this text. Their callers are
 * files/vfs.c's dir_readdir and vfs_path_of.
 */
#include <stdint.h>
#include "files/vfs.h"
#include "files/pack_prims.h"

uint64_t dirent_pack(void *buf, uint64_t done, uint64_t n, uint64_t ino, uint64_t off, uint64_t type, const char *name, uint64_t namelen);
uint64_t path_prepend(char *tmp, uint64_t end, const char *name, uint64_t namelen);
uint64_t path_root(char *tmp, uint64_t end);
uint64_t path_out(void *buf, uint64_t n, char *tmp, uint64_t end);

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
