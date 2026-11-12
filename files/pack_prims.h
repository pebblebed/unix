/* Copyright 2026 Pebblebed Management Company, LLC. */
#ifndef FILES_PACK_PRIMS_H
#define FILES_PACK_PRIMS_H

/* What files/pack.c, generated from files/pack.lean, is written
 * against, and what files/vfs.c, files/initramfs.c and files/calls.c
 * call of it. */

#include <stdint.h>

/* A directory record as getdents64 hands it out. files/pack.lean's
 * offsets are this layout's: ino at 0, off at 8, reclen at 16, type
 * at 18, the name at 19. */
struct linux_dirent64 {
    uint64_t ino;
    int64_t off;
    uint16_t reclen;
    uint8_t type;
    char name[];
} __attribute__((packed));

_Static_assert(__builtin_offsetof(struct linux_dirent64, off) == 8, "pack.lean: d_off's bound");
_Static_assert(__builtin_offsetof(struct linux_dirent64, reclen) == 16, "pack.lean: d_reclen's bound");
_Static_assert(__builtin_offsetof(struct linux_dirent64, type) == 18, "pack.lean: d_type's bound");
_Static_assert(__builtin_offsetof(struct linux_dirent64, name) == 19, "pack.lean: the name's offset");

/* One record into buf's n bytes at done, if it fits: the record's
 * length, a multiple of eight, or 0 when it does not fit. The caller
 * has done <= n. */
uint64_t dirent_pack(void *buf, uint64_t done, uint64_t n, uint64_t ino, uint64_t off, uint64_t type,
                     const char *name, uint64_t namelen);

/* A path built from the end of tmp, PATH_MAX_KERNEL bytes, end the
 * index of its first byte: path_prepend puts a name and the slash
 * before it in front and answers the new end, or UINT64_MAX when
 * they do not fit; path_root makes the path of no component "/";
 * path_out copies the path with its NUL into buf's n bytes and
 * answers its length, or 0 when n is too few. The caller has
 * end < PATH_MAX_KERNEL. */
uint64_t path_prepend(char *tmp, uint64_t end, const char *name, uint64_t namelen);
uint64_t path_root(char *tmp, uint64_t end);
uint64_t path_out(void *buf, uint64_t n, char *tmp, uint64_t end);

/* How many bytes a read of n at off may take of an object of size
 * bytes: at most n, with off + the answer at most size; 0 at or past
 * the end. */
uint64_t span_len(uint64_t size, uint64_t off, uint64_t n);

/* n cut to lim: at most both, and n when n <= lim. */
uint64_t clamp_len(uint64_t n, uint64_t lim);

/* The file position base moved by off, a signed 64-bit offset in an
 * unsigned word: the new position, or UINT64_MAX when it would be
 * negative or past INT64_MAX (a position is never UINT64_MAX). */
uint64_t seek_pos(uint64_t base, uint64_t off);

#endif
