/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted block file operations. The VFS supplies kernel chunks and
 * the calling thread's explicit offset or the locked open position. */
#include "files/blkdev.h"
#include "files/vfs.h"
#include "files/pack_prims.h"
#include "devices/virtio/virtio_blk.h"
#include "arch/x86_64/boot/layout.h"
#include "syscall/ucopy_prims.h"
#include "lib/string.h"

#define BLKROGET     0x125e
#define BLKGETSIZE   0x1260
#define BLKSSZGET    0x1268
#define BLKBSZGET    0x80081270
#define BLKGETSIZE64 0x80081272

static uint64_t blk_open(struct file *f)
{
    if (vnode_major(f->v) != 254 || vnode_minor(f->v) != 0 || !virtio_blk_up())
        return ERR(ENXIO);
    return 0;
}

static uint64_t blk_transfer(struct file *f, void *buf, uint64_t n, bool write)
{
    uint64_t *pos = file_pos_word(f);
    uint64_t size = virtio_blk_size();
    if (*pos >= size)
        return write && n ? ERR(ENOSPC) : 0;
    if (n > size - *pos)
        n = size - *pos;
    if (!virtio_blk_io(*pos, buf, n, write))
        return ERR(EIO);
    *pos += n;
    return n;
}

static uint64_t blk_read(struct file *f, void *buf, uint64_t n)
{
    return blk_transfer(f, buf, n, false);
}

static uint64_t blk_write(struct file *f, const void *buf, uint64_t n)
{
    /* Linux 6.12 checks the disk here, before the capacity check. */
    if (virtio_blk_readonly())
        return ERR(EPERM);
    return blk_transfer(f, (void *)buf, n, true);
}

static uint64_t blk_seek(struct file *f, uint64_t off, uint64_t whence)
{
    uint64_t size = virtio_blk_size();
    uint64_t pos = seek_pos(whence == 0 ? 0 : whence == 1 ? f->pos : size, off);
    if (whence > 2 || pos > size)
        return ERR(EINVAL);
    return f->pos = pos;
}

static uint64_t blk_sync(struct file *f, bool datasync)
{
    (void)f;
    (void)datasync;
    return virtio_blk_flush() ? 0 : ERR(EIO);
}

static uint64_t blk_ioctl(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    (void)f;
    uint64_t value;
    unsigned len = sizeof(int);
    switch ((uint32_t)req) {
    case BLKROGET: value = virtio_blk_readonly(); break;
    case BLKSSZGET: value = virtio_blk_sector(); break;
    case BLKBSZGET: value = 4096; break;
    case BLKGETSIZE: value = virtio_blk_size() / 512; len = sizeof value; break;
    case BLKGETSIZE64: value = virtio_blk_size(); len = sizeof value; break;
    default: return ERR(ENOTTY);
    }
    if (arg > USER_TOP - len)
        return ERR(EFAULT);
    memcpy(buf, &value, len);  /* low bytes first on x86 */
    return copy_out_scratch(arg, len) ? ERR(EFAULT) : 0;
}

const struct file_ops blkdev_ops = {
    .open = blk_open, .read = blk_read, .write = blk_write,
    .lseek = blk_seek, .fsync = blk_sync, .ioctl = blk_ioctl,
};
