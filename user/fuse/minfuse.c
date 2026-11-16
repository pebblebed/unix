/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * minfuse: the smallest FUSE daemon (PLAN.md, u1a; doc/fuse-survey.md).
 * One directory, the root, holding one regular file "hello", served
 * read-only straight from /dev/fuse with no library: mount(2) with
 * fd=, then one read of one whole request and one write of one whole
 * reply, until the read fails (ENODEV once unmounted). Zero entry and
 * attribute timeouts, so the kernel caches nothing; every INIT flag
 * refused. Each request is logged to stderr. Not in the gate.
 *   minfuse [-s] MOUNTPOINT     -s: never answer READ (the stall case)
 */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <unistd.h>
#include <linux/fuse.h>

static const char data[] = "hello, fuse\n";
static int dev, stall;
static char in[FUSE_MIN_READ_BUFFER + 65536];

static void reply(uint64_t unique, int err, const void *p, size_t n)
{
    char out[sizeof(struct fuse_out_header) + 4096];
    struct fuse_out_header h = { sizeof h + n, -err, unique };
    memcpy(out, &h, sizeof h);
    memcpy(out + sizeof h, p, n);
    if (write(dev, out, h.len) != (ssize_t)h.len)
        perror("minfuse: write");
}

static void attr(uint64_t node, struct fuse_attr *a)
{
    memset(a, 0, sizeof *a);
    a->ino = node;
    a->mode = node == 1 ? S_IFDIR | 0555 : S_IFREG | 0444;
    a->nlink = node == 1 ? 2 : 1;
    a->size = node == 1 ? 0 : sizeof data - 1;
    a->blksize = 4096;
}

static size_t dirent(char *p, uint64_t ino, uint64_t off, const char *name)
{
    struct fuse_dirent *d = (struct fuse_dirent *)p;
    d->ino = ino;
    d->off = off;
    d->namelen = strlen(name);
    d->type = ino == 2 ? DT_REG : DT_DIR;
    memcpy(d->name, name, d->namelen);
    return FUSE_DIRENT_SIZE(d);
}

int main(int argc, char **argv)
{
    if (argc > 1 && !strcmp(argv[1], "-s"))
        stall = 1, argv++, argc--;
    if (argc != 2)
        return fprintf(stderr, "usage: minfuse [-s] MOUNTPOINT\n"), 2;
    dev = open("/dev/fuse", O_RDWR | O_CLOEXEC);
    if (dev < 0)
        return perror("minfuse: /dev/fuse"), 1;
    char opts[96];
    snprintf(opts, sizeof opts, "fd=%d,rootmode=40000,user_id=0,group_id=0", dev);
    if (mount("minfuse", argv[1], "fuse.minfuse", MS_NOSUID | MS_NODEV, opts) < 0)
        return perror("minfuse: mount"), 1;
    for (;;) {
        ssize_t n = read(dev, in, sizeof in);
        if (n < 0 && errno == EINTR)
            continue;
        if (n < 0) {
            fprintf(stderr, "minfuse: read: %s\n", strerror(errno));
            return errno == ENODEV ? 0 : 1;
        }
        struct fuse_in_header *h = (struct fuse_in_header *)in;
        char *arg = in + sizeof *h;
        fprintf(stderr, "minfuse: op %u unique %llu node %llu len %u\n", h->opcode,
                (unsigned long long)h->unique, (unsigned long long)h->nodeid, h->len);
        switch (h->opcode) {
        case FUSE_INIT: {
            struct fuse_init_in *i = (struct fuse_init_in *)arg;
            fprintf(stderr, "minfuse: INIT %u.%u flags %#x flags2 %#x readahead %u\n",
                    i->major, i->minor, i->flags, i->flags2, i->max_readahead);
            struct fuse_init_out o = { .major = 7, .minor = 31, .max_write = 4096,
                                       .max_readahead = i->max_readahead, .time_gran = 1 };
            reply(h->unique, 0, &o, sizeof o);
            break;
        }
        case FUSE_LOOKUP: {
            struct fuse_entry_out e = { .nodeid = 2 };
            if (h->nodeid != 1 || strcmp(arg, "hello"))
                reply(h->unique, ENOENT, 0, 0);
            else
                attr(2, &e.attr), reply(h->unique, 0, &e, sizeof e);
            break;
        }
        case FUSE_GETATTR: {
            struct fuse_attr_out a = { 0 };
            attr(h->nodeid, &a.attr);
            reply(h->unique, 0, &a, sizeof a);
            break;
        }
        case FUSE_OPEN:
        case FUSE_OPENDIR: {
            struct fuse_open_in *o = (struct fuse_open_in *)arg;
            struct fuse_open_out r = { .fh = h->nodeid };
            if ((o->flags & O_ACCMODE) != O_RDONLY)
                reply(h->unique, EROFS, 0, 0);
            else
                reply(h->unique, 0, &r, sizeof r);
            break;
        }
        case FUSE_READ: {
            struct fuse_read_in *r = (struct fuse_read_in *)arg;
            size_t off = r->offset < sizeof data - 1 ? r->offset : sizeof data - 1;
            size_t len = sizeof data - 1 - off;
            if (stall)
                break;
            reply(h->unique, 0, data + off, len < r->size ? len : r->size);
            break;
        }
        case FUSE_READDIR: {
            struct fuse_read_in *r = (struct fuse_read_in *)arg;
            char buf[256];
            size_t n = 0;
            const char *names[] = { ".", "..", "hello" };
            for (uint64_t k = r->offset; k < 3; k++)
                n += dirent(buf + n, k == 2 ? 2 : 1, k + 1, names[k]);
            reply(h->unique, 0, buf, n < r->size ? n : 0);
            break;
        }
        case FUSE_STATFS: {
            struct fuse_statfs_out s = { .st = { .blocks = 1, .files = 2,
                                                 .bsize = 4096, .namelen = 255, .frsize = 4096 } };
            reply(h->unique, 0, &s, sizeof s);
            break;
        }
        case FUSE_RELEASE:
        case FUSE_RELEASEDIR:
        case FUSE_FLUSH:
        case FUSE_DESTROY:
            reply(h->unique, 0, 0, 0);
            break;
        case FUSE_FORGET:
        case FUSE_BATCH_FORGET:
        case FUSE_INTERRUPT:
            break;                      /* no reply */
        case FUSE_SETATTR:
        case FUSE_CREATE:
        case FUSE_MKNOD:
        case FUSE_MKDIR:
        case FUSE_UNLINK:
        case FUSE_RMDIR:
        case FUSE_RENAME:
        case FUSE_RENAME2:
        case FUSE_LINK:
        case FUSE_SYMLINK:
        case FUSE_WRITE:
            reply(h->unique, EROFS, 0, 0);
            break;
        default:
            reply(h->unique, ENOSYS, 0, 0);
        }
    }
}
